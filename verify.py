"""Independent FIPS 180-4 reduced-round SHA-256 and SHA-512 verifier."""
import hashlib
import math
import struct
import sys

K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]
IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
M = 0xFFFFFFFF


def ror(x, n):
    return ((x >> n) | (x << (32 - n))) & M


def sha256_reduced(rounds, block, iv=IV):
    assert len(block) == 16 and 1 <= rounds <= 64
    w = list(block)
    for t in range(16, rounds):
        s0 = ror(w[t - 15], 7) ^ ror(w[t - 15], 18) ^ (w[t - 15] >> 3)
        s1 = ror(w[t - 2], 17) ^ ror(w[t - 2], 19) ^ (w[t - 2] >> 10)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & M)
    a, b, c, d, e, f, g, h = iv
    for t in range(rounds):
        S1 = ror(e, 6) ^ ror(e, 11) ^ ror(e, 25)
        ch = (e & f) ^ ((~e & M) & g)
        t1 = (h + S1 + ch + K[t] + w[t]) & M
        S0 = ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (S0 + maj) & M
        a, b, c, d, e, f, g, h = (t1 + t2) & M, a, b, c, (d + t1) & M, e, f, g
    return [(x + y) & M for x, y in zip(iv, (a, b, c, d, e, f, g, h))]


def pow_int(digest):
    raw = struct.pack(">8I", *digest)
    return int.from_bytes(raw, "little")


def leading_zeros(digest):
    val = pow_int(digest)
    return 256 - val.bit_length()


def verify_block(rounds, words_hex, pad_kind="55byte"):
    block = [int(x, 16) for x in words_hex]
    assert len(block) == 16
    if pad_kind == "55byte":
        assert (block[13] & 0xFF) == 0x80 and block[14] == 0 and block[15] == 440
    elif pad_kind == "outer":
        assert block[8] == 0x80000000 and all(block[i] == 0 for i in range(9, 15)) and block[15] == 256
    digest = sha256_reduced(rounds, block)
    lz = leading_zeros(digest)
    print(f"VERIFIED rounds={rounds} pad={pad_kind} pow_leading_zeros={lz} pow_hex={pow_int(digest):064x}")
    return digest, lz


def verify_double(r_in, r_out, words_hex, pad_kind="55byte"):
    block = [int(x, 16) for x in words_hex]
    assert len(block) == 16
    if pad_kind == "55byte":
        assert (block[13] & 0xFF) == 0x80 and block[14] == 0 and block[15] == 440
    inner = sha256_reduced(r_in, block)
    outer_block = inner + [0x80000000, 0, 0, 0, 0, 0, 0, 256]
    outer = sha256_reduced(r_out, outer_block)
    lz = leading_zeros(outer)
    print(f"VERIFIED DOUBLE r_in={r_in} r_out={r_out} total={r_in+r_out} pad={pad_kind} pow_leading_zeros={lz} pow_hex={pow_int(outer):064x}")
    return inner, outer, lz


def verify_sfs(rounds, pad_kind, iv_hex, words_hex):
    iv = [int(x, 16) for x in iv_hex]
    block = [int(x, 16) for x in words_hex]
    assert len(iv) == 8 and len(block) == 16
    if pad_kind == "55byte":
        assert (block[13] & 0xFF) == 0x80 and block[14] == 0 and block[15] == 440
    elif pad_kind == "outer":
        assert block[8] == 0x80000000 and all(block[i] == 0 for i in range(9, 15)) and block[15] == 256
    elif pad_kind == "blk2":
        assert block[4] == 0x80000000 and all(block[i] == 0 for i in range(5, 15)) and block[15] == 640
    digest = sha256_reduced(rounds, block, iv=iv)
    lz = leading_zeros(digest)
    print(f"VERIFIED SFS rounds={rounds} pad={pad_kind} pow_leading_zeros={lz} pow_hex={pow_int(digest):064x}")
    return digest, lz


def verify_hdr80(r1, r2, words20_hex):
    words20 = [int(x, 16) for x in words20_hex]
    assert len(words20) == 20
    raw80 = struct.pack(">20I", *words20)
    padded = raw80 + b"\x80" + b"\x00" * 39 + struct.pack(">Q", 80 * 8)
    b1 = list(struct.unpack(">16I", padded[:64]))
    b2 = list(struct.unpack(">16I", padded[64:]))
    mid = sha256_reduced(r1, b1, iv=IV)
    dig = sha256_reduced(r2, b2, iv=mid)
    lz = leading_zeros(dig)
    print(f"VERIFIED HDR80 r1={r1} r2={r2} total={r1+r2} fixed_IV pow_leading_zeros={lz} pow_hex={pow_int(dig):064x}")
    return mid, dig, lz


def verify_msg119(r1, r2, b1_hex, b2_hex):
    b1 = [int(x, 16) for x in b1_hex]
    b2 = [int(x, 16) for x in b2_hex]
    assert len(b1) == 16 and len(b2) == 16
    assert (b2[13] & 0xFF) == 0x80 and b2[14] == 0 and b2[15] == 119 * 8
    mid = sha256_reduced(r1, b1, iv=IV)
    dig = sha256_reduced(r2, b2, iv=mid)
    lz = leading_zeros(dig)
    print(f"VERIFIED MSG119 r1={r1} r2={r2} total={r1+r2} fixed_IV pow_leading_zeros={lz} pow_hex={pow_int(dig):064x}")
    return mid, dig, lz


def verify_collide(rounds, pad_kind, w1_hex, w2_hex, iv_hex=None):
    iv = IV if iv_hex is None else [int(x, 16) for x in iv_hex]
    b1 = [int(x, 16) for x in w1_hex]
    b2 = [int(x, 16) for x in w2_hex]
    assert len(iv) == 8 and len(b1) == 16 and len(b2) == 16
    assert b1 != b2, "Blocks must be distinct!"
    for blk in (b1, b2):
        if pad_kind == "55byte":
            assert (blk[13] & 0xFF) == 0x80 and blk[14] == 0 and blk[15] == 440
        elif pad_kind == "outer":
            assert blk[8] == 0x80000000 and all(blk[i] == 0 for i in range(9, 15)) and blk[15] == 256
    d1 = sha256_reduced(rounds, b1, iv=iv)
    d2 = sha256_reduced(rounds, b2, iv=iv)
    assert d1 == d2, f"Digest mismatch!\n  d1={d1}\n  d2={d2}"
    kind = "FIXED-IV" if iv_hex is None else "SFS"
    dig_hex = "".join(f"{x:08x}" for x in d1)
    diff_words = [i for i in range(16) if b1[i] != b2[i]]
    print(f"VERIFIED {kind} COLLISION rounds={rounds} pad={pad_kind} diff_words={diff_words} digest={dig_hex}")
    return d1


M64 = 0xFFFFFFFFFFFFFFFF


def _first_primes(count):
    out, n = [], 2
    while len(out) < count:
        if all(n % p for p in out):
            out.append(n)
        n += 1
    return out


def _cbrt_frac64(p):
    x = p << 192
    r = int(round(p ** (1.0 / 3.0))) << 64
    for _ in range(20):
        r = (2 * r + x // (r * r)) // 3
    while (r + 1) ** 3 <= x:
        r += 1
    while r ** 3 > x:
        r -= 1
    return r & M64


_PRIMES80 = _first_primes(80)
IV512 = [math.isqrt(p << 128) & M64 for p in _PRIMES80[:8]]
K512 = [_cbrt_frac64(p) for p in _PRIMES80]


def ror64(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def sha512_reduced(rounds, block, iv=IV512):
    assert len(block) == 16 and 1 <= rounds <= 80
    w = list(block)
    for t in range(16, rounds):
        s0 = ror64(w[t - 15], 1) ^ ror64(w[t - 15], 8) ^ (w[t - 15] >> 7)
        s1 = ror64(w[t - 2], 19) ^ ror64(w[t - 2], 61) ^ (w[t - 2] >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & M64)
    a, b, c, d, e, f, g, h = iv
    for t in range(rounds):
        S1 = ror64(e, 14) ^ ror64(e, 18) ^ ror64(e, 41)
        ch = (e & f) ^ ((~e & M64) & g)
        t1 = (h + S1 + ch + K512[t] + w[t]) & M64
        S0 = ror64(a, 28) ^ ror64(a, 34) ^ ror64(a, 39)
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (S0 + maj) & M64
        a, b, c, d, e, f, g, h = (t1 + t2) & M64, a, b, c, (d + t1) & M64, e, f, g
    return [(x + y) & M64 for x, y in zip(iv, (a, b, c, d, e, f, g, h))]


def verify_sha512(rounds, pad_kind, words_hex):
    block = [int(x, 16) for x in words_hex]
    assert len(block) == 16
    if pad_kind == "111byte":
        assert (block[13] & 0xFF) == 0x80 and block[14] == 0 and block[15] == 888
    digest = sha512_reduced(rounds, block)
    dig_hex = "".join(f"{x:016x}" for x in digest)
    print(f"VERIFIED SHA-512 rounds={rounds} pad={pad_kind} digest={dig_hex}")
    return digest


def verify_sha512_collide(rounds, pad_kind, w1_hex, w2_hex, iv_hex=None):
    iv = IV512 if iv_hex is None else [int(x, 16) for x in iv_hex]
    b1 = [int(x, 16) for x in w1_hex]
    b2 = [int(x, 16) for x in w2_hex]
    assert len(iv) == 8 and len(b1) == 16 and len(b2) == 16
    assert b1 != b2, "Blocks must be distinct!"
    for blk in (b1, b2):
        if pad_kind == "111byte":
            assert (blk[13] & 0xFF) == 0x80 and blk[14] == 0 and blk[15] == 888
    d1 = sha512_reduced(rounds, b1, iv=iv)
    d2 = sha512_reduced(rounds, b2, iv=iv)
    assert d1 == d2, f"SHA-512 digest mismatch!\n  d1={d1}\n  d2={d2}"
    kind = "FIXED-IV" if iv_hex is None else "SFS"
    dig_hex = "".join(f"{x:016x}" for x in d1)
    diff_words = [i for i in range(16) if b1[i] != b2[i]]
    print(f"VERIFIED SHA-512 {kind} COLLISION rounds={rounds} pad={pad_kind} diff_words={diff_words} digest={dig_hex}")
    return d1


if __name__ == "__main__":
    # Sanity checks against hashlib (SHA-256 64R & SHA-512 80R)
    msg = b"abc"
    padded = msg + b"\x80" + b"\x00" * 52 + struct.pack(">Q", len(msg) * 8)
    assert struct.pack(">8I", *sha256_reduced(64, struct.unpack(">16I", padded))) == hashlib.sha256(msg).digest()
    padded512 = msg + b"\x80" + b"\x00" * 108 + (len(msg) * 8).to_bytes(16, "big")
    assert struct.pack(">8Q", *sha512_reduced(80, struct.unpack(">16Q", padded512))) == hashlib.sha512(msg).digest()
    if len(sys.argv) >= 44 and sys.argv[1] == "sha512_sfs_collide":
        verify_sha512_collide(int(sys.argv[2]), sys.argv[3], sys.argv[12:28], sys.argv[28:44], iv_hex=sys.argv[4:12])
    elif len(sys.argv) >= 36 and sys.argv[1] == "sha512_collide":
        verify_sha512_collide(int(sys.argv[2]), sys.argv[3], sys.argv[4:20], sys.argv[20:36])
    elif len(sys.argv) >= 20 and sys.argv[1] == "sha512":
        verify_sha512(int(sys.argv[2]), sys.argv[3], sys.argv[4:20])
    elif len(sys.argv) >= 44 and sys.argv[1] == "sfs_collide":
        verify_collide(int(sys.argv[2]), sys.argv[3], sys.argv[12:28], sys.argv[28:44], iv_hex=sys.argv[4:12])
    elif len(sys.argv) >= 36 and sys.argv[1] == "msg119":
        verify_msg119(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:20], sys.argv[20:36])
    elif len(sys.argv) >= 36 and sys.argv[1] == "collide":
        verify_collide(int(sys.argv[2]), sys.argv[3], sys.argv[4:20], sys.argv[20:36])
    elif len(sys.argv) >= 24 and sys.argv[1] == "hdr80":
        verify_hdr80(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:24])
    elif len(sys.argv) >= 28 and sys.argv[1] == "sfs":
        rounds = int(sys.argv[2])
        pad_kind = sys.argv[3]
        verify_sfs(rounds, pad_kind, sys.argv[4:12], sys.argv[12:28])
    elif len(sys.argv) >= 20 and sys.argv[1] == "double":
        r_in, r_out = int(sys.argv[2]), int(sys.argv[3])
        pad_kind = sys.argv[4]
        verify_double(r_in, r_out, sys.argv[5:21], pad_kind)
    elif len(sys.argv) >= 18:
        rounds = int(sys.argv[1])
        pad_kind = sys.argv[2]
        verify_block(rounds, sys.argv[3:19], pad_kind)
    else:
        print("hashlib cross-check OK")
