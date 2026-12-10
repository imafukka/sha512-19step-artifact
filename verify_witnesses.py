#!/usr/bin/env python3
"""
One-command independent FIPS 180-4 verification suite for all SHA-512 & SHA-256
preimage and collision witnesses reported in paper.tex and README.md.
"""
import hashlib
import struct
from verify import IV, IV512, sha256_reduced, sha512_reduced


def hex_words(s):
    return [int(x, 16) for x in s.split()]


def check_sha512_preimage(name, rounds, expected_bytes, block_hex):
    blk = hex_words(block_hex)
    assert len(blk) == 16
    assert (blk[13] & 0xFF) == 0x80 and blk[14] == 0 and blk[15] == 888, f"{name}: bad 111B padding"
    dig = sha512_reduced(rounds, blk, iv=IV512)
    dig_bytes = struct.pack(">8Q", *dig)
    assert dig_bytes == expected_bytes, f"{name}: digest mismatch!"
    # Also verify exact byte-level 111-byte message serialization + FIPS 180-4 padding!
    raw128 = struct.pack(">16Q", *blk)
    msg111 = raw128[:111]
    repadded = msg111 + b"\x80" + b"\x00" * 0 + (111 * 8).to_bytes(16, "big")
    assert repadded == raw128, f"{name}: FIPS 180-4 serialization mismatch!"
    print(f"  [PASS] {rounds}R SHA-512 full 512-bit preimage ({name:16s}) -> {dig_bytes.hex()[:32]}...")


def check_sha512_collision(name, rounds, iv_hex, m1_hex, m2_hex, pad_kind="111byte"):
    iv = IV512 if iv_hex is None else hex_words(iv_hex)
    b1, b2 = hex_words(m1_hex), hex_words(m2_hex)
    assert b1 != b2 and len(b1) == 16 and len(b2) == 16
    if pad_kind == "111byte":
        for b in (b1, b2):
            assert (b[13] & 0xFF) == 0x80 and b[14] == 0 and b[15] == 888
    d1 = sha512_reduced(rounds, b1, iv=iv)
    d2 = sha512_reduced(rounds, b2, iv=iv)
    assert d1 == d2, f"{name}: collision mismatch!"
    print(f"  [PASS] {rounds}R SHA-512 512-bit collision ({name:16s}) -> {struct.pack('>8Q', *d1).hex()[:32]}...")


def check_sha256_collision(name, rounds, iv_hex, m1_hex, m2_hex, pad_kind="55byte"):
    iv = IV if iv_hex is None else hex_words(iv_hex)
    b1, b2 = hex_words(m1_hex), hex_words(m2_hex)
    assert b1 != b2 and len(b1) == 16 and len(b2) == 16
    if pad_kind == "55byte":
        for b in (b1, b2):
            assert (b[13] & 0xFF) == 0x80 and b[14] == 0 and b[15] == 440
    d1 = sha256_reduced(rounds, b1, iv=iv)
    d2 = sha256_reduced(rounds, b2, iv=iv)
    assert d1 == d2, f"{name}: collision mismatch!"
    print(f"  [PASS] {rounds}R SHA-256 256-bit collision ({name:16s}) -> {struct.pack('>8I', *d1).hex()[:32]}...")


def main():
    # 0. Reference cross-checks against hashlib
    p256 = b"abc" + b"\x80" + b"\x00" * 52 + struct.pack(">Q", 24)
    assert struct.pack(">8I", *sha256_reduced(64, struct.unpack(">16I", p256))) == hashlib.sha256(b"abc").digest()
    p512 = b"abc" + b"\x80" + b"\x00" * 108 + (24).to_bytes(16, "big")
    assert struct.pack(">8Q", *sha512_reduced(80, struct.unpack(">16Q", p512))) == hashlib.sha512(b"abc").digest()
    print("[0] hashlib reference cross-check (64R SHA-256 & 80R SHA-512): PASS\n")

    # 1. All 6 19-Round Full 512-bit SHA-512 Preimages (111-byte FIPS 180-4 padding)
    print("[1] Verifying 6 x 19-Round Full 512-bit SHA-512 Preimages (Standard IV + 111B Padding):")
    sha512_preimages = [
        ("0^512", bytes(64),
         "94b6f8f278f01f32 46874fed2beef154 44cc15297f1e15d3 7edcbb8a05a076f7 "
         "89d7b644ca8aa014 080d20b51d417869 24103a5a27e5b09d d49f23210262fec6 "
         "e9a972896bf4bfc9 9841e2ba302fb625 147cacefe35a8737 26af45de4abbfaf9 "
         "14bc26663a67e590 ee08eaac5a886680 0000000000000000 0000000000000378"),
        ("1^512", b"\xff" * 64,
         "c6ccd776e20fcd1c 446522ca18ecf30c 7f3e63703af617dc 9cbfc4c71a5cb9f2 "
         "d279567b26612057 7d5d4bfdbf507a77 63ad3b3b5f82f28d b2463e309f95a287 "
         "14e56e69461eac2a c3f3d7c1705f7c8b d5338530eeb6a069 9c1566594a4f09fe "
         "28c5f986553e6fce 5a4e16b358982680 0000000000000000 0000000000000378"),
        ('SHA-512("")', hashlib.sha512(b"").digest(),
         "c18f211ee778cf46 4d809e164cf4a067 87cc7fbedb84cbe0 5503ead0287b1292 "
         "5cb7b1d6d6fe249b a80f06f3eb4faccf 71b4580dddf7c8b8 6e97e7ef0f0d23bf "
         "271b1fa54ea72fae 7222de8be5fc3450 f68c80e191472561 9e860de108dd5da5 "
         "7d31235436f4557a 54b31685dbefa280 0000000000000000 0000000000000378"),
        ('SHA-512("abc")', hashlib.sha512(b"abc").digest(),
         "6963a1e520f66263 38d020715abdd6da f40b05c495cc96b4 b0c321231131297d "
         "82f303b244623f79 cdc3e8b4dcbbf748 16eca97fca9b64a0 9aa7266a202d9f66 "
         "6d6e1839d57b15e7 5e1671807eecaf05 271b691551b63065 06a386f3748ea6bb "
         "903b31fa9fc79769 3fdc20f1d290cf80 0000000000000000 0000000000000378"),
        ('SHA-512("hello")', hashlib.sha512(b"hello").digest(),
         "9b46e8a90b7398ba 04e357fba4e0f3a6 d69bd929cda7a449 14b9563c13d8f5bc "
         "864a327c6c01a029 cb1c90a489a80c33 a227fd2ed3a487f4 25e5df0f9bb14f35 "
         "c488f4298a874bb1 0daafb3cbcbcb86e a0b18a9c4e14df32 b4a737595b392bba "
         "b7f247f97fa87cfa 01fc17e4ab8ba080 0000000000000000 0000000000000378"),
        ('SHA-512("swan")', hashlib.sha512(b"swan").digest(),
         "252dacfd91b84759 c63ed5a88ae054ae c946ae140e97d43d 0b699f2571854347 "
         "71c5b9f84d2d5264 8b8806906be756b1 613943f2026cd7e3 8a8bec29985cbaf8 "
         "493459267afe8902 1da5b8f9b081242b 51b035b9450e25cb f3a8967241fcc00b "
         "668a61659248b4df d26997d786277f80 0000000000000000 0000000000000378"),
    ]
    for name, exp, blk in sha512_preimages:
        check_sha512_preimage(name, 19, exp, blk)

    # 2. SHA-512 Collisions (19R Fixed-IV O(1) & 21R SFS 0.07 ms)
    print("\n[2] Verifying SHA-512 Exact 512-bit Collisions (111B Padding):")
    check_sha512_collision(
        "19R Fixed-IV", 19, None,
        "7bc3b6e97636664f 7cea9052a7f744bc 037def72e7a3fbc6 b81ba9b230e8d311 "
        "76d1eb229ed9fcba d4af670b65fc9d58 3045824cf4fafe9f 5f4b805ab39a5f5e "
        "078fb32a57002ad3 e53e7a09194054c9 73eb5581123b1f95 1e5d0feb0b633bfa "
        "b6319ecc53167b6f 5348413531323180 0000000000000000 0000000000000378",
        "7bc3b6e97636664f 7cea9052a7f744bc 037def72e7a3fbc6 8fcae0daa1cb6ae2 "
        "bad1f2cbd1f1b284 e7be3542242865f5 4be629226439f6e2 ec1c2d3243cbc80f "
        "45adffdf41c6f9df e53e7a09194054c9 73eb5581123b1f95 46add8c29a80a429 "
        "b6319ecc53167b6f 5348413531323180 0000000000000000 0000000000000378",
    )
    check_sha512_collision(
        "21R SFS 0.07ms", 21,
        "6044fc3ba8834000 f5bfaa59bf4fb8dc 8658e0eebe3124c6 8eda51bf0c50d846 "
        "c42ca8e00e23ca25 818dbabd9169f355 906daf8fde20e4cf e81af1045e49867e",
        "f435a1763213885f 108a8fc1cf7ae57c 665ea46dfbb51b94 265429dba8a36a7a "
        "5400000000000000 d3b384a95b5c7143 59434b1459027dff bd035e0ed8ce2a36 "
        "538328daee1bfc33 384f7159986b4fa2 2acc0cdc346ccc8c 3b85a8394027c680 "
        "2b661b8acec56e3a 5348413531323180 0000000000000000 0000000000000378",
        "f435a1763213885f 108a8fc1cf7ae57c 665ea46dfbb51b94 265429dba8a36a7a "
        "a955555555555555 4b15ff0a3d52e3f3 f1ca1e3596a2fe01 6b8cf8b903e07318 "
        "95fde38093859362 384f7159986b4fa2 2acc0cdc346ccc8c 3b85a8394027c680 "
        "d610c635797018e5 5348413531323180 0000000000000000 0000000000000378",
    )
    check_sha512_collision(
        "22R SFS 0.017s", 22,
        "2b11b72d4c16dffd 2fd9a6ddb06d6eeb 98657e8abde18f4b 8d7a8fec510a4cdf "
        "df0422b8bdea4d55 d64dfbdbd12dd378 3f36a49f1d28e1df e6bb2f31a302fb17",
        "5446f75ae38a404a 65335a3a3c353576 e0ab7a939d836d82 5eae3d592ff66a58 "
        "5400000000000000 c8c203fecf6940a6 3e3de7ec92c1c09a 5b843a82a719fee3 "
        "a4064363ebc3af76 2e2ec3a432cbbf7f d73494b64d1a9450 9821a0ecbfadc803 "
        "ec0d039b0075c1e1 5348413531323180 0000000000000000 0000000000000378",
        "5446f75ae38a404a 65335a3a3c353576 e0ab7a939d836d82 5eae3d592ff66a58 "
        "a955555555555555 fdc952a3d7efec12 a16da3bb7388df81 0666f7af7544999e "
        "cf9398857e6e023f 2e2ec3a432cbbf7f d73494b64d1a9450 9821a0ecbfadc803 "
        "96b7ae45ab206c8c 5348413531323180 0000000000000000 0000000000000378",
    )
    check_sha512_collision(
        "23R SFS 0.493s", 23,
        "deca0045afae66b5 fbc117bab6a62cab aa3b82c21ffd86b9 70a096a7c8b59eb7 "
        "449be604ff528ed4 7177dbfd19ed0c32 4b7afb4d49d6b076 c9e135ed1aae4cef",
        "f5a0eba79c139bcf 3d42ce2cdd88df46 f2f3e1769395f8e4 4d4fa6087c367a80 "
        "5400000000000000 59565af29cf812af 332bd5b17d554f99 74c8cfc2a2354e65 "
        "d392993a6cb49bcc 4f33bd79c15d6e5f 4659e9bd51ecf752 a2644b1d768a6577 "
        "3806b45efbf870bd 5348413531323180 0000000000000000 0000000000000378",
        "f5a0eba79c139bcf 3d42ce2cdd88df46 f2f3e1769395f8e4 4d4fa6087c367a80 "
        "a955555555555555 d529f0a1cdaaa7c6 e3936a911eb22af4 7e2782ad055ffb10 "
        "2a35bf63d79ec561 4f33bd79c15d6e5f 4659e9bd51ecf752 a2644b1d768a6577 "
        "e2b15f09a6a31b68 5348413531323180 0000000000000000 0000000000000378",
    )
    check_sha512_collision(
        "24R SFS 0.977s", 24,
        "02d0c5e61ac31389 dc22c40a0c889491 728fc05917c5fe6e a749da768f693707 "
        "c02c12a977cd1c9c c1a11f2dc60b6514 1b5d30f66699f572 008a79bbe161e53f",
        "e78c5848672853a1 48b6fc889599685e 87887c0264afd7a3 192c0ad3736d4979 "
        "5400000000000000 1518a3fe51e07432 00773ca66e1c7cd0 e3e186a83654de19 "
        "3c5e0b3091b177ea 37623e279a3e1447 8247c3e3e49923b3 b88f35fa59cb8b15 "
        "37da9f24e3872153 5348413531323180 0000000000000000 0000000000000378",
        "e78c5848672853a1 48b6fc889599685e 87887c0264afd7a3 192c0ad3736d4979 "
        "a955555555555555 8f9d0bb205461e25 704c95bbcc04fbed 96882152e54f87b3 "
        "8ead7683dc170f87 37623e279a3e1447 8247c3e3e49923b3 b88f35fa59cb8b15 "
        "e28549cf8e31cbfe 5348413531323180 0000000000000000 0000000000000378",
    )
    check_sha512_collision(
        "25R SFS 0.432s", 25,
        "ee8dd6cdb32e1503 65ded8f69b055de3 13198a2e03707344 a4093822299f31d0 "
        "d600b54b52158ae7 bf1f783becfe0c1b 757dc93d46a16f85 8a5b2f9fe35f2b63",
        "c0e06708f151c491 ec261d96be13ac77 04e57a8ee92de4bb 6a93cfdbc64f7ac1 "
        "e718ae0e1221d0e7 3a012d721ec31be4 2bf8000000000000 16d270f4dba30174 "
        "ba96ca27fc0e7dc2 3c639b1d4ec7fe82 e0c9313c17963c65 0048d7917f55a075 "
        "37ec4d35b82f213c 5dcf0cd113e82410 0228022802280228 4067b39cfac40867",
        "c0e06708f151c491 ec261d96be13ac77 04e57a8ee92de4bb 6a93cfdbc64f7ac1 "
        "e718ae0e1221d0e7 3a012d721ec31be4 d6a2aaaaaaaaaaaa 6c2799d5730f55e2 "
        "8540e8aa012b540a 3d18c7d21b7ccb4f e0c9313c17963c65 0048d7917f55a075 "
        "37ec4d35b82f213c 5dcf0cd113e82410 577d577d577d577e 4067b39cfac40867",
        pad_kind="free",
    )
    check_sha512_collision(
        "26R SFS 27.18s", 26,
        "25e9ca4ba5024916 29f746f59a1874c3 13198a2e03707344 a4093822299f31d0 "
        "e0ca58d2b2ddf376 8337e63aec1122fb 757dc93d46a16f85 8a5b2f9fe35f2b63",
        "e65487ec40ac1070 5e445e864d98afc4 fa3df4ccbe74aea8 978be627d9d3cb6d "
        "669e5a50f9181429 8f98e0a78e092505 e644cdc8888a8764 a37fc36ba43aa0e8 "
        "3462938b99d8cf90 be3352947d4d451a f4db1b65d6d3039a e2d6b867eb395ffb "
        "5460cf4b926faac4 262d182cecd46450 3bd502d12340f301 fc84f8ecbf1cfe75",
        "e65487ec40ac1070 5e445e864d98afc4 fa3df4ccbe74aea8 978be627d9d3cb6d "
        "669e5a50f9181429 8f98e0a78e092505 d634bdb8787a7753 727243018da12f34 "
        "5f3464eca66a7d94 bb8d79ad05018b46 20ef116a06aaa2f4 e2d6b867eb395ffb "
        "5460cf4b926faac4 262d182cecd46450 987dab684c681a0c b73fb3a779d7b930",
        pad_kind="free",
    )

    # 3. SHA-256 Accelerated Collisions (21R <1ms, 23R 16.2s, 24R 61.4s, 25R 194.6s SFS)
    print("\n[3] Verifying Accelerated SHA-256 Exact 256-bit Collisions (55B / SFS):")
    check_sha256_collision(
        "21R SFS <1ms", 21,
        "78435714 56256d83 9aee59a8 bf42f5f0 c0d07c8f 6bb123ac a02418d0 322aab8f",
        "fad5b41b 52e524e1 df385ed1 aa93c910 b985b7ea 778ca442 3ff35300 817ba9a5 "
        "06ea23b3 0eef5b87 82c58383 7d1d67fc 13c8e40c 57414e80 00000000 000001b8",
        "fad5b41b 52e524e1 df385ed1 aa93c910 04a7111f d8222562 1452cb0e 2ea7bc22 "
        "bacfec78 0eef5b87 82c58383 7d1d67fc c8a78ad7 57414e80 00000000 000001b8",
    )
    check_sha256_collision(
        "23R SFS 16.2s", 23,
        "d5d9477b 43796e74 b8320430 6db46687 f8fcda1a 46205916 1a3e7098 e09c1c26",
        "8082965c addecebb 28831e1a a7615a46 b985b7ea 6c5aae24 98cf86e0 7c1f9ecf "
        "c5168303 0450ec65 05f4575b bfdb0d1c c4bea792 57414e80 00000000 000001b8",
        "8082965c addecebb 28831e1a a7615a46 04a7111f e2e2f880 6f7020dc 311e499a "
        "5cfc375d 0450ec65 05f4575b bfdb0d1c 799d4e5d 57414e80 00000000 000001b8",
    )
    check_sha256_collision(
        "24R SFS 61.4s", 24,
        "a03ecef3 92123ba7 1e7e7619 9ecb8dc0 a3a79970 689816d7 47ad0ba0 11b3435f",
        "27363363 e496f3cd eaa1d592 09ee7c20 b985b7ea eed1609a be06f64a 6155d69e "
        "1bc86cc8 cd2ef073 473125f1 446acf37 dfe902c5 57414e80 00000000 000001b8",
        "27363363 e496f3cd eaa1d592 09ee7c20 04a7111f 8a50fa85 9edfd522 5c61f509 "
        "d1862b8e cd2ef073 473125f1 446acf37 94c7a990 57414e80 00000000 000001b8",
    )
    check_sha256_collision(
        "25R SFS 194.6s", 25,
        "32588376 a87c1706 13198a2e 03707344 f0734c12 1b63cca5 9efe3c27 7ab7c26c",
        "d715c2e2 0194baa5 19b63417 18b2dba8 8926f28c 728997dd b985b7ea e78e832a "
        "515f9da0 3ea057d0 0dbce8e8 a02f9a35 998b6ab6 1af27b3f 8c64bfb8 cab20f2f",
        "d715c2e2 0194baa5 19b63417 18b2dba8 8926f28c 728997dd 04a7111f 24e2b81a "
        "1e8dfd86 27270e11 0dbce8e8 a02f9a35 998b6ab6 1af27b3f 41436683 cab20f2f",
        pad_kind="free",
    )
    check_sha256_collision(
        "26R SFS 31.78s", 26,
        "2ef9deb3 25d93a90 13198a2e 03707344 168cbbd7 98c0f02f 9efe3c27 7ab7c26c",
        "2a59c819 5eb14a9a 7c453cdc e742387b f92f1648 3d5bc54a 80d1e502 f85fa544 "
        "48a4f700 152acd3b 506f7d52 4be0ba46 6ba63b38 8c168764 d875a2c1 b5a1044e",
        "2a59c819 5eb14a9a 7c453cdc e742387b f92f1648 3d5bc54a 70c1d4f1 5fb5bed8 "
        "998ac3b7 5934153c 4a79e0ae 4be0ba46 6ba63b38 8c168764 ab0afd18 705bbf09",
        pad_kind="free",
    )
    print("\nALL 18 WITNESSES INDEPENDENTLY VERIFIED (100% PASS)!")


if __name__ == "__main__":
    main()
