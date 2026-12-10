import FiberImage
namespace SHA256.Swan.RowMean
open SHA256.Swan.FiberImage

def rowEvent (boundary : Bool) (bits : List Bool) : Nat :=
  ((bits.foldl (· ^^ ·) false) && (boundary || !bits.all id)).toNat

/-- Row weights in units of one eighth. A pair always contributes four;
an interior triple contributes three and a boundary triple four. -/
theorem row_mass {n : Nat} (I : List (Fin n)) (nd : I.Nodup)
    (arity : I.length = 2 ∨ I.length = 3) (boundary : Bool) :
    8 * mass (n := n) (fun w => rowEvent boundary (I.map (fun j => w.getLsbD j.val))) =
    2^n * (if I.length = 2 ∨ boundary = true then 4 else 3) := by
  have law := independent_bits I nd (rowEvent boundary)
  rcases arity with h|h <;> rw [h] at law ⊢ <;> cases boundary <;>
    simp [boolSum,rowEvent] at law ⊢ <;> omega

def total {α : Type} (I : List α) (f : α → Nat) : Nat := (I.map f).sum

private theorem total_add {α} (I : List α) (f g : α → Nat) :
    total I (fun i => f i + g i) = total I f + total I g := by
  induction I with
  | nil => rfl
  | cons i I ih => change _ + total I _ = (_ + total I _) + (_ + total I _); rw [ih]; dsimp only; omega

private theorem mass_total {n α} (I : List α) (f : α → BitVec n → Nat) :
    mass (fun w => total I (fun i => f i w)) = total I (fun i => mass (f i)) := by
  unfold mass
  change total (words n) _ = _
  induction I with
  | nil =>
    simp [total]
    induction words n with
    | nil => rfl
    | cons w ws ih => simpa using ih
  | cons i I ih =>
    change total (words n) (fun w => f i w + total I (fun j => f j w)) = _ + _
    rw [total_add,ih]; rfl

private theorem total_mul {α} (I : List α) (k : Nat) (f : α → Nat) :
    k * total I f = total I (fun i => k*f i) := by
  induction I with
  | nil => simp [total]
  | cons i I ih => change k * (f i + total I f) = _ + _; rw [Nat.mul_add,ih]; rfl

private theorem total_const {α} (I : List α) (k : Nat) : total I (fun _ => k) = I.length*k := by
  induction I with
  | nil => simp [total]
  | cons i I ih => change k + total I _ = (I.length+1)*k; rw [ih,Nat.succ_mul,Nat.add_comm]

def boundary {n} (I : List (Fin n)) := I.any (fun i => decide (i.val+1=n))

def rowCount {n} (rows : List (List (Fin n))) (w : BitVec n) :=
  total rows fun I => rowEvent (boundary I) (I.map (fun j => w.getLsbD j.val))

private theorem total_ext {α} (I : List α) {f g : α → Nat} (h : ∀ i ∈ I, f i = g i) :
    total I f = total I g := congrArg List.sum (List.map_congr_left h)

theorem active_mass {n} (rows : List (List (Fin n)))
    (shape : ∀ I ∈ rows, I.Nodup ∧ (I.length = 2 ∨ I.length = 3)) :
    8 * mass (rowCount rows) = 2^n *
      (3*rows.length + total rows (fun I => (decide (I.length = 2) || boundary I).toNat)) := by
  unfold rowCount; rw [mass_total,total_mul]
  calc
    _ = total rows (fun I => 2^n * (3 + (decide (I.length = 2) || boundary I).toNat)) := by
      apply total_ext; intro I hi
      rw [row_mass I (shape I hi).1 (shape I hi).2]
      cases b : boundary I <;> by_cases ar : I.length = 2 <;> simp [ar]
    _ = _ := by rw [← total_mul,total_add,total_const,Nat.mul_comm rows.length]

private theorem one_bit {n} (i : Fin n) :
    2 * mass (n := n) (fun w => (!w.getLsbD i.val).toNat) = 2^n := by
  have h := independent_bits [i] (by simp) (fun bs => (!(bs.headD false)).toNat)
  simpa [boolSum] using h

/-- The most significant bit is always free. The argument n counts lower coordinates. -/
def freeCount (n : Nat) (w : BitVec (n+1)) :=
  1 + total (List.finRange n) (fun i => (!w.getLsbD i.val).toNat)

theorem free_mass (n : Nat) : 2*mass (freeCount n) = 2^(n+1)*(n+2) := by
  have add (f g : BitVec (n+1) → Nat) : mass (fun w => f w + g w) = mass f + mass g :=
    total_add (words _) f g
  have const : mass (n := n+1) (fun _ => 1) = 2^(n+1) := by
    change total (words _) _ = _; rw [total_const]; simp [words,cube_length]
  unfold freeCount; rw [add,const,mass_total,Nat.mul_add,total_mul]
  have he : total (List.finRange n) (fun i => 2 * mass (n := n+1) (fun w => (!w.getLsbD i.val).toNat)) =
      total (List.finRange n) (fun _ => 2^(n+1)) :=
    total_ext _ (fun i _ => one_bit i.castSucc)
  rw [he,total_const,List.length_finRange,Nat.mul_comm n,Nat.mul_add,Nat.mul_comm 2,Nat.add_comm]

/-- Theorem 5(3), with denominators cleared; n is the number of lower bits.
The lists model the output rows below the most significant output bit. -/
theorem mean_deficit (n : Nat) (rows : List (List (Fin (n+1))))
    (count : rows.length = n)
    (shape : ∀ I ∈ rows, I.Nodup ∧ (I.length = 2 ∨ I.length = 3))
    (top_degree : total rows (fun I => (boundary I).toNat) ≤ 3) :
    8*mass (rowCount rows) + 2^(n+1)*(n+5) ≤
      8*mass (freeCount n) + 2^(n+1)*total rows (fun I => (decide (I.length = 2)).toNat) := by
  have sub (rs : List (List (Fin (n+1)))) :
      total rs (fun I => (decide (I.length = 2) || boundary I).toNat) ≤
      total rs (fun I => (decide (I.length = 2)).toNat) + total rs (fun I => (boundary I).toNat) := by
    induction rs with
    | nil => exact Nat.le_refl 0
    | cons I rs ih =>
      change _ + total rs _ ≤ (_ + total rs _) + (_ + total rs _)
      cases b : boundary I <;> cases a : decide (I.length = 2) <;> simp [a,b] at * <;> omega
  have hb := sub rows
  have hf := free_mass n
  have hbound := Nat.mul_le_mul_left (2^(n+1)) (Nat.le_trans hb (Nat.add_le_add_left top_degree _))
  rw [active_mass rows shape,count]
  rw [Nat.mul_add] at hbound ⊢
  have eq : 8*mass (freeCount n) = 4*(2^(n+1)*(n+2)) := by omega
  rw [eq]
  have alg (q k v : Nat) :
      q*(3*k) + q*v + q*(k+5) = 4*(q*(k+2)) + q*v - 3*q := by
    rw [Nat.mul_left_comm q 3, Nat.mul_add q k 5, Nat.mul_add q k 2, Nat.mul_add 4]
    omega
  rw [alg]
  omega

end SHA256.Swan.RowMean
