import FiberImage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

namespace SHA256.Swan.CubeTail
open SHA256.Swan.FiberImage

/-- Average over the subcube obtained by toggling the listed coordinates. -/
noncomputable def avg {n : ℕ} : List (Fin n) → (BitVec n → ℝ) → BitVec n → ℝ
  | [], f, w => f w
  | i :: I, f, w => (avg I f w + avg I f (w ^^^ BitVec.twoPow n i.val)) / 2

def flip {n : ℕ} (i : Fin n) (w : BitVec n) := w ^^^ BitVec.twoPow n i.val

private lemma commute {n : ℕ} (i j : Fin n) (w : BitVec n) :
    flip i (flip j w) = flip j (flip i w) := by
  simp only [flip,BitVec.xor_assoc]; rw [BitVec.xor_comm (BitVec.twoPow n j.val)]

private lemma avg_mono {n} (I : List (Fin n)) {f g : BitVec n → ℝ}
    (h : ∀ w, f w ≤ g w) (w) : avg I f w ≤ avg I g w := by
  induction I generalizing w with
  | nil => exact h w
  | cons i I ih => simp only [avg]; exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

private lemma avg_const {n} (I : List (Fin n)) (c : ℝ) (w) : avg I (fun _ => c) w = c := by
  induction I generalizing w with
  | nil => rfl
  | cons i I ih => simp only [avg,ih]; ring

private lemma avg_mul {n} (I : List (Fin n)) (c : ℝ) (f : BitVec n → ℝ) (w) :
    avg I (fun x => c * f x) w = c * avg I f w := by
  induction I generalizing w with
  | nil => rfl
  | cons i I ih => simp only [avg,ih]; ring

private lemma avg_flip {n} (I : List (Fin n)) (f : BitVec n → ℝ) (i : Fin n)
    (h : ∀ w, |f w - f (flip i w)| ≤ 4) (w) :
    |avg I f w - avg I f (flip i w)| ≤ 4 := by
  induction I generalizing w with
  | nil => exact h w
  | cons j I ih =>
    change |(avg I f w + avg I f (flip j w))/2 -
      (avg I f (flip i w) + avg I f (flip j (flip i w)))/2| ≤ _
    rw [commute j i]
    have h₀ := abs_le.mp (ih w)
    have h₁ := abs_le.mp (ih (flip j w))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Moment bound for the uniform cube, with coordinate differences bounded by four. -/
theorem cube_mgf {n} (I : List (Fin n)) (f : BitVec n → ℝ)
    (h : ∀ i w, |f w - f (flip i w)| ≤ 4) (t : ℝ) (w) :
    avg I (fun x => Real.exp (t * f x)) w ≤
      Real.exp (t * avg I f w + 2 * t^2 * I.length) := by
  induction I generalizing w with
  | nil => simp [avg]
  | cons i I ih =>
    let a := avg I f w
    let b := avg I f (flip i w)
    let e := 2*t^2*(I.length : ℝ)
    let u := t*(a-b)/2
    have hab : |a-b| ≤ 4 := avg_flip I f i (h i) w
    have hsq : (a-b)^2 ≤ 16 := by
      obtain ⟨lo,hi⟩ := abs_le.mp hab
      nlinarith [mul_nonneg (by linarith : 0 ≤ 4-(a-b)) (by linarith : 0 ≤ 4+(a-b))]
    have hs : u^2/2 ≤ 2*t^2 := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
    have hc := (Real.cosh_le_exp_half_sq u).trans (Real.exp_le_exp.mpr hs)
    have factor : (Real.exp (t*a+e) + Real.exp (t*b+e))/2 =
        Real.exp (t*((a+b)/2)+e)*Real.cosh u := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      dsimp [u]; ring_nf
    change (avg I _ w + avg I _ (flip i w))/2 ≤ _
    calc
      _ ≤ (Real.exp (t*a+e)+Real.exp (t*b+e))/2 :=
        div_le_div_of_nonneg_right (add_le_add (ih w) (ih (flip i w))) (by norm_num)
      _ = _ := factor
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; simp only [avg,List.length_cons,Nat.cast_add,Nat.cast_one]; dsimp [a,b,e,flip]; congr 1; ring

/-- Finite-cube lower tail used in Theorem 5, with the exponent from the paper. -/
theorem cube_tail {n} (I : List (Fin n)) (f : BitVec n → ℝ)
    (h : ∀ i w, |f w - f (flip i w)| ≤ 4) (w)
    (mean : (I.length : ℝ)/8 ≤ avg I f w) :
    avg I (fun x => if f x ≤ (I.length : ℝ)/16 then 1 else 0) w ≤
      Real.exp (-(I.length : ℝ)/2048) := by
  let m : ℝ := I.length
  have mark (x : BitVec n) : (if f x ≤ m/16 then (1:ℝ) else 0) ≤
      Real.exp (m/1024) * Real.exp ((-1/64)*f x) := by
    rw [← Real.exp_add]; split_ifs with hh
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  calc
    _ ≤ _ := avg_mono I mark w
    _ = _ := avg_mul I _ _ w
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_mgf I f h (-1/64) w) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; dsimp [m]; linarith

end SHA256.Swan.CubeTail
