import UniformCube
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace SHA256.Swan.TheoremFive
open SHA256.Swan.CarryDuality SHA256.Swan.FiberImage SHA256.Swan.RowMean
open SHA256.Swan.Layer SHA256.Swan.CubeTail SHA256.Swan.UniformCube

def difference {N} (L : BitVec N → BitVec N) (δ x : BitVec N) := L (x+δ) - L x

noncomputable def deficit {n} (r : Fin (n+1) → BitVec (n+1)) (w : BitVec (n+1)) : ℝ :=
  (freeCount n w : ℝ) - rowCount (rows r) w

private theorem top_count {n} (rs : List (List (Fin (n+1)))) :
    total rs (fun I => (boundary I).toNat) = degree rs (Fin.last n) := by
  unfold degree total
  apply congrArg List.sum; apply List.map_congr_left; intro I _
  have e : boundary I = decide (Fin.last n ∈ I) := by
    apply Bool.eq_iff_iff.mpr
    simp only [boundary,List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,last⟩
      have eq : i = Fin.last n := Fin.ext (by simpa using last)
      exact eq ▸ hi
    · intro hi; exact ⟨Fin.last n,hi,rfl⟩
  rw [e]

/-- Mean under the uniform word law, including the two-tap correction. -/
theorem deficit_mean {n} (r : Fin (n+1) → BitVec (n+1))
    (shape : ∀ I ∈ rows r, I.length = 2 ∨ I.length = 3)
    (col : ∀ i, degree (rows r) i ≤ 3) :
    (((n+1 : ℕ) : ℝ) - total (rows r) (fun I => (decide (I.length = 2)).toNat))/8 + 1/2 ≤
      expect (deficit r) := by
  have count : (rows r).length = n := by simp [rows]
  have h := mean_deficit n (rows r) count (by
    intro I mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨(List.nodup_finRange _).filter _,shape _ mem⟩) (by rw [top_count]; apply col)
  have hc : (8:ℝ)*(mass (rowCount (rows r))) + 2^(n+1)*((n:ℝ)+5) ≤
      8*(mass (freeCount n)) + 2^(n+1)*(total (rows r) (fun I => (decide (I.length = 2)).toNat)) := by
    exact_mod_cast h
  unfold deficit; rw [expect_sub,expect_nat,expect_nat,← sub_div]
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast; nlinarith only [hc]

theorem deficit_flip {n} (r : Fin (n+1) → BitVec (n+1)) (col : ∀ i, degree (rows r) i ≤ 3)
    (i : Fin (n+1)) (w : BitVec (n+1)) : |deficit r w - deficit r (flip i w)| ≤ 4 := by
  have invol : flip i (flip i w) = w := by simp [CubeTail.flip,BitVec.xor_assoc]
  have fc (u : BitVec (n+1)) : (freeCount n u : ℝ) ≤ freeCount n (flip i u) + 1 := by exact_mod_cast free_change i u
  have rc (u : BitVec (n+1)) : (rowCount (rows r) u : ℝ) ≤ rowCount (rows r) (flip i u) + 3 := by
    exact_mod_cast (row_change (rows r) i u).trans (Nat.add_le_add_left (col i) _)
  have a := fc w; have b := fc (flip i w); have c := rc w; have d := rc (flip i w)
  rw [invol] at b d
  unfold deficit; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem reciprocal_le {n} (r : Fin (n+1) → BitVec (n+1)) (L : BitVec (n+1) → BitVec (n+1))
    (lin : ∀ a b, L (a ^^^ b) = L a ^^^ L b)
    (rep : ∀ w (j : Fin (n+1)), (L w).getLsbD j.val = bitParity (r j &&& w))
    (x δ : BitVec (n+1)) :
    let z := x ^^^ (x+δ)
    1 / ((fiber (difference L δ) (difference L δ x)).card : ℝ) ≤
      (2:ℝ)^(-((n:ℝ)+1)/16) + (if deficit r z ≤ ((n:ℝ)+1)/16 then 1 else 0) := by
  let z := x ^^^ (x+δ)
  let K := kernelList r z (L z)
  let F := fiber (difference L δ) (difference L δ x)
  obtain ⟨nd,_,_,d,sz,dim⟩ := kernel_dimension r z (L z)
  have embed : K.toFinset.card ≤ F.card := Finset.card_le_card_of_injOn (fun h => x ^^^ h)
    (by intro h hm; exact Finset.mem_filter.mpr ⟨mem_domain _,((planted_kernel r L lin rep x δ h).mpr (List.mem_toFinset.mp hm)).2⟩)
    (by intro a _ b _ he; simpa [← BitVec.xor_assoc] using congrArg (fun v => x ^^^ v) he)
  rw [List.toFinset_card_of_nodup nd,sz] at embed
  have pos : 1 ≤ F.card := le_trans (Nat.two_pow_pos d) embed
  have one : (1:ℝ) ≤ F.card := by exact_mod_cast pos
  change 1/(F.card : ℝ) ≤ _ + (if deficit r z ≤ _ then _ else _)
  split_ifs with small
  · have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<1) one
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-((n:ℝ)+1)/16)
    linarith
  · rw [free_count,active_count r L rep] at dim
    have dn : freeCount n z ≤ d + rowCount (rows r) z := by omega
    have dr : (freeCount n z : ℝ) ≤ d + rowCount (rows r) z := by exact_mod_cast dn
    have de : ((n:ℝ)+1)/16 ≤ d := by unfold deficit at small; linarith
    have bound := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) de
    rw [Real.rpow_natCast] at bound
    have scaled : (2:ℝ)^d ≤ F.card := by exact_mod_cast embed
    have recip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (((n:ℝ)+1)/16)) (bound.trans scaled)
    rw [add_zero, neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [one_div] using recip

/-- Theorem 5(4). The domain is every word of width n+1; the image is taken
over all inputs for each addend. Only the low output rows need three taps. -/
theorem average_image {n} (r : Fin (n+1) → BitVec (n+1)) (L : BitVec (n+1) → BitVec (n+1))
    (lin : ∀ a b, L (a ^^^ b) = L a ^^^ L b)
    (rep : ∀ w (j : Fin (n+1)), (L w).getLsbD j.val = bitParity (r j &&& w))
    (three : ∀ I ∈ rows r, I.length = 3) (col : ∀ i, degree (rows r) i ≤ 3) :
    expect (fun δ => (((domain (n+1)).image (difference L δ)).card : ℝ) / 2^(n+1)) ≤
      (2:ℝ)^(-((n:ℝ)+1)/16) + Real.exp (-((n:ℝ)+1)/2048) := by
  let N : ℝ := n+1
  let p := fun w => if deficit r w ≤ N/16 then (1:ℝ) else 0
  let c : ℝ := 2^(-N/16)
  have noPairs : total (rows r) (fun I => (decide (I.length = 2)).toNat) = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro k hk; obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hk
    simp [three I hi]
  have mean := deficit_mean r (fun I hi => Or.inr (three I hi)) col
  rw [noPairs,expect_avg] at mean
  have tail : expect p ≤ Real.exp (-N/2048) := by
    rw [expect_avg]
    have h := cube_tail (List.finRange (n+1)) (deficit r) (deficit_flip r col) 0 (by
      simp only [List.length_finRange,Nat.cast_add,Nat.cast_one] at *; linarith)
    simpa [List.length_finRange,p,N] using h
  simp_rw [reciprocal_fiber]
  calc
    _ ≤ expect (fun δ => expect (fun x => c + p (x ^^^ (x+δ)))) :=
      expect_mono (fun δ => expect_mono (fun x => reciprocal_le r L lin rep x δ))
    _ = expect (fun _ : BitVec (n+1) => expect (fun z => c + p z)) := by
      rw [expect_swap]; apply congrArg expect; funext x; exact expect_difference x (fun z => c + p z)
    _ = c + expect p := by rw [expect_const,expect_add,expect_const]
    _ ≤ _ := add_le_add (le_refl c) tail
/-- A positive, width-independent exponential rate for the displayed upper bound. -/
theorem exponential_decay : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
    (2:ℝ)^(-(N:ℝ)/16) + Real.exp (-(N:ℝ)/2048) ≤ 2*Real.exp (-c*N) := by
  let c : ℝ := min (Real.log 2/16) (1/2048)
  refine ⟨c,lt_min (by positivity) (by norm_num),?_⟩
  intro N
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (Real.log 2/16) (1/2048)) (Nat.cast_nonneg (α := ℝ) N)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (Real.log 2/16) (1/2048)) (Nat.cast_nonneg (α := ℝ) N)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),two_mul]
  apply add_le_add <;> apply Real.exp_le_exp.mpr <;> dsimp [c] <;> linarith

end SHA256.Swan.TheoremFive
