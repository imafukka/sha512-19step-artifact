import CubeTail
import Layer
namespace SHA256.Swan.UniformCube
open SHA256.Swan.FiberImage SHA256.Swan.CubeTail SHA256.Swan.CarryDuality
open scoped BigOperators

def domain (n : ℕ) := (words n).toFinset

theorem mem_domain {n} (x : BitVec n) : x ∈ domain n := by simp [domain,words,mem_cube]

theorem domain_card (n : ℕ) : (domain n).card = 2^n := by
  rw [domain,words,List.toFinset_card_of_nodup (cube_nodup _ (List.nodup_finRange n))]
  simp [cube_length]

noncomputable def expect {n} (f : BitVec n → ℝ) := (∑ x ∈ domain n, f x) / 2^n

private lemma avg_sum {n} (I : List (Fin n)) (f : BitVec n → ℝ) (w : BitVec n) :
    avg I f w * 2^I.length = ((cube I).map (fun h => f (w ^^^ h))).sum := by
  induction I generalizing w with
  | nil => simp [avg,cube]
  | cons i I ih =>
    simp only [avg,List.length_cons,pow_succ,cube,List.map_append,List.map_map,List.sum_append]
    have eq (h : BitVec n) : w ^^^ (h ^^^ BitVec.twoPow n i.val) = (w ^^^ BitVec.twoPow n i.val) ^^^ h := by
      rw [BitVec.xor_assoc,BitVec.xor_comm h]
    simp only [Function.comp_def,eq,← ih]; ring

theorem expect_avg {n} (f : BitVec n → ℝ) : expect f = avg (List.finRange n) f 0 := by
  have h := avg_sum (List.finRange n) f 0
  have hx (u : BitVec n) : (0 : BitVec n) ^^^ u = u := BitVec.zero_xor
  simp only [List.length_finRange,hx] at h
  unfold expect domain words
  rw [List.sum_toFinset f (cube_nodup _ (List.nodup_finRange n)), eq_comm, eq_div_iff (by positivity)]
  exact h

theorem expect_nat {n} (f : BitVec n → ℕ) :
    expect (fun w => (f w : ℝ)) = (mass f : ℝ) / 2^n := by
  unfold expect domain mass words
  rw [List.sum_toFinset _ (cube_nodup _ (List.nodup_finRange n))]
  congr 1
  induction cube (List.finRange n) with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem expect_mono {n} {f g : BitVec n → ℝ} (h : ∀ x, f x ≤ g x) : expect f ≤ expect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem expect_add {n} (f g : BitVec n → ℝ) : expect (fun x => f x + g x) = expect f + expect g := by
  simp [expect,Finset.sum_add_distrib,add_div]

theorem expect_sub {n} (f g : BitVec n → ℝ) : expect (fun x => f x - g x) = expect f - expect g := by
  simp [expect,Finset.sum_sub_distrib,sub_div]

theorem expect_const (n : ℕ) (c : ℝ) : expect (n := n) (fun _ => c) = c := by
  simp [expect,domain_card]

theorem expect_swap {n} (f : BitVec n → BitVec n → ℝ) :
    expect (fun x => expect (f x)) = expect (fun y => expect (fun x => f x y)) := by
  unfold expect
  simp only [← Finset.sum_div]; rw [Finset.sum_comm]

theorem expect_difference {n} (x : BitVec n) (f : BitVec n → ℝ) :
    expect (fun δ => f (x ^^^ (x+δ))) = expect f := by
  unfold expect; congr 1
  exact Finset.sum_bij (fun δ _ => x ^^^ (x+δ)) (fun _ _ => mem_domain _)
    (fun a _ b _ eq => by simpa only [xor_add_left_inv] using congrArg (fun z => (x ^^^ z)-x) eq)
    (fun z _ => ⟨(x ^^^ z)-x,mem_domain _,xor_add_right_inv x z⟩) (fun _ _ => rfl)

def fiber {n} (g : BitVec n → BitVec n) (y : BitVec n) := (domain n).filter (fun x => g x = y)

theorem reciprocal_fiber {n} (g : BitVec n → BitVec n) :
    (((domain n).image g).card : ℝ)/2^n = expect (fun x => 1 / ((fiber g (g x)).card : ℝ)) := by
  unfold expect; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to' (fun x (hx : x ∈ domain n) => Finset.mem_image_of_mem g hx)
    (fun y => (1:ℝ) / (fiber g y).card)]
  have inner (y) (hy : y ∈ (domain n).image g) : (∑ _x ∈ fiber g y, (1:ℝ)/(fiber g y).card) = 1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have pos : 0 < (fiber g (g x)).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    simp [Nat.cast_ne_zero.mpr pos.ne']
  change _ = ∑ y ∈ (domain n).image g, ∑ _x ∈ fiber g y, _
  rw [Finset.sum_congr rfl inner]; simp

end SHA256.Swan.UniformCube
