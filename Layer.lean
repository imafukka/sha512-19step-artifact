import RowMean
namespace SHA256.Swan.Layer
open SHA256.Swan.FiberImage SHA256.Swan.RowMean SHA256.Swan.CarryDuality

def taps {N} (r : BitVec N) := (List.finRange N).filter (fun i => r.getLsbD i.val)
def rows {n} (r : Fin (n+1) → BitVec (n+1)) :=
  (List.finRange n).map (fun j => taps (r j.castSucc))

private theorem parity_taps {N} (r w : BitVec N) :
    ((taps r).map (fun j => w.getLsbD j.val)).foldl (· ^^ ·) false = bitParity (r &&& w) := by
  have aux (k : Nat) :
      (((List.finRange k).filter (fun i => r.getLsbD i.val)).map (fun j => w.getLsbD j.val)).foldl
        (· ^^ ·) false = bitParityAux (r &&& w) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.finRange_succ_last]
      simp only [List.filter_append,List.map_append,List.foldl_append,List.filter_map,List.map_map]
      simp only [Function.comp_def,Fin.val_castSucc]
      rw [ih]
      cases h : r.getLsbD k <;> simp [h,bitParityAux,BitVec.getLsbD_and]
  exact aux N

private theorem filter_sum {α} (l : List α) (p : α → Bool) :
    (l.filter p).length = total l (fun i => (p i).toNat) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change _ = (p i).toNat + total l _
    rw [List.filter_cons]; cases h : p i <;> simp [ih,Nat.add_comm]

theorem free_count (n : Nat) (w : BitVec (n+1)) : (freeBits w).length = freeCount n w := by
  unfold freeBits freeCount
  rw [List.finRange_succ_last,List.filter_append,List.length_append, List.filter_map,List.length_map,filter_sum]
  simp [Nat.add_comm]; rfl

private theorem row_value {n} (r w : BitVec (n+1)) :
    ((bitParity (r &&& w)) && (freeBits w).any (fun i => r.getLsbD i.val)).toNat =
      rowEvent (boundary (taps r)) ((taps r).map (fun i => w.getLsbD i.val)) := by
  have support (i : Fin (n+1)) : i ∈ taps r ↔ r.getLsbD i.val = true := by simp [taps]
  have free : ((freeBits w).any (fun i => r.getLsbD i.val)) =
      (boundary (taps r) || !((taps r).map (fun i => w.getLsbD i.val)).all id) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,freeBits,List.mem_filter,List.mem_finRange,true_and,
      Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq,boundary,Bool.or_eq_true,
      List.all_eq_false,List.mem_map,id_eq,support]
    constructor
    · rintro ⟨i,hi,set⟩
      by_cases last : i.val+1=n+1
      · exact Or.inl ⟨i,set,last⟩
      · have idx := i.isLt
        exact Or.inr ⟨false, ⟨i,set,by simpa using hi (by omega)⟩,by decide⟩
    · rintro (⟨i,set,last⟩ | ⟨_,⟨i,set,rfl⟩,zero⟩)
      · exact ⟨i,by omega,set⟩
      · exact ⟨i,by simp_all,set⟩
  rw [free,← parity_taps]; rfl

theorem active_count {n} (r : Fin (n+1) → BitVec (n+1)) (L : BitVec (n+1) → BitVec (n+1))
    (rep : ∀ w (j : Fin (n+1)), (L w).getLsbD j.val = bitParity (r j &&& w))
    (w : BitVec (n+1)) : (activeRows r w (L w)).length = rowCount (rows r) w := by
  unfold activeRows rows rowCount
  rw [List.finRange_succ_last,List.filter_append,List.length_append,List.filter_map,List.length_map,filter_sum]
  simp only [Fin.val_last,Nat.lt_irrefl,decide_false,Bool.false_and,List.filter_cons, Bool.false_eq_true,ite_false,
    List.filter_nil,List.length_nil,Nat.add_zero,Function.comp_def,total,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left; intro j _
  simp only [Fin.val_castSucc,Nat.add_lt_add_iff_right,j.isLt,decide_true,Bool.true_and]
  rw [← row_value, ← rep w j.castSucc]; rfl

private theorem changes {α} (I : List α) (f g : α → Nat) (affected : α → Bool)
    (bound : ∀ i, f i ≤ g i + (affected i).toNat) :
    total I f ≤ total I g + total I (fun i => (affected i).toNat) := by
  induction I with
  | nil => exact Nat.le_refl 0
  | cons i I ih =>
    change f i + total I f ≤ (g i + total I g) + ((affected i).toNat + total I _)
    have := bound i; omega

private theorem event_le_one (b : Bool) (v : List Bool) : rowEvent b v ≤ 1 := by
  unfold rowEvent; cases (v.foldl (· ^^ ·) false && (b || !v.all id)) <;> decide

def degree {N} (rs : List (List (Fin N))) (j : Fin N) :=
  total rs (fun I => (decide (j ∈ I)).toNat)

theorem row_change {N} (rs : List (List (Fin N))) (i : Fin N) (w : BitVec N) :
    rowCount rs w ≤ rowCount rs (w ^^^ BitVec.twoPow N i.val) + degree rs i := by
  apply changes
  intro I
  by_cases mem : i ∈ I
  · simp only [mem,decide_true,Bool.toNat_true]; have := event_le_one (boundary I) (I.map (fun j => w.getLsbD j.val)); omega
  · have eq : I.map (fun j => (w ^^^ BitVec.twoPow N i.val).getLsbD j.val) =
        I.map (fun j => w.getLsbD j.val) := by
      apply List.map_congr_left; intro j hj
      have ne : j.val ≠ i.val := by intro h; exact mem (Fin.ext h ▸ hj)
      simp [ne]
    rw [eq]; simp only [mem,decide_false,Bool.toNat_false,Nat.add_zero,Nat.le_refl]

theorem free_change {n} (i : Fin (n+1)) (w : BitVec (n+1)) :
    freeCount n w ≤ freeCount n (w ^^^ BitVec.twoPow (n+1) i.val) + 1 := by
  have perturb := changes (List.finRange n) (fun j => (!w.getLsbD j.val).toNat)
    (fun j => (!(w ^^^ BitVec.twoPow (n+1) i.val).getLsbD j.val).toNat)
    (fun j => decide (j.val = i.val)) (by
      intro j; by_cases eq : j.val = i.val
      · have bound : (!w.getLsbD j.val).toNat ≤ 1 := by cases w.getLsbD j.val <;> decide
        simp only [eq,decide_true,Bool.toNat_true] at bound ⊢; omega
      · simp [eq, Ne.symm eq])
  have cnt : total (List.finRange n) (fun j => (decide (j.val = i.val)).toNat) ≤ 1 := by
    rw [← filter_sum]
    by_cases inside : i.val < n
    · let k : Fin n := ⟨i.val,inside⟩
      change _ ≤ [k].length
      apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
      intro j hj
      exact List.mem_singleton.mpr (Fin.ext (of_decide_eq_true (List.mem_filter.mp hj).2))
    · have h (j : Fin n) : ¬ j.val = i.val := by have := j.isLt; omega
      rw [List.filter_eq_nil_iff.mpr (by intro j _; simp [h])]; exact Nat.zero_le _
  unfold freeCount; omega

end SHA256.Swan.Layer
