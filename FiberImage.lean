import CarryDuality

namespace SHA256.Swan.FiberImage
open SHA256.Swan.CarryDuality

/-- Directions which vanish on the low n-1 positions marked by z. -/
def Vanishes {n : Nat} (z h : BitVec n) : Prop :=
  ∀ i, i+1 < n → z.getLsbD i = true → h.getLsbD i = false

private theorem pin_xor {n : Nat} (p a h b : BitVec n)
    (base : ∀ i, i+1 < n → p.getLsbD i = true → a.getLsbD i = b.getLsbD (i+1)) :
    (∀ i, i+1 < n → p.getLsbD i = true →
      (a ^^^ h).getLsbD i = b.getLsbD (i+1)) ↔ Vanishes p h := by
  constructor <;> intro H i hi hp <;> specialize H i hi hp <;>
    simp only [BitVec.getLsbD_xor, ← base i hi hp] at * <;>
    cases ha : a.getLsbD i <;> cases hh : h.getLsbD i <;> simp_all

private theorem carry_eq_translate {n : Nat} (x δ h : BitVec n) :
    carryVec (x ^^^ h) δ = carryVec x δ ↔ Vanishes (x ^^^ (x+δ)) h := by
  rw [carryVec_eq_iff, ← carryVec_xor_delta_eq]
  have base := (carryVec_eq_iff x δ (carryVec x δ)).mp rfl
  exact (and_iff_right base.1).trans (pin_xor _ _ _ _ base.2)

/-- The fiber at a planted point, intersected with its input-carry class,
is exactly the translate of the common homogeneous input and output pins. -/
theorem planted_fiber_iff {n : Nat} (L : BitVec n → BitVec n)
    (lin : ∀ a b, L (a ^^^ b) = L a ^^^ L b) (x δ h : BitVec n) :
    let z := x ^^^ (x+δ)
    (carryVec (x ^^^ h) δ = carryVec x δ ∧
      L ((x ^^^ h)+δ) - L (x ^^^ h) = L (x+δ) - L x) ↔
      Vanishes z h ∧ Vanishes (L z) (L h) := by
  dsimp only
  have cancel {a b : BitVec n} : a ^^^ (a ^^^ b) = b := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have base := (xorSub_iff (L x) (L (x ^^^ (x+δ))) (L (x+δ)-L x)).mp (by simp [lin, cancel])
  by_cases hc : carryVec (x ^^^ h) δ = carryVec x δ
  · have vz := (carry_eq_translate x δ h).mp hc
    have hz : (x ^^^ h) ^^^ ((x ^^^ h)+δ) = x ^^^ (x+δ) := by
      rw [← carryVec_xor_delta_eq, hc, carryVec_xor_delta_eq]
    have hzL := congrArg L hz
    simp only [lin] at hzL
    have hu : L ((x ^^^ h)+δ) = (L x ^^^ L h) ^^^ L (x ^^^ (x+δ)) := by
      rw [lin, ← hzL, cancel]
    rw [and_iff_right hc, and_iff_right vz, hu, lin x h, xorSub_iff, and_iff_right base.1]
    exact pin_xor _ _ _ _ base.2
  · have vz := fun h => hc ((carry_eq_translate x δ _).mpr h)
    exact ⟨fun h => False.elim (hc h.1), fun h => False.elim (vz h.1)⟩

/-- Enumerate directions supported on the listed bit positions. -/
def cube {n : Nat} : List (Fin n) → List (BitVec n)
  | [] => [0]
  | i :: is => let H := cube is
               H ++ H.map (fun h => h ^^^ BitVec.twoPow n i.val)

theorem cube_length {n : Nat} (I : List (Fin n)) :
    (cube I).length = 2^I.length := by
  induction I with
  | nil => rfl
  | cons i I ih => simp [cube, ih, Nat.pow_succ, Nat.mul_two]

private theorem toggle {n : Nat} (v : BitVec n) (i : Fin n) (j : Fin n) :
    (v ^^^ BitVec.twoPow n i.val).getLsbD j.val =
      (v.getLsbD j.val ^^ decide (i = j)) := by
  simp [Fin.ext_iff, eq_comm]

private theorem toggle_twice {n : Nat} (v m : BitVec n) : v ^^^ m ^^^ m = v := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_map_nd {n : Nat} (H : List (BitVec n)) (m : BitVec n) (hnd : H.Nodup) :
    (H.map (fun x => x ^^^ m)).Nodup := by
  apply List.pairwise_map.mpr
  apply hnd.imp
  intro _ _ ne eq
  exact ne (by simpa only [toggle_twice] using congrArg (fun z => z ^^^ m) eq)

/-- Membership in the coordinate subspace, including for the empty list. -/
theorem mem_cube {n : Nat} (I : List (Fin n)) (h : BitVec n) :
    h ∈ cube I ↔ ∀ j : Fin n, j ∉ I → h.getLsbD j.val = false := by
  induction I generalizing h with
  | nil =>
    simp only [cube, List.mem_singleton, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · rintro rfl; simp
    · intro z; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [show (0 : BitVec n).getLsbD j = false by simp]; exact z ⟨j,hj⟩
  | cons i I ih =>
    simp only [cube,List.mem_append,List.mem_map]
    constructor
    · rintro (hm | ⟨v,hv,rfl⟩) j hj
      · exact (ih h).mp hm j (fun hi => hj (List.mem_cons_of_mem _ hi))
      · have ne : i ≠ j := by rintro rfl; exact hj List.mem_cons_self
        rw [toggle, (ih v).mp hv j (fun hi => hj (List.mem_cons_of_mem _ hi))]; simp [ne]
    · intro valid
      by_cases bit : h.getLsbD i.val = false
      · left; apply (ih h).mpr; intro j hj
        by_cases ij : i = j
        · simpa [← ij] using bit
        · exact valid j (by simp [Ne.symm ij, hj])
      · right
        refine ⟨h ^^^ BitVec.twoPow n i.val, (ih _).mpr ?_, toggle_twice _ _⟩
        intro j hj
        by_cases ij : i = j
        · subst j; rw [toggle]; cases hh : h.getLsbD i.val <;> simp_all
        · rw [toggle, valid j (by simp [Ne.symm ij, hj])]; simp [ij]

theorem cube_nodup {n : Nat} (I : List (Fin n)) (nd : I.Nodup) : (cube I).Nodup := by
  induction I with
  | nil => simp [cube]
  | cons i I ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨ih nd', xor_map_nd _ _ (ih nd'), ?_⟩
    intro x hx y hy eq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hbit := congrArg (fun w : BitVec n => w.getLsbD i.val) eq
    rw [toggle, (mem_cube I x).mp hx i fresh, (mem_cube I v).mp hv i fresh] at hbit
    simp at hbit

theorem cube_closed {n : Nat} (I : List (Fin n)) (a b : BitVec n)
    (ha : a ∈ cube I) (hb : b ∈ cube I) : a ^^^ b ∈ cube I := by
  apply (mem_cube _ _).mpr
  intro j hj; rw [BitVec.getLsbD_xor, (mem_cube I a).mp ha j hj, (mem_cube I b).mp hb j hj]; rfl

def freeBits {n : Nat} (z : BitVec n) : List (Fin n) :=
  (List.finRange n).filter (fun i => !(decide (i.val+1<n) && z.getLsbD i.val))

private theorem mem_free {n : Nat} (z : BitVec n) (i : Fin n) :
    i ∈ freeBits z ↔ ¬ (i.val+1<n ∧ z.getLsbD i.val = true) := by
  by_cases lo : i.val+1<n <;> simp [freeBits, lo]

theorem free_cube {n : Nat} (z h : BitVec n) :
    h ∈ cube (freeBits z) ↔ Vanishes z h := by
  rw [mem_cube]
  constructor
  · intro hm i hi set
    exact hm ⟨i,by omega⟩ (fun mem => (mem_free _ _).mp mem ⟨hi,set⟩)
  · intro hz j hj
    have := (not_congr (mem_free z j)).mp hj
    obtain ⟨lo,bit⟩ := Classical.not_not.mp this
    exact hz j.val lo bit

/-- Each row is stored as the mask of inputs used in its parity. -/
def activeRows {n : Nat} (row : Fin n → BitVec n) (z out : BitVec n) : List (Fin n) :=
  (List.finRange n).filter fun j =>
    decide (j.val+1<n) && out.getLsbD j.val &&
      (freeBits z).any (fun i => (row j).getLsbD i.val)

private theorem filterEqs_mem {n : Nat} (rs : List (BitVec n)) (H : List (BitVec n)) (v : BitVec n) :
    v ∈ filterLinearEqs rs H ↔ v ∈ H ∧ ∀ r ∈ rs, bitParity (r &&& v) = false := by
  induction rs generalizing H with
  | nil => simp [filterLinearEqs]
  | cons r rs ih =>
    change v ∈ filterLinearEqs rs (H.filter _) ↔ _
    rw [ih]
    simp [and_assoc]

private theorem disjoint_zero {n : Nat} (r h : BitVec n) (I : List (Fin n))
    (hm : h ∈ cube I) (off : ∀ i ∈ I, r.getLsbD i.val = false) : r &&& h = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases mem : (⟨i,hi⟩ : Fin n) ∈ I
  · have := off ⟨i,hi⟩ mem
    rw [BitVec.getLsbD_and, this]; simp
  · have := (mem_cube I h).mp hm ⟨i,hi⟩ mem
    rw [BitVec.getLsbD_and, this]; simp

private theorem parity_zero (n : Nat) : bitParity (0 : BitVec n) = false := by
  have aux (k : Nat) : bitParityAux (0 : BitVec n) k = false := by
    induction k with
    | zero => rfl
    | succ k ih => unfold bitParityAux; rw [ih]; simp
  exact aux n

def kernelList {n : Nat} (row : Fin n → BitVec n) (z out : BitVec n) :=
  filterLinearEqs ((activeRows row z out).map row) (cube (freeBits z))

theorem mem_kernelList {n : Nat} (row : Fin n → BitVec n) (L : BitVec n → BitVec n)
    (rep : ∀ v (i : Fin n), (L v).getLsbD i.val = bitParity (row i &&& v))
    (z h : BitVec n) : h ∈ kernelList row z (L z) ↔ Vanishes z h ∧ Vanishes (L z) (L h) := by
  rw [kernelList, filterEqs_mem, free_cube]
  constructor
  · rintro ⟨vh,eqs⟩; refine ⟨vh, ?_⟩
    intro j hj set; let idx : Fin n := ⟨j,by omega⟩
    change (L h).getLsbD idx.val = false
    rw [rep]
    by_cases act : (freeBits z).any (fun i => (row idx).getLsbD i.val) = true
    · apply eqs _ (List.mem_map.mpr ⟨idx, ?_, rfl⟩)
      simp [activeRows, idx, hj, set] at act ⊢
      exact act
    · rw [disjoint_zero _ _ _ ((free_cube z h).mpr vh) (by simpa using act), parity_zero]
  · rintro ⟨vh,oh⟩; refine ⟨vh, ?_⟩
    intro r hr
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hr
    have m := (List.mem_filter.mp mem).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at m
    exact (rep h j).symm.trans (oh j.val m.1.1 m.1.2)

theorem planted_kernel {n : Nat} (row : Fin n → BitVec n) (L : BitVec n → BitVec n)
    (lin : ∀ a b, L (a ^^^ b) = L a ^^^ L b)
    (rep : ∀ v (i : Fin n), (L v).getLsbD i.val = bitParity (row i &&& v))
    (x δ h : BitVec n) :
    (carryVec (x ^^^ h) δ = carryVec x δ ∧ L ((x ^^^ h)+δ)-L (x ^^^ h) = L (x+δ)-L x) ↔
      h ∈ kernelList row (x ^^^ (x+δ)) (L (x ^^^ (x+δ))) :=
  (planted_fiber_iff L lin x δ h).trans (mem_kernelList row L rep _ h).symm

theorem kernel_card_lower {n : Nat} (row : Fin n → BitVec n) (z out : BitVec n) :
    2 ^ (freeBits z).length ≤ 2 ^ (activeRows row z out).length * (kernelList row z out).length := by
  have nd : (freeBits z).Nodup := (List.nodup_finRange n).filter _
  simpa only [kernelList, cube_length, List.length_map] using
    filterLinearEqs_card_bound ((activeRows row z out).map row) (cube (freeBits z))
      (cube_nodup _ nd) (cube_closed _)

/-- Uniform counting measure before division by the size of the word space. -/
def words (n : Nat) := cube (List.finRange n)
def mass {n : Nat} (f : BitVec n → Nat) := ((words n).map f).sum

private theorem all_words {n : Nat} (v : BitVec n) : v ∈ words n := by
  simp [words, mem_cube]

private theorem mass_reindex {n : Nat} (g inv : BitVec n → BitVec n)
    (left : ∀ v, inv (g v) = v) (right : ∀ v, g (inv v) = v) (f : BitVec n → Nat) :
    mass (fun v => f (g v)) = mass f := by
  have nd := cube_nodup (List.finRange n) (List.nodup_finRange n)
  have pm : ((words n).map g).Perm (words n) := by
    apply (List.perm_ext_iff_of_nodup _ nd).mpr
    · intro v
      exact ⟨fun _ => all_words _, fun _ => List.mem_map.mpr ⟨inv v,all_words _,right v⟩⟩
    · apply List.pairwise_map.mpr
      exact nd.imp (by intro a b ne eq; exact ne (by simpa only [left] using congrArg inv eq))
  simpa only [mass,List.map_map,Function.comp_def] using (pm.map f).sum_nat

/-- Uniformity for every statistic and every fixed planted input. -/
theorem uniform_difference {n : Nat} (x : BitVec n) (f : BitVec n → Nat) :
    mass (fun δ => f (x ^^^ (x+δ))) = mass f :=
  mass_reindex _ (fun z => (x ^^^ z)-x) (xor_add_left_inv x) (xor_add_right_inv x) f

private theorem mass_add {n : Nat} (f g : BitVec n → Nat) :
    mass (fun w => f w + g w) = mass f + mass g := by
  unfold mass
  induction words n with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem mass_const (n k : Nat) : mass (n := n) (fun _ => k) = 2^n*k := by
  have aux (ws : List (BitVec n)) : (ws.map (fun _ => k)).sum = ws.length*k := by
    induction ws with
    | nil => simp
    | cons w ws ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [mass,aux]; simp [words,cube_length]

private theorem integrate_bit {n : Nat} (i : Fin n) (g : BitVec n → Bool → Nat)
    (stable : ∀ w b, g (w ^^^ BitVec.twoPow n i.val) b = g w b) :
    2 * mass (fun w => g w (w.getLsbD i.val)) = mass (fun w => g w false + g w true) := by
  let flip := fun w : BitVec n => w ^^^ BitVec.twoPow n i.val
  have hh := mass_reindex flip flip (fun w => toggle_twice w _) (fun w => toggle_twice w _)
    (fun w => g w (w.getLsbD i.val))
  rw [Nat.two_mul]
  calc
    _ = mass (fun w => g (flip w) ((flip w).getLsbD i.val) + g w (w.getLsbD i.val)) := by
      rw [mass_add, hh]
    _ = _ := by
      apply congrArg mass; funext w
      dsimp only [flip]; rw [stable,toggle]; cases w.getLsbD i.val <;> simp [Nat.add_comm]

/-- Joint counting law for an arbitrary ordered list of distinct bit positions. -/
def boolSum : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | k+1, f => boolSum k (fun bs => f (false :: bs) + f (true :: bs))

theorem independent_bits {n : Nat} (I : List (Fin n)) (nd : I.Nodup) (f : List Bool → Nat) :
    2^I.length * mass (n := n) (fun w => f (I.map (fun j => w.getLsbD j.val))) =
      2^n * boolSum I.length f := by
  induction I generalizing f with
  | nil => simp [boolSum,mass_const]
  | cons i I ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    let bits := fun w : BitVec n => I.map (fun j => w.getLsbD j.val)
    have stable (w : BitVec n) : bits (w ^^^ BitVec.twoPow n i.val) = bits w := by
      apply List.map_congr_left; intro j mem
      have ne : i ≠ j := by rintro rfl; exact fresh mem
      rw [toggle]; simp [ne]
    have hb := integrate_bit i (fun w b => f (b :: bits w)) (by intro w b; rw [stable])
    simp only [List.length_cons,List.map_cons,Nat.pow_succ,Nat.mul_assoc,boolSum]
    change 2^I.length * (2 * mass (fun w => f (w.getLsbD i.val :: bits w))) = _
    rw [hb]
    exact ih tail (fun bs => f (false :: bs) + f (true :: bs))

private theorem split_power {n} (H : List (BitVec n)) (r : BitVec n)
    (nd : H.Nodup) (closed : ∀ a b, a ∈ H → b ∈ H → a ^^^ b ∈ H)
    (d : Nat) (size : H.length = 2^d) :
    ∃ k, (H.filter (fun v => bitParity (r &&& v) == false)).length = 2^k := by
  let p := fun v : BitVec n => bitParity (r &&& v)
  let A := H.filter (fun v => p v == false)
  let B := H.filter p
  have partition (l : List (BitVec n)) :
      l.length = (l.filter (fun v => p v == false)).length + (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons v l ih => cases h : p v <;> simp [h] at ih ⊢ <;> omega
  have part : H.length = A.length + B.length := partition H
  by_cases empty : B = []
  · exact ⟨d,by change A.length = _; simp [empty] at part; omega⟩
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil B empty
  obtain ⟨inH,pg⟩ := List.mem_filter.mp hg
  change bitParity (r &&& g) = true at pg
  have eq : (A.map (fun v => v ^^^ g)).Perm B := by
    apply (List.perm_ext_iff_of_nodup (xor_map_nd _ _ (nd.filter _)) (nd.filter _)).mpr
    intro v; constructor
    · intro hv; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      obtain ⟨mem,pu⟩ := List.mem_filter.mp hu
      exact List.mem_filter.mpr ⟨closed _ _ mem inH,by
        change bitParity (r &&& (u ^^^ g)) = true
        rw [bitParity_and_xor, show bitParity (r &&& u) = false from beq_iff_eq.mp pu, pg]; rfl⟩
    · intro hv; obtain ⟨mem,pv⟩ := List.mem_filter.mp hv
      apply List.mem_map.mpr; refine ⟨v ^^^ g,List.mem_filter.mpr ⟨closed _ _ mem inH,?_⟩,toggle_twice _ _⟩
      change (bitParity (r &&& (v ^^^ g)) == false) = true
      change bitParity (r &&& v) = true at pv
      rw [bitParity_and_xor,pv,pg]; rfl
  have same : A.length = B.length := by simpa using eq.length_eq
  have positive : B.length > 0 := List.length_pos_iff.mpr empty
  cases d with
  | zero => simp at size; omega
  | succ k => exact ⟨k,by change A.length = _; rw [Nat.pow_succ] at size; omega⟩

private theorem eqs_subspace {n} (rs : List (BitVec n)) (H : List (BitVec n)) (nd : H.Nodup)
    (closed : ∀ a b, a ∈ H → b ∈ H → a ^^^ b ∈ H) (zero : (0 : BitVec n) ∈ H)
    (power : ∃ d, H.length = 2^d) :
    let K := filterLinearEqs rs H
    K.Nodup ∧ (0 : BitVec n) ∈ K ∧ (∀ a b, a ∈ K → b ∈ K → a ^^^ b ∈ K) ∧ ∃ d, K.length = 2^d := by
  induction rs generalizing H with
  | nil => exact ⟨nd,zero,closed,power⟩
  | cons r rs ih =>
    obtain ⟨d,hd⟩ := power
    exact ih _ (nd.filter _) (by
      intro a b ha hb
      obtain ⟨ma,pa⟩ := List.mem_filter.mp ha
      obtain ⟨mb,pb⟩ := List.mem_filter.mp hb
      refine List.mem_filter.mpr ⟨closed _ _ ma mb,?_⟩
      change (bitParity (r &&& (a ^^^ b)) == false) = true
      rw [bitParity_and_xor,show bitParity (r &&& a) = false from beq_iff_eq.mp pa,
        show bitParity (r &&& b) = false from beq_iff_eq.mp pb]; rfl)
      (List.mem_filter.mpr ⟨zero,by simp; exact parity_zero n⟩) (split_power H r nd closed d hd)

/-- The homogeneous direction space contains zero, is XOR-closed, and has exactly
2^d distinct elements. The lower bound on d is the positive part of free minus active. -/
theorem kernel_dimension {n} (row : Fin n → BitVec n) (z out : BitVec n) :
    let K := kernelList row z out
    K.Nodup ∧ (0 : BitVec n) ∈ K ∧ (∀ a b, a ∈ K → b ∈ K → a ^^^ b ∈ K) ∧
      ∃ d, K.length = 2^d ∧ (freeBits z).length - (activeRows row z out).length ≤ d := by
  let I := freeBits z
  have nd : I.Nodup := (List.nodup_finRange n).filter _
  obtain ⟨a,b,c,⟨d,hd⟩⟩ := eqs_subspace ((activeRows row z out).map row) (cube I)
    (cube_nodup I nd) (cube_closed _) ((mem_cube I 0).mpr (by simp)) ⟨_,cube_length I⟩
  refine ⟨a,b,c,d,hd,?_⟩
  have h := kernel_card_lower row z out
  change (kernelList row z out).length = 2^d at hd
  rw [hd,← Nat.pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega
end SHA256.Swan.FiberImage
