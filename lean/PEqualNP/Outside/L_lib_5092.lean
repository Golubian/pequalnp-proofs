import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5092

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

theorem mem_hull {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull k R x))]
  simp only [Finset.mem_univ, true_and]

def code {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

abbrev relP (p : Fin 7 → Bool) : Prop :=
  (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1

theorem mem_rel (p : Fin 7 → Bool) : p ∈ rel ↔ relP p := by
  unfold rel
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem rel_eq : rel = Finset.univ.filter relP := by
  ext p
  rw [mem_rel, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩

def e (n : Nat) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv)

theorem all_of {n : Nat} (P : (Fin n → Bool) → Prop) (h : ∀ a, P (e n a)) (p : Fin n → Bool) : P p := by
  have := h ((e n).symm p)
  rwa [Equiv.apply_symm_apply] at this

theorem sum_filter_e {n : Nat} {M : Type} [AddCommMonoid M] (Q : (Fin n → Bool) → Prop) [DecidablePred Q]
    (g : (Fin n → Bool) → M) :
    ∑ p ∈ Finset.univ.filter Q, g p = ∑ a, if Q (e n a) then g (e n a) else 0 := by
  rw [Finset.sum_filter]
  exact (Equiv.sum_comp (e n) (fun p => if Q p then g p else 0)).symm

def pt : Fin 7 → Bool := ![false, false, false, false, false, false, false]

def cN (p : Fin 7 → Bool) : Nat := if code p = 62 then 1 else if code p = 65 then 1 else if code p = 73 then 3 else if code p = 75 then 1 else if code p = 76 then 2 else if code p = 77 then 1 else if code p = 78 then 1 else if code p = 84 then 3 else if code p = 86 then 2 else if code p = 93 then 3 else if code p = 98 then 3 else if code p = 102 then 1 else if code p = 105 then 1 else if code p = 107 then 1 else if code p = 109 then 2 else if code p = 114 then 3 else if code p = 115 then 3 else if code p = 118 then 1 else if code p = 123 then 1 else if code p = 124 then 2 else if code p = 125 then 3 else if code p = 126 then 2 else 0

theorem pt_not_mem : pt ∉ rel := by
  rw [mem_rel]
  decide +kernel

theorem cast_eq_of_mod {k : Nat} (x y : Nat) (h : x % k = y % k) : (x : ZMod k) = (y : ZMod k) :=
  (ZMod.natCast_eq_natCast_iff' x y k).2 h

set_option maxRecDepth 100000 in
theorem h1 : (∑ p ∈ rel, cN p) % 4 = 1 % 4 := by
  rw [rel_eq, sum_filter_e]
  decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : ∀ i, (∑ p ∈ rel, cN p * (if p i = true then 1 else 0)) % 4 = (if pt i = true then 1 else 0) % 4 := by
  intro i
  rw [rel_eq, sum_filter_e]
  revert i
  decide +kernel

theorem pt_in : InHull 4 rel pt := by
  refine ⟨fun p => ((cN p : Nat) : ZMod 4), ?_, fun i => ?_⟩
  · have h := cast_eq_of_mod (k := 4) _ _ h1
    push_cast at h
    exact h
  · have h := cast_eq_of_mod (k := 4) _ _ (h2 i)
    push_cast at h
    unfold bit
    exact h

theorem main : ¬ (rel = hull 4 rel) := by
  intro h
  apply pt_not_mem
  have : pt ∈ hull 4 rel := (mem_hull rel pt).2 pt_in
  rw [h]; exact this

end PEqualNP.Outside.L_lib_5092

theorem PEqualNP.Outside.L_lib_5092 :
  ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
  rel = hull 4 rel) :=
  PEqualNP.Outside.L_lib_5092.main
