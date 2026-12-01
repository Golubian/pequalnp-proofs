import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4422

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

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))

abbrev relP (p : Fin 4 → Bool) : Prop :=
  (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1

theorem mem_rel (p : Fin 4 → Bool) : p ∈ rel ↔ relP p := by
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

theorem inHull_of_mem {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∈ R) : InHull k R x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_ite_eq' R x]; simp [hx]
  · simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' R x]; simp [hx]

def aff {n k : Nat} (a : Fin n → ZMod k) (b : ZMod k) (p : Fin n → Bool) : ZMod k :=
  b + ∑ i, a i * bit k (p i)

theorem not_inHull {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (a : Fin n → ZMod k) (b : ZMod k)
    (hR : ∀ p ∈ R, aff a b p = 0) (hx : aff a b x ≠ 0) : ¬ InHull k R x := by
  rintro ⟨c, h1, h2⟩
  apply hx
  have h0 : ∑ p ∈ R, c p * aff a b p = 0 := Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])
  rw [← h0]
  unfold aff
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← h2 i, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

def nv {n : Nat} (A : Fin n → Nat) (B : Nat) (p : Fin n → Bool) : Nat :=
  B + ((List.finRange n).map (fun i => A i * (if p i = true then 1 else 0))).sum

theorem aff_nv {n k : Nat} (A : Fin n → Nat) (B : Nat) (p : Fin n → Bool) :
    aff (fun i => (A i : ZMod k)) (B : ZMod k) p = ((nv A B p : Nat) : ZMod k) := by
  unfold aff nv bit
  rw [← Fin.sum_univ_def]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem zmod_zero (x : Nat) : ((x : ZMod 3) = 0) ↔ x % 3 = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

def FN : List ((Fin 4 → Nat) × Nat) := [((fun i => 0), 1)]

set_option maxRecDepth 100000 in
theorem hFa : ∀ a ∈ List.finRange (2 ^ 4), relP (e 4 a) → ∀ f ∈ FN, nv f.1 f.2 (e 4 a) % 3 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hXa : ∀ a ∈ List.finRange (2 ^ 4), ¬ relP (e 4 a) → ∃ f ∈ FN, nv f.1 f.2 (e 4 a) % 3 ≠ 0 := by
  decide +kernel

theorem main : rel = hull 3 rel := by
  ext x
  rw [mem_hull]
  constructor
  · exact inHull_of_mem rel x
  · intro h
    rw [mem_rel]
    by_contra hx
    obtain ⟨f, hf, hne⟩ := all_of (fun p => ¬ relP p → ∃ f ∈ FN, nv f.1 f.2 p % 3 ≠ 0)
      (fun a => hXa a (List.mem_finRange a)) x hx
    refine not_inHull rel x (fun i => (f.1 i : ZMod 3)) (f.2 : ZMod 3) (fun p hp => ?_) ?_ h
    · rw [aff_nv, zmod_zero]
      exact all_of (fun p => relP p → ∀ f ∈ FN, nv f.1 f.2 p % 3 = 0)
        (fun a => hFa a (List.mem_finRange a)) p ((mem_rel p).1 hp) f hf
    · rw [aff_nv]
      exact fun h0 => hne ((zmod_zero _).1 h0)

end PEqualNP.Outside.L_lib_4422

theorem PEqualNP.Outside.L_lib_4422 :
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 4 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
    @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 4 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
  rel = hull 3 rel :=
  PEqualNP.Outside.L_lib_4422.main
