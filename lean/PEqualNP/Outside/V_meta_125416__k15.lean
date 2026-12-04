import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125416__k15_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2

section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk

abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 12718920155

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (12718920155 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)


/-! ## freek15 additions (type-free, free NOT): packed transports, Bool batches, root expansion -/

/-- packed swap list: each swap (a,b) is one base-4096 digit `1 + 64*a + b` (a b < 64), least significant first;
a zero digit ends the list. -/
def unpackSwF : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)

abbrev unpackSw (h : ℕ) : List (ℕ × ℕ) := unpackSwF 96 h

/-- one transport side condition as a Bool (the three side goals of `transportA`). -/
def chkTr (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')

theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : chkTr xs M M' A A' = true) (hs : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

/-- projections out of a `&&`-batched Bool fact (`a && b` is left-nested by the parser). -/
theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

/-- input-set weakening as a Bool side condition (same as `subRefuteFrom_mono`). -/
theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h hs

/-- root expansion (odinfree `l4`): a root list L at fuel k+3 is refuted when no state of L is a goal and every
child state (`kidsL` at k+2, in `List.flatMap` order) is refuted at fuel k+2. The child list can be chunked with
`all_first` / `all_next`, and expanded again. -/
theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : RootFree M A K req) : RootFree M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor

theorem maskList_sublist : ∀ (L : List ℕ) (am : ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x

lemma inpAll_cell_nodup : (INP_ALL.map (· &&& CELL_FULL)).Nodup := by decide +kernel

def chkKill (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms CELL_FULL) Ms && !Nat.beq (Nat.land TARGET_FULL Ms) 0 &&
  !Nat.beq (Nat.land TARGET_FULL Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)

theorem killP {Ms Ks K m : ℕ} (h : chkKill Ms Ks K (inpA m) = true) (hL : SubRefuteFrom Ms (inpA m) Ks) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& CELL_FULL = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : TARGET_FULL &&& Ms ≠ 0 := fun he => by simp [land_eq, he] at ht0b
  have ht1 : TARGET_FULL &&& Ms ≠ Ms := fun he => by simp [land_eq, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& CELL_FULL) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm CELL_FULL Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := livePor_to_trace hpor
  have hinv : ∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := liveTrace_proj_submat (M := CELL_FULL) (M' := Ms)
    (target := TARGET_FULL &&& CELL_FULL) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& CELL_FULL)).Sublist (INP_ALL.map (· &&& CELL_FULL)) :=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& CELL_FULL)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2

theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'

def m60F : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range NM)).length - 1

theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL INP_ALL K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& CELL_FULL) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := mem_mkInpwA (hlsub.subset hw)
    have htt : w.tt = y &&& CELL_FULL := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

theorem N {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFree M A K req:=prove_rootFreeS hchk hL hRoots
theorem O {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefuteFrom M A K:=prove_submatAS hchk hL hRoots
abbrev X (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=SubRefuteFrom M A k
abbrev T (M:ℕ) (A:List ℕ) (K:ℕ) (q:List ℕ):Prop:=RootFree M A K q
theorem U (xs:List (ℕ×ℕ)) {M M2 k:ℕ} {A A2:List ℕ} (h:chkTr xs M M2 A A2=true) (hs:SubRefuteFrom M2 A2 k):SubRefuteFrom M A k:=transportP xs h hs
theorem Y (am:ℕ) {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefuteFrom M (inpA am) k:=subRefuteFrom_of_full am h
theorem Z {M k:ℕ} {A A2:List ℕ} (h:A.all (fun a=>A2.contains a)=true) (hs:SubRefuteFrom M A2 k):SubRefuteFrom M A k:=weakA h hs
theorem B (w:ℕ) {M K:ℕ} {A A2 q:List ℕ} (hA:A.all (fun a=>a==w||A2.contains a)=true) (h1:RootFree M A2 K q) (h2:RootFree M A K (w::q)):RootFree M A K q:=rootFree_split w hA h1 h2
theorem E {α:Type} {P:α→Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x):∀ x ∈ a::l, P x:=bc ha hl
theorem J {α:Type} {P:α→Prop}:∀ x ∈ ([]:List α), P x:=ball_nil
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=andL (andL (andL h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=andR (andL (andL h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=andR (andL h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=andR h
abbrev Rt (M t:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (okRoot m g b K)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Rq (M t:ℕ) (L:List (ℕ×ℕ)) (A q:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (fun l=>reqIn M q l && okRoot m g b K l)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Fn (M t n m g K:ℕ) (s:St):Bool:=!noptF M t n m g K s.ls s.pz s.ws
abbrev AQ:=3461133
abbrev AR:=7987230
abbrev AS:=7190208
abbrev AT:=1331205
abbrev AU:=1863687
abbrev AW:=5857302
abbrev D9:=839068850
abbrev EA:=453097152
abbrev EB:=869010675
abbrev EC:=771943342
abbrev ED:=494143325
abbrev Ea:=671252520
abbrev Eb:=671091240
abbrev Ec:=687868480
abbrev Ed:=715825194
abbrev Ee:=392000960
abbrev Ef:=664535079
abbrev Eg:=238551054
abbrev Eh:=511180830
abbrev Ei:=647651366
abbrev Ej:=119304192
abbrev Ek:=771940398
abbrev El:=596523200
abbrev Em:=939524152
abbrev En:=251720655
abbrev Eo:=503441310
abbrev Ep:=443129856
abbrev Er:=855846963
abbrev Es:=788532207
abbrev Et:=800852975
abbrev Eu:=732868608
abbrev Ev:=903089525
abbrev Ew:=630458725
abbrev Ex:=426088000
abbrev Ey:=426086400
abbrev Ez:=639258627
abbrev l3:=0x40839a3024543e058c51e4865647096036e11852630df
abbrev l5:=4363141380
abbrev l6:=0xffffffffffffffffffffffffffffffffffff
abbrev lA:=0xfffffffffffffffffffffffffffffffffffffff
abbrev lB:=0x7ffffffffffffffffffffffff
abbrev lD:=66537656189
abbrev lF:=1090785345
abbrev lG:=34905131040
abbrev lI:=32220241950
abbrev lJ:=0xffffffffffffffffffffffffffffffff
abbrev lK:=66537902141
abbrev lM:=64340868859
abbrev lP:=31146233885
abbrev lQ:=8726282760
abbrev lR:=0xffffffffffffffff
abbrev lS:=25088062935
abbrev lT:=33294251999
abbrev lU:=385971671
abbrev lV:=17452565520
abbrev lW:=0x7ffffffffffffffffffffff
abbrev lX:=0xfffffffffffffffffffffffff
abbrev lZ:=32723558430
abbrev lr:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev lt:=0xffffffffffffffffffffffff
abbrev lu:=0x3fffffffffffffffffffffffffffffffffffff
abbrev lv:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev lw:=68719476735
abbrev lx:=0x7fffffffffffffff
abbrev ly:=788724719
abbrev m4:=62159588985
abbrev m6:=64356331579
abbrev m7:=31146235741
abbrev m8:=0xfffffffffffffffffffff
abbrev m9:=922975735
abbrev mD:=855850227
abbrev mE:=664697319
abbrev mH:=32715694110
abbrev mM:=637686219
abbrev mN:=151038500
abbrev mO:=0x601230a101f1640e2
abbrev mQ:=25088061463
abbrev mR:=16515072
abbrev mT:=12718920155
abbrev mU:=56000556580
abbrev mZ:=33294251968
abbrev mh:=766958445
abbrev mi:=1056964608
abbrev mk:=0xfffffffffffffff
abbrev mn:=2233928386592
abbrev mo:=33806219231
abbrev mq:=67645734912
abbrev mr:=766774125
abbrev mt:=2181570690
abbrev mu:=766955565
abbrev n2:=10537357337
abbrev n3:=56000544804
abbrev n4:=12650221787
abbrev n5:=51690647072
abbrev n7:=0x7fffffffffffff
abbrev nF:=62292467770
abbrev nG:=30072225820
abbrev nK:=869216307
abbrev nM:=721599211
abbrev nZ:=30534533148
abbrev nf:=8521760
abbrev ng:=0x41259871e28c0601240a101f1630e2
abbrev nl:=545392672
abbrev np:=10537140569
abbrev nq:=56000515620
abbrev nr:=258048
abbrev ny:=587345955
abbrev oF:=0x820820820820
abbrev oI:=0x4f65b1c94d57e134311115075c2ca5d68e244400d
abbrev oJ:=27917395584
abbrev oK:=32220241920
abbrev oL:=22900901205
abbrev oM:=11108171802
abbrev oN:=21615386628
abbrev oO:=49085337600
abbrev oR:=3591983571
abbrev oS:=0x3464023853044433c14c35865024815c554465e71e69e61c1c52832061842c22417e48a48247a2
abbrev oV:=822086769
abbrev oW:=687868521
abbrev oX:=664694823
abbrev oY:=0x820820820820820
abbrev oc:=11451115
abbrev ol:=596520960
abbrev om:=654473703
abbrev on:=30072225792
abbrev oo:=30064772892
abbrev oq:=0x8c67818447c2885803
abbrev os:=34359738367
abbrev ou:=63250341946
abbrev ov:=31146116957
abbrev ow:=31146235712
abbrev ox:=21496079364
abbrev oy:=11812819419
abbrev oz:=21481432580
abbrev p0:=10739073050
abbrev p3:=21481168900
abbrev p4:=161745444
abbrev p5:=49085156160
abbrev p6:=28998219456
abbrev p7:=0x5cc75250968f4c71d364d3597df04159328771940d89f10148760d54a6d0
abbrev p8:=0x69d08b10914c0070ca048517391823
abbrev p9:=0x6d00411c764d4d33597df71168f752
abbrev pA:=55616679987
abbrev pB:=65446871100
abbrev pC:=62277267130
abbrev pD:=31632774976
abbrev pE:=587348160
abbrev pF:=318846144
abbrev pG:=9150170671482912
abbrev pH:=630607909
abbrev pL:=0x6d969a0cd01008e04f11115255351425018d20f1ce2912d284d79080e7cf8918d2
abbrev pP:=570564642
abbrev pQ:=620759397
abbrev pR:=27924209664
abbrev pS:=44711283264
abbrev pT:=21481422852
abbrev pU:=40812306432
abbrev pV:=30534534940
abbrev pW:=23628177430
abbrev pX:=28353601536
abbrev pY:=251719695
abbrev pZ:=30064885788
abbrev pp:=2080
abbrev ps:=30072111132
abbrev pt:=22906404885
abbrev pu:=26172456984
abbrev pv:=22900901184
abbrev pw:=61069066296
abbrev px:=0x75d2cb8e31455d7451
abbrev py:=32212379550
abbrev q0:=3670030
abbrev q1:=25082032151
abbrev q2:=22906404864
abbrev q3:=38168309760
abbrev q4:=20719939584
abbrev q5:=30534534912
abbrev q6:=50164067200
abbrev q7:=12180345307
abbrev q8:=21625873924
abbrev q9:=30064887580
abbrev qA:=10383399
abbrev qB:=61069069880
abbrev qC:=0x5d775d8e34512cb145
abbrev qE:=31632656221
abbrev qF:=59070443575
abbrev qH:=133152
abbrev qI:=0xa10600e216412301f
abbrev qJ:=0x20820820820820820
abbrev qM:=323825664
abbrev qN:=681574440
abbrev qO:=218104653
abbrev qP:=391999488
abbrev qQ:=889195893
abbrev qR:=391999511
abbrev qS:=4294967295
abbrev qT:=12247086
abbrev qU:=0xffffffffffff
abbrev qW:=0x6d65500411c76534cd3597df71759160d48d69550f7585d2
abbrev qX:=1039650877
abbrev qa:=0x40d59364870768960b74c6ca10189f
abbrev qb:=0x1c771168f75264d60e6d04d30417df
abbrev qc:=11983725
abbrev qg:=352322880
abbrev qh:=579477504
abbrev qi:=704815146
abbrev qj:=630456357
abbrev qk:=749731884
abbrev ql:=9664811033
abbrev qm:=783999022
abbrev qn:=323826880
abbrev qo:=855641331
abbrev qp:=605028681
abbrev qq:=937393655
abbrev qr:=3408717
abbrev qs:=7722845
abbrev qt:=60129771576
abbrev qu:=28353495040
abbrev qv:=27263078400
abbrev qw:=31625054016
abbrev qy:=32212379520
abbrev qz:=27262977600
abbrev r3:=14176748352
abbrev r4:=0x5988a471e28c412106
abbrev r5:=0x14344f75b8e15d52c9
abbrev r6:=0x54a50958b4c85cc487
abbrev r7:=30541873180
abbrev r8:=0x55724b0c53d16dd863
abbrev r9:=11106598938
abbrev rA:=285213777
abbrev rC:=754977645
abbrev rD:=698781737
abbrev rE:=0x31f42289028a59671c1043617cf1c94d565b043464
abbrev rF:=639259075
abbrev rH:=605180233
abbrev rI:=161778212
abbrev rJ:=0x6dd69a0c508255751424b20885178d80e7cf8908d2
abbrev rK:=0x54a50958b4c75cc4880413dc39b41d35945e31a7df
abbrev rM:=801042479
abbrev rN:=0x417df68f75264d60e6d07115095cc4c748854a58b
abbrev rP:=1048575
abbrev rQ:=3591983123
abbrev rR:=4032
abbrev rT:=0x6d071164e68f75260d
abbrev rU:=40358903808
abbrev rV:=0x1931d42152562972d8
abbrev rW:=31146233856
abbrev rX:=18538893312
abbrev rY:=26843648000
abbrev rZ:=29444124672
abbrev ra:=25769902104
abbrev rb:=15032386432
abbrev rc:=49073359680
abbrev rd:=0x6037557096e164f7848d688a7d01852d71d115304d4d2
abbrev re:=32723558400
abbrev rf:=53435433009
abbrev rg:=53448278065
abbrev rh:=64440483900
abbrev ri:=44722196480
abbrev rj:=31625170973
abbrev rk:=31632773149
abbrev rl:=25088061440
abbrev rn:=21496078340
abbrev rs:=100687878
abbrev rt:=234938382
abbrev ru:=306782208
abbrev rv:=0x5984948a47a071275160e64d68f6d028c188106002
abbrev rx:=11182122
abbrev rz:=117469191
abbrev s3:=1863680
abbrev s4:=0x31150948b58754a5cc4c80057a361d
abbrev s5:=0x3434053823014463c44d565b1c97e1
abbrev s6:=14377014
abbrev s7:=0x2832052c61c218124471b40f5958a1
abbrev s8:=0x3117a319d49760b0051da21b25c2de
abbrev sB:=839061715
abbrev sC:=605179913
abbrev sD:=161775652
abbrev sE:=783810606
abbrev sF:=738200364
abbrev sG:=302064768
abbrev sH:=755161965
abbrev sI:=654313959
abbrev sJ:=460173312
abbrev sK:=732868651
abbrev sL:=906187219
abbrev sQ:=7518056448
abbrev sR:=195567
abbrev sS:=9664811353
abbrev sU:=5857280
abbrev sV:=16788512
abbrev sW:=10117120
abbrev sX:=0x58371b40f1158a12895c64c2544481
abbrev sY:=0x41259828c0a101f1240e216306071e
abbrev sZ:=6124992
abbrev sc:=21609095172
abbrev sd:=28353601562
abbrev se:=27269632000
abbrev sf:=11799405
abbrev sg:=31632656192
abbrev sh:=57811402805
abbrev si:=22906490901
abbrev sj:=0x820820820820820820
abbrev sk:=25438244
abbrev sl:=47994372096
abbrev sn:=65514246013
abbrev so:=62174531193
abbrev sp:=12650745883
abbrev sq:=51705585696
abbrev sr:=21481424388
abbrev ss:=46892494848
abbrev su:=25082033600
abbrev sv:=11812819392
abbrev sw:=21481432576
abbrev sx:=117469184
abbrev sy:=553785408
abbrev t9:=587204800
abbrev tA:=15036112896
abbrev tB:=40349206848
abbrev tC:=22900899861
abbrev tD:=20724920320
abbrev tE:=31625054045
abbrev tF:=57797512565
abbrev tG:=16110060480
abbrev tH:=28991141568
abbrev tI:=62159818809
abbrev tJ:=61083746360
abbrev tK:=22554083349
abbrev tL:=65431146300
abbrev tM:=44034333248
abbrev tN:=28998219483
abbrev tO:=41886314496
abbrev tP:=49073544000
abbrev tR:=9318435
abbrev tS:=262143
abbrev tT:=11714604
abbrev tU:=83886405
abbrev tV:=13312050
abbrev tW:=16786436
abbrev tX:=143395
abbrev tY:=29630496
abbrev tZ:=10791456
abbrev ta:=0x2cb0a10600e216312401f4515d775d
abbrev tb:=16788516
abbrev tc:=0x5234665e7e44d81cc00d1110d008f
abbrev td:=477102108
abbrev te:=688033833
abbrev tf:=687865897
abbrev tg:=369185235
abbrev th:=352321557
abbrev ti:=357827925
abbrev tj:=596520995
abbrev tk:=839585811
abbrev tm:=0x3fffffffffffff
abbrev tn:=494260253
abbrev tp:=570560715
abbrev tq:=151038496
abbrev ts:=392000983
abbrev tu:=22900899840
abbrev tv:=44023582720
abbrev tw:=20406153216
abbrev tx:=13962052416
abbrev ty:=13962104832
abbrev tz:=15267266560
abbrev u9:=30534533120
abbrev uB:=191406
abbrev uD:=2145
abbrev uE:=3993615
abbrev ua:=340787220
abbrev ub:=91542
abbrev uc:=318844928
abbrev ud:=822083633
abbrev ue:=620759360
abbrev uf:=852172850
abbrev ug:=374956054
abbrev uh:=834931825
abbrev ui:=721596459
abbrev uj:=486541149
abbrev uk:=620910949
abbrev ul:=0x820820820820820820820
abbrev uv:=5324820
abbrev uw:=183084
abbrev ux:=174762
abbrev uy:=178923
abbrev uz:=5059776
abbrev v0:=28353603200
abbrev v2:=63250108090
abbrev v3:=27917395610
abbrev v4:=27262977625
abbrev v5:=23622411648
abbrev v6:=46182349504
abbrev v7:=16506942
abbrev v8:=42540625920
abbrev v9:=31138633536
abbrev vA:=0x28c5981068a471e412
abbrev vB:=24702186944
abbrev vC:=16357848000
abbrev vD:=16110121920
abbrev vE:=0x7c28037818448c6885
abbrev vF:=35996182690
abbrev vG:=44034330624
abbrev vH:=0x4c858b5094875cc54a
abbrev vI:=0x54a58b4c85095cc487
abbrev vJ:=31146116928
abbrev vK:=64424759100
abbrev vL:=0x2151d42562d8297193
abbrev vM:=40359055360
abbrev vN:=41876093376
abbrev vO:=54761041971
abbrev vQ:=13581555
abbrev vR:=0x5536d93cd0c185f247
abbrev vS:=44711448576
abbrev vT:=42540628416
abbrev vU:=0x8c68037817c2885844
abbrev vV:=48330365760
abbrev vW:=26843649600
abbrev vX:=0x6957586546136d6717
abbrev vY:=0x4c85cc48758b54a509
abbrev vZ:=46892497600
abbrev va:=30064885760
abbrev vb:=60129771520
abbrev vc:=30064887552
abbrev vd:=0x1d42972d8193256215
abbrev ve:=21480079380
abbrev vf:=44711280640
abbrev vg:=13958644544
abbrev vh:=0x50948758b54a5cc4c8
abbrev vi:=0x71168f75264e6d060d
abbrev vj:=0x1d42152d8193297256
abbrev vk:=32715696000
abbrev vl:=31625172800
abbrev vm:=22554083328
abbrev vn:=30072111104
abbrev vo:=32715573150
abbrev vp:=0x20f18d2502912d21ce
abbrev vq:=27263078425
abbrev vr:=22554169365
abbrev vs:=23622411670
abbrev vt:=49392315264
abbrev vu:=55616471091
abbrev vv:=0x7a261c49600431018a
abbrev vw:=63250104378
abbrev vx:=23991509014
abbrev vy:=38177484800
abbrev vz:=0x2c61812442031c2285
abbrev wU:=0x6016401f1230e20a1
abbrev wV:=0x8682469e39251820c
abbrev yd:=0x47a261c31049618a
abbrev ye:=5370040320
abbrev yf:=0x531161d7a349718b
abbrev yg:=659659
abbrev AV:=[rR,lQ]
abbrev a1:=inpA 1416
abbrev a2:=inpA 2264
abbrev a3:=inpA 1238
abbrev a4:=inpA 1073
abbrev a5:=inpA 3121
abbrev a6:=inpA 3999
abbrev a7:=inpA 2392
abbrev a8:=inpA 2569
abbrev a9:=inpA 805
abbrev aA:=inpA 3067
abbrev aB:=inpA 4027
abbrev aC:=inpA 2039
abbrev aD:=inpA 4015
abbrev aE:=inpA 4029
abbrev aF:=inpA 3831
abbrev aG:=inpA 3567
abbrev aH:=inpA 2046
abbrev aI:=inpA 3070
abbrev aJ:=inpA 3069
abbrev aK:=inpA 3055
abbrev aL:=inpA 897
abbrev aM:=inpA 3551
abbrev aN:=inpA 3581
abbrev aO:=inpA 197
abbrev aP:=inpA 1825
abbrev aQ:=inpA 3959
abbrev aR:=inpA 3837
abbrev aS:=inpA 3823
abbrev aT:=inpA 3965
abbrev aU:=inpA 3807
abbrev aV:=inpA 3835
abbrev aW:=inpA 3935
abbrev aX:=inpA 3582
abbrev aY:=inpA 2015
abbrev aZ:=[(om,10)]
abbrev ac:=inpA 4091
abbrev ad:=inpA 4087
abbrev ae:=inpA 4079
abbrev af:=inpA 3071
abbrev ag:=inpA 4031
abbrev ah:=inpA 3583
abbrev ai:=inpA 2047
abbrev aj:=inpA 4093
abbrev ak:=inpA 4094
abbrev al:=inpA 3967
abbrev an:=inpA 2031
abbrev ao:=inpA 4063
abbrev ap:=inpA 3063
abbrev aq:=inpA 3839
abbrev ar:=inpA 3951
abbrev au:=inpA 3575
abbrev aw:=inpA 3039
abbrev ax:=inpA 4023
abbrev ay:=inpA 2045
abbrev az:=inpA 3579
abbrev b2:=inpA 2242
abbrev b3:=inpA 281
abbrev b4:=inpA 277
abbrev b5:=inpA 156
abbrev b6:=inpA 86
abbrev b7:=inpA 2708
abbrev b8:=inpA 916
abbrev b9:=inpA 2371
abbrev bA:=inpA 860
abbrev bB:=inpA 198
abbrev bC:=inpA 610
abbrev bD:=inpA 1702
abbrev bE:=inpA 2393
abbrev bF:=inpA 2200
abbrev bG:=inpA 1200
abbrev bH:=inpA 369
abbrev bI:=inpA 456
abbrev bJ:=inpA 204
abbrev bK:=inpA 1840
abbrev bL:=inpA 325
abbrev bM:=inpA 332
abbrev bN:=inpA 2117
abbrev bO:=inpA 1345
abbrev bP:=inpA 1043
abbrev bQ:=inpA 1957
abbrev bR:=inpA 2381
abbrev bS:=inpA 3267
abbrev bT:=inpA 477
abbrev bU:=inpA 2906
abbrev bV:=inpA 1635
abbrev bW:=inpA 2505
abbrev bX:=inpA 2519
abbrev bY:=inpA 1461
abbrev bZ:=inpA 452
abbrev bd:=inpA 1329
abbrev bf:=inpA 756
abbrev bg:=inpA 3966
abbrev bh:=inpA 928
abbrev bi:=inpA 3395
abbrev bj:=inpA 2503
abbrev bk:=inpA 2437
abbrev bl:=inpA 1717
abbrev bn:=inpA 2891
abbrev bo:=inpA 3963
abbrev bp:=inpA 1346
abbrev bq:=inpA 2069
abbrev br:=inpA 1328
abbrev bs:=inpA 1240
abbrev bt:=inpA 842
abbrev bu:=inpA 3105
abbrev bv:=inpA 3075
abbrev bw:=inpA 323
abbrev bx:=inpA 1176
abbrev bz:=inpA 612
abbrev c0:=inpA 3838
abbrev c1:=inpA 4030
abbrev c2:=inpA 3977
abbrev c3:=inpA 843
abbrev c4:=inpA 1849
abbrev c5:=[(pW,9)]
abbrev c6:=inpA 2397
abbrev c7:=inpA 2973
abbrev c8:=inpA 1006
abbrev c9:=[(oW,8)]
abbrev cA:=inpA 3465
abbrev cB:=inpA 1157
abbrev cC:=inpA 1268
abbrev cD:=inpA 2262
abbrev cE:=[(lI,10)]
abbrev cF:=inpA 1293
abbrev cG:=inpA 3271
abbrev cH:=inpA 605
abbrev cI:=inpA 3129
abbrev cJ:=inpA 3385
abbrev cK:=inpA 141
abbrev cL:=[(lP,10)]
abbrev cM:=inpA 3275
abbrev cN:=inpA 2909
abbrev cO:=inpA 626
abbrev cP:=[(pt,9)]
abbrev cQ:=inpA 2662
abbrev cR:=inpA 1351
abbrev cS:=inpA 1429
abbrev cT:=inpA 2043
abbrev cU:=inpA 980
abbrev cV:=inpA 1701
abbrev cW:=inpA 3189
abbrev cX:=[(rC,9)]
abbrev cY:=inpA 1360
abbrev cZ:=inpA 2765
abbrev ca:=inpA 1223
abbrev cb:=inpA 2440
abbrev cc:=inpA 1336
abbrev cd:=inpA 1324
abbrev ce:=inpA 678
abbrev cf:=inpA 2822
abbrev cg:=inpA 1313
abbrev ch:=inpA 228
abbrev ci:=inpA 579
abbrev cj:=inpA 2697
abbrev ck:=inpA 2755
abbrev cl:=inpA 1172
abbrev cm:=inpA 2972
abbrev cn:=inpA 1444
abbrev co:=inpA 932
abbrev cp:=[(nG,9)]
abbrev cq:=inpA 950
abbrev cr:=inpA 1421
abbrev cs:=inpA 1330
abbrev ct:=inpA 692
abbrev cu:=inpA 725
abbrev cv:=inpA 1496
abbrev cw:=inpA 1320
abbrev cx:=inpA 1367
abbrev cy:=inpA 2839
abbrev cz:=inpA 1379
abbrev d0:=inpA 1319
abbrev d1:=[(ps,8)]
abbrev d2:=[(oK,9)]
abbrev d3:=inpA 886
abbrev d4:=inpA 1159
abbrev d5:=inpA 1242
abbrev d6:=inpA 1370
abbrev d7:=inpA 2418
abbrev d8:=inpA 1393
abbrev d9:=inpA 1933
abbrev dA:=inpA 874
abbrev dB:=inpA 851
abbrev dC:=inpA 903
abbrev dD:=inpA 2253
abbrev dE:=inpA 404
abbrev dF:=inpA 1842
abbrev dG:=inpA 1827
abbrev dH:=inpA 1869
abbrev dI:=inpA 596
abbrev dJ:=inpA 1061
abbrev dK:=[(qM,7)]
abbrev dL:=inpA 1498
abbrev dM:=inpA 594
abbrev dN:=inpA 946
abbrev dO:=inpA 1094
abbrev dP:=[(ub,8)]
abbrev dQ:=inpA 1285
abbrev dR:=inpA 3077
abbrev dS:=inpA 2196
abbrev dT:=inpA 1541
abbrev dU:=[(pZ,8)]
abbrev dV:=inpA 629
abbrev dW:=inpA 2951
abbrev dX:=inpA 2930
abbrev dY:=inpA 1897
abbrev dZ:=inpA 1331
abbrev da:=inpA 3301
abbrev db:=[(ui,9)]
abbrev dc:=inpA 3543
abbrev dd:=[(pY,9)]
abbrev de:=inpA 2525
abbrev df:=inpA 269
abbrev dg:=inpA 1316
abbrev dh:=inpA 1816
abbrev di:=inpA 2307
abbrev dj:=inpA 1318
abbrev dk:=inpA 684
abbrev dl:=inpA 216
abbrev dm:=inpA 2580
abbrev dn:=inpA 624
abbrev dp:=inpA 354
abbrev dq:=inpA 356
abbrev dr:=inpA 3241
abbrev ds:=inpA 2563
abbrev dt:=[(on,8)]
abbrev du:=inpA 653
abbrev dv:=inpA 2840
abbrev dw:=inpA 2627
abbrev dx:=inpA 2701
abbrev dy:=inpA 2476
abbrev dz:=inpA 1260
abbrev e0:=inpA 894
abbrev e1:=inpA 606
abbrev e2:=inpA 3337
abbrev e3:=inpA 2377
abbrev e4:=inpA 1574
abbrev e5:=inpA 2703
abbrev e6:=[(mu,10)]
abbrev e7:=inpA 2903
abbrev e8:=inpA 3411
abbrev e9:=inpA 2269
abbrev eA:=inpA 967
abbrev eB:=inpA 2684
abbrev eC:=inpA 3635
abbrev eD:=inpA 2364
abbrev eE:=inpA 3373
abbrev eF:=inpA 2499
abbrev eG:=inpA 1867
abbrev eH:=inpA 1807
abbrev eI:=inpA 1973
abbrev eJ:=inpA 3641
abbrev eK:=inpA 867
abbrev eL:=inpA 2389
abbrev eM:=inpA 500
abbrev eN:=inpA 2323
abbrev eO:=inpA 2360
abbrev eP:=inpA 3939
abbrev eQ:=[(mr,10)]
abbrev eR:=inpA 1363
abbrev eS:=inpA 3897
abbrev eT:=[(tE,10)]
abbrev eU:=[(ti,9)]
abbrev eV:=inpA 3751
abbrev eW:=inpA 2759
abbrev eX:=inpA 2887
abbrev eY:=inpA 331
abbrev eZ:=inpA 2918
abbrev ea:=inpA 1447
abbrev eb:=[(AR,9)]
abbrev ec:=inpA 1500
abbrev ed:=inpA 1486
abbrev ee:=inpA 3283
abbrev ef:=inpA 3229
abbrev eg:=inpA 2292
abbrev eh:=inpA 1076
abbrev ei:=inpA 3600
abbrev ej:=inpA 1716
abbrev ek:=inpA 941
abbrev el:=inpA 935
abbrev em:=inpA 1485
abbrev en:=inpA 2329
abbrev eo:=inpA 3753
abbrev ep:=[(ny,8)]
abbrev er:=inpA 1221
abbrev es:=inpA 1752
abbrev et:=inpA 636
abbrev eu:=inpA 3123
abbrev ev:=[(rD,8)]
abbrev ew:=inpA 3139
abbrev ex:=inpA 1742
abbrev ey:=inpA 2969
abbrev ez:=inpA 1002
abbrev f0:=inpA 1230
abbrev f1:=inpA 1244
abbrev f2:=inpA 3207
abbrev f3:=inpA 3213
abbrev f4:=[(tT,6),(rx,6),(3727374,6),(10117158,6)]
abbrev f5:=[(tT,7),(qi,7),(rt,7),(sE,8),(qT,8),(pP,5),(rs,5)]
abbrev f6:=[(on,7),(15036055552,5),(pR,6)]
abbrev f7:=inpA 2829
abbrev f8:=inpA 1836
abbrev f9:=[(ty,7),(on,7),(ps,6)]
abbrev fA:=inpA 1884
abbrev fB:=inpA 2966
abbrev fC:=inpA 1482
abbrev fD:=inpA 4035
abbrev fE:=[(AW,8)]
abbrev fF:=inpA 3523
abbrev fG:=[(lU,10)]
abbrev fH:=inpA 2550
abbrev fI:=[(py,10),(lI,10)]
abbrev fJ:=inpA 1830
abbrev fK:=inpA 2831
abbrev fL:=inpA 1838
abbrev fM:=[(587202595,5)]
abbrev fN:=[(pP,5),(805309488,4)]
abbrev fO:=[(ny,8),(pP,5),(553783329,5),(553650273,5),(pE,8),(D9,8),(t9,5),(oV,7),(587202595,5),(sy,5)]
abbrev fP:=[(vb,5),(229432,5)]
abbrev fQ:=[(tu,5)]
abbrev fR:=[(te,8),(qj,7),(qk,7),(tT,7),(553783329,5),(qN,5),(tf,5),(167977,5)]
abbrev fS:=[(43620764160,5),(vf,5),(Ec,5)]
abbrev fT:=[(pP,5),(qN,5),(qh,5),(qi,7)]
abbrev fU:=[(rW,9)]
abbrev fV:=[(ux,7),(145600,5)]
abbrev fW:=inpA 1708
abbrev fX:=inpA 2643
abbrev fY:=inpA 2835
abbrev fZ:=inpA 2841
abbrev fa:=inpA 2773
abbrev fb:=inpA 1382
abbrev fc:=inpA 1228
abbrev fd:=inpA 1384
abbrev fe:=inpA 1385
abbrev ff:=inpA 3108
abbrev fg:=inpA 2261
abbrev fh:=inpA 1894
abbrev fj:=inpA 2141
abbrev fk:=[(ss,9)]
abbrev fl:=inpA 1653
abbrev fm:=[(m4,10)]
abbrev fn:=inpA 501
abbrev fo:=inpA 850
abbrev fp:=inpA 1442
abbrev fq:=inpA 373
abbrev fr:=inpA 2675
abbrev fs:=inpA 891
abbrev ft:=inpA 461
abbrev fu:=inpA 3031
abbrev fv:=inpA 2893
abbrev fw:=inpA 2796
abbrev fx:=inpA 3363
abbrev fy:=inpA 2396
abbrev fz:=inpA 1235
abbrev g0:=[(tV,6),(ny,6),(qM,6),(uf,7),(323825683,7)]
abbrev g1:=inpA 3293
abbrev g2:=inpA 2511
abbrev g3:=inpA 1518
abbrev g4:=inpA 1014
abbrev g5:=inpA 975
abbrev g6:=inpA 983
abbrev g7:=inpA 1943
abbrev g8:=[(nZ,7),(32715571230,8),(re,9),(511303710,9),(tz,5),(qu,5),(469762076,5),(vx,7)]
abbrev g9:=inpA 917
abbrev gA:=[(nZ,7),(rt,7),(sd,8)]
abbrev gB:=[(qu,5),(nZ,7),(pu,5),(tz,5),(va,5),(pZ,7)]
abbrev gC:=[(mH,10),(AR,9)]
abbrev gD:=[(tA,8)]
abbrev gE:=inpA 1394
abbrev gF:=[(on,7),(pZ,6),(ra,5),(tA,7),(pW,8)]
abbrev gG:=[(mH,10),(lI,10)]
abbrev gH:=[(oV,7),(t9,5)]
abbrev gI:=inpA 2709
abbrev gJ:=[(qj,6)]
abbrev gK:=inpA 2521
abbrev gL:=[(td,6),(Eg,5)]
abbrev gM:=inpA 1945
abbrev gN:=inpA 2515
abbrev gO:=inpA 3313
abbrev gP:=inpA 3761
abbrev gQ:=inpA 779
abbrev gR:=inpA 2641
abbrev gS:=inpA 921
abbrev gT:=inpA 476
abbrev gU:=[(738197548,4),(637689894,5)]
abbrev gV:=[(qT,8),(qk,6),(rt,6),(qi,6),(sE,7),(Ei,7),(Ek,7)]
abbrev gW:=[(4792338,5),(ru,5),(tj,8)]
abbrev gX:=[(ol,6),(uc,5),(ud,5),(587202595,5),(uf,7)]
abbrev gY:=[(tV,6),(tR,6),(ud,5),(323825683,7)]
abbrev gZ:=[(tR,7),(tV,7)]
abbrev ga:=[(q4,8),(pF,8),(oJ,8),(vl,10)]
abbrev gb:=[(798912,5),(ru,5),(qM,6)]
abbrev gc:=[(qv,8),(pV,9),(q9,9),(q5,7),(oL,8),(rX,5)]
abbrev ge:=[(31625172829,12)]
abbrev gf:=[(qv,7),(pX,7),(rX,5),(rY,5),(20401172480,5),(20719861760,5),(19629416448,5)]
abbrev gg:=[(qn,9),(sZ,8),(qP,8),(91520,5),(sx,5),(s3,5),(sU,5)]
abbrev gh:=[(r3,7),(419432000,5),(pv,7)]
abbrev gi:=[(pV,9)]
abbrev gj:=[(ub,8),(29444124699,10),(vo,10),(31138633565,10)]
abbrev gk:=[(rz,8)]
abbrev gl:=[(rs,5),(uc,5),(50344128,5),(sG,5),(90134,5)]
abbrev gm:=[(qy,9),(q9,9),(pV,9),(vl,10),(lU,10),(oJ,7),(qz,7),(74898,5),(rA,5)]
abbrev gn:=[(rY,5),(AQ,7),(ty,7),(31138631709,8),(vr,7)]
abbrev gp:=inpA 2957
abbrev gq:=inpA 2899
abbrev gr:=[(nG,8),(31138631709,8),(114716,5),(rY,5)]
abbrev gt:=[(oV,7),(th,5),(ud,5),(tU,5),(ue,5),(qg,5),(pQ,7)]
abbrev gu:=[(re,10),(lI,10)]
abbrev gv:=inpA 2982
abbrev gw:=inpA 1958
abbrev gx:=[(oK,8),(q0,5),(5767190,5),(ps,7),(on,6)]
abbrev gy:=[(lI,10),(re,10)]
abbrev gz:=[(nZ,8)]
abbrev h5:=[(qt,7),(pR,7),(rx,7),(tV,7)]
abbrev h6:=[(318846163,9)]
abbrev h7:=[(pE,8)]
abbrev h8:=[(oV,8)]
abbrev h9:=[(oV,7),(t9,5),(ud,5),(318768320,5)]
abbrev hB:=[(pZ,6),(15267323904,6),(23622410262,6),(rt,6),(sd,7),(vx,7)]
abbrev hC:=inpA 2668
abbrev hE:=[(mH,9),(511303710,9),(oK,8),(nG,8),(r7,8),(3727374,6),(pX,6),(23622410262,6),(15267323904,6),(Ep,5)]
abbrev hG:=inpA 1981
abbrev hH:=[(pF,8),(q4,8),(qz,8),(32715696030,11)]
abbrev hI:=inpA 1837
abbrev hJ:=[(th,5),(117440519,5),(uc,5),(sx,5)]
abbrev hO:=[(vk,10),(py,10),(vl,10),(tE,10),(29444124699,10),(lU,10),(oJ,7),(qz,7),(pV,8),(q9,8),(q1,9),(pu,5),(20719861760,5),(20401172480,5),(q5,6)]
abbrev hQ:=[(rf,8),(pv,8),(pQ,8)]
abbrev hU:=[(rs,5)]
abbrev hV:=[(rz,8),(pF,8),(uc,5),(50344128,5),(318768320,5),(117440519,5),(369190294,8),(385877463,8),(rs,5),(sG,5)]
abbrev hW:=[(ue,5),(qk,6),(qO,7)]
abbrev hX:=[(qO,6),(oW,7),(qk,7),(sF,7)]
abbrev hY:=[(pQ,8)]
abbrev hZ:=[(oW,7),(Eb,5),(qN,5),(562298913,5),(tU,5),(ue,5),(pQ,7)]
abbrev hk:=inpA 1829
abbrev i0:=[(pS,8),(956305017,9),(rf,7),(pw,7),(tf,5),(43620764160,5)]
abbrev i1:=[(ps,7),(tK,7),(5506389,6),(vJ,7)]
abbrev i2:=[(24702185472,8),(tD,8),(ru,5),(q2,6),(tw,6)]
abbrev i3:=[(AU,8)]
abbrev i4:=[(qj,7),(798723,5),(10385895,9),(798912,5),(AT,5),(El,8),(tj,8)]
abbrev i5:=[(tj,9)]
abbrev i6:=[(oX,10)]
abbrev i7:=[(tj,8),(El,8),(10385895,9),(AT,5),(s3,5),(tR,6),(10117158,6),(Ef,7)]
abbrev i8:=[(tL,10),(pB,10)]
abbrev i9:=[(ti,8),(qj,6),(uh,7),(13897077,7)]
abbrev iA:=inpA 2653
abbrev iB:=[(pH,8)]
abbrev iC:=inpA 2965
abbrev iD:=[(tT,6),(AQ,6),(755159085,7),(rD,7),(pH,7)]
abbrev iE:=[(qk,7)]
abbrev iF:=[(qk,6),(tT,6),(218157069,6),(qj,6),(755159085,7),(rD,7)]
abbrev iG:=[(ri,8),(pB,9),(rh,9),(57811619893,10),(tI,10),(tJ,7),(mu,9)]
abbrev iH:=inpA 3027
abbrev iI:=inpA 2534
abbrev iJ:=[(sh,10),(vM,8),(53435633713,8),(pH,8),(si,9),(AT,5),(61203517497,7)]
abbrev iK:=[(rj,10),(lP,10)]
abbrev iL:=[(AQ,7)]
abbrev iM:=[(114716,5),(5592405,7)]
abbrev iN:=[(pt,8),(r7,8),(nG,8),(pu,5),(se,8),(vq,8),(tn,9)]
abbrev iO:=[(rk,11)]
abbrev iP:=[(tR,7),(tV,7),(9320640,7),(uz,7),(212211,8)]
abbrev iQ:=[(tn,10)]
abbrev iR:=[(pt,8),(mu,9),(oO,9),(rf,7),(pw,7)]
abbrev iS:=inpA 1909
abbrev iT:=[(tI,9),(ri,7),(tJ,7),(60144451640,7),(se,7),(rg,7),(rD,7)]
abbrev iU:=inpA 2940
abbrev iV:=inpA 1652
abbrev iW:=inpA 2676
abbrev iX:=inpA 1833
abbrev iY:=[(62174761017,10),(31632773120,9),(tI,9),(mu,9),(oO,9),(r7,8),(pt,8),(nG,8),(te,6),(nZ,6),(tK,6),(tC,6)]
abbrev iZ:=[(oL,9),(p5,10),(m4,10),(pA,10),(mr,10),(32715696030,11),(lK,12)]
abbrev ia:=[(qO,7),(qj,7),(qk,7),(sf,8),(rC,8),(qN,5)]
abbrev ib:=[(rh,10),(pB,10)]
abbrev ic:=[(oO,11)]
abbrev ie:=[(ri,8),(971477049,9),(vf,5),(rf,7),(pw,7)]
abbrev ig:=[(rC,8),(qk,7)]
abbrev ii:=inpA 1692
abbrev ij:=[(2929344,5),(6657600,4),(uz,6)]
abbrev ik:=inpA 1898
abbrev il:=[(rC,8),(qk,6),(qj,6),(qr,6),(sf,7)]
abbrev im:=inpA 2907
abbrev io:=inpA 2938
abbrev ip:=inpA 1914
abbrev iq:=inpA 3879
abbrev ir:=inpA 3885
abbrev it:=inpA 971
abbrev iu:=[(187245,7),(62415,7),(162279,7),(uy,7)]
abbrev iv:=[(uB,8)]
abbrev iw:=inpA 3015
abbrev ix:=[(Es,9),(mr,9),(721423083,7),(sE,7),(3933135,7),(Ef,7)]
abbrev iy:=inpA 3035
abbrev iz:=inpA 2780
abbrev j0:=[(lI,10),(pD,11),(m7,11),(lK,12),(lD,12),(m6,12),(tK,7),(ti,8),(qn,8),(oX,9),(511303710,9),(3994575,9),(nF,9),(oc,9),(p6,9),(mh,11),(vT,11),(tJ,7),(rg,7),(20406153235,7)]
abbrev j1:=[(qA,9),(pE,8),(AT,5),(798912,5),(ny,8)]
abbrev j2:=[(te,6),(721423083,7),(uy,7),(sy,5)]
abbrev j3:=[(uy,8)]
abbrev j4:=[(pF,6)]
abbrev j5:=inpA 1750
abbrev j6:=[(oW,7),(721599168,7)]
abbrev j7:=[(oW,6),(ux,6),(ny,6),(pE,6),(721423083,7),(721599168,7)]
abbrev j8:=inpA 2775
abbrev j9:=inpA 2806
abbrev jA:=[(tn,9)]
abbrev jB:=[(mu,9)]
abbrev jC:=inpA 3933
abbrev jD:=[(29451202560,9),(sK,9),(63366475835,10),(ri,7),(rD,7),(rg,8)]
abbrev jE:=[(nF,9),(nK,9),(tJ,7),(60144451640,7),(se,8)]
abbrev jF:=[(nF,10)]
abbrev jG:=[(54774411315,10)]
abbrev jH:=[(62174761017,10),(nF,9),(29451202560,9),(sK,9),(tj,8),(ri,7),(tJ,7),(rg,7),(rD,7)]
abbrev jI:=[(pB,10),(lI,10),(mu,10),(pD,11),(m6,12)]
abbrev jJ:=[(on,7),(tx,6),(6657600,4),(26850203200,7)]
abbrev jK:=[(p6,10)]
abbrev jL:=[(ti,8),(qn,8),(5767190,5),(uv,5),(4792338,5),(ru,5),(sZ,7),(uh,7),(qR,9)]
abbrev jM:=[(mE,11)]
abbrev jN:=[(qz,7),(uh,7)]
abbrev jO:=[(so,10)]
abbrev jP:=[(pt,9),(ov,10),(lI,10),(pD,11),(tN,11),(qq,12),(64356093691,11),(qn,8),(511303710,9)]
abbrev jQ:=[(on,7),(rY,5),(13958696960,5)]
abbrev jR:=[(sh,10),(pD,11),(mh,11),(m6,12),(rg,8),(698616425,7),(22554084693,9)]
abbrev jS:=[(tO,9),(pW,9),(qA,9),(s6,9),(54774411315,10),(pU,7),(53687296050,7),(24702091287,7),(53687296000,5),(tX,5),(sW,5)]
abbrev jT:=[(22554084693,9)]
abbrev jU:=[(ow,10)]
abbrev jV:=[(ps,7),(tK,7),(uv,5),(ow,9)]
abbrev jW:=[(Ef,7),(Ei,7),(AT,5),(tj,8)]
abbrev jX:=[(tR,6),(rz,6),(qj,7)]
abbrev jY:=inpA 469
abbrev jZ:=[(ny,6),(tR,6),(rz,6),(AU,6),(Ef,7),(pH,7),(Ei,7),(664694784,7)]
abbrev ja:=[(ps,7),(tK,7),(48330181440,7),(sf,7)]
abbrev jb:=[(p5,9),(pB,9),(Ev,9),(sn,10),(so,10),(qj,6)]
abbrev jc:=[(rc,9)]
abbrev jd:=[(p5,10)]
abbrev je:=[(pS,7),(oW,7),(qQ,8),(tL,9),(sh,9),(qk,6)]
abbrev jf:=[(oL,9),(sh,10)]
abbrev jg:=[(qE,11)]
abbrev jh:=[(sg,10)]
abbrev ji:=[(mr,9),(ps,7),(sg,9),(tK,7),(ti,8)]
abbrev jj:=inpA 3699
abbrev jk:=inpA 2387
abbrev jl:=[(m4,9),(ov,9),(pV,8),(r7,8),(pt,8),(rc,8),(qw,8),(rC,8),(5506389,6),(oV,6),(qz,6),(oo,6),(qk,6)]
abbrev jm:=[(vG,5)]
abbrev jn:=[(rx,6),(tR,6),(10918505,7),(798912,5),(11451072,7)]
abbrev jo:=[(nF,10),(oX,10),(vT,11),(lD,12),(rh,9),(qc,9),(vV,9),(so,10),(tJ,7),(oW,7)]
abbrev jp:=[(562298913,5),(pQ,7)]
abbrev jq:=[(11980845,9)]
abbrev jr:=[(qc,10)]
abbrev js:=[(qz,7),(se,8),(sg,9),(q2,6),(on,6),(Ex,7),(ow,9)]
abbrev jt:=[(vl,10)]
abbrev ju:=[(oW,6)]
abbrev jv:=[(uy,7),(798912,5),(170601,5),(tR,6)]
abbrev jw:=[(AT,5),(rD,7),(qj,7),(698616425,7),(698784320,7),(qc,9),(sH,10)]
abbrev jx:=inpA 1614
abbrev jy:=inpA 1628
abbrev jz:=[(mr,9),(qc,9),(mu,9),(AT,5),(tT,6),(AQ,6),(qj,6),(10918505,7),(rD,7),(698781696,4)]
abbrev k0:=inpA 1503
abbrev k3:=inpA 2556
abbrev k4:=inpA 1532
abbrev k5:=[(ts,10),(25082033623,10),(rl,9),(24702185495,9),(si,9),(pt,8),(uz,6),(rz,6),(23622410262,6)]
abbrev k6:=[(ss,9),(tP,10),(q6,10),(lP,10),(sg,10),(lI,10),(32715696030,11),(lS,12),(sl,7),(30541873152,7),(rU,7)]
abbrev k7:=[(16110120960,9),(uj,9),(pY,9),(22906406229,10),(pB,10),(lP,10),(qr,7),(rc,8)]
abbrev k8:=[(qy,9)]
abbrev k9:=[(on,7),(oJ,7),(24702185472,8)]
abbrev kA:=[(oW,7),(EC,9),(721599168,7),(pY,8)]
abbrev kB:=[(ux,7),(sH,9),(721599168,7),(pY,8)]
abbrev kC:=[(uB,8),(nM,9),(rC,8),(pY,8)]
abbrev kD:=[(721599168,7),(uB,8),(nM,9),(En,9),(rC,8),(pE,6),(rz,6),(pQ,6),(EC,9),(sH,9)]
abbrev kE:=[(lU,10),(tE,10),(66572251070,11),(ly,11),(33806219200,11),(49085340480,11),(lM,12),(oo,7),(vt,8),(Eo,9),(m4,9),(pC,9),(qc,9),(vB,9),(ow,9),(p6,9),(v6,9),(mh,11),(v2,8),(187245,7),(721423083,7),(v4,7),(570566784,5),(74898,5),(1365,5),(1430,5),(q5,6),(sF,6),(ux,6)]
abbrev kF:=[(ui,9),(uj,9),(uE,9),(AR,9),(ti,9),(mr,10),(qs,10),(tn,10),(qk,7),(td,7),(Em,5)]
abbrev kG:=[(s6,9),(rx,7),(229432,5),(114716,5),(3727374,6)]
abbrev kH:=[(224694,9),(162279,8),(212211,8),(tX,5),(28679,5),(145600,5),(79040,5)]
abbrev kI:=[(257982,10),(228855,10)]
abbrev kJ:=[(22906492245,11)]
abbrev kK:=[(q4,8)]
abbrev kL:=[(pt,8),(q1,9),(24702185472,8),(qR,9)]
abbrev kM:=[(lU,10),(mQ,11)]
abbrev kN:=[(22906406229,10),(357913941,10)]
abbrev kO:=[(pW,9),(lU,10)]
abbrev kP:=[(24702186967,11)]
abbrev kQ:=[(ts,11)]
abbrev kR:=[(oL,9)]
abbrev kS:=[(25088062912,11)]
abbrev kT:=[(pQ,7)]
abbrev kU:=[(uk,8),(qo,8)]
abbrev kV:=[(mD,9)]
abbrev kW:=[(228855,10)]
abbrev kX:=[(224694,8)]
abbrev kY:=inpA 2461
abbrev kZ:=[(rz,6),(pF,6),(oV,6),(208050,6),(ub,6),(uk,7),(sI,7),(162279,7)]
abbrev ka:=inpA 1718
abbrev kb:=inpA 3719
abbrev kc:=[(qB,8),(60129775160,8),(nM,9),(29444126400,9),(oW,6),(ux,6),(ou,10),(44711451200,7),(45097331328,6)]
abbrev kd:=[(ss,9),(ui,9)]
abbrev ke:=[(pA,10),(vZ,9),(29444126400,9),(tH,7),(uy,7),(vO,7),(oV,7),(sy,5)]
abbrev kf:=[(qo,7),(uh,7)]
abbrev kg:=inpA 3291
abbrev kh:=inpA 3763
abbrev kk:=[(29444124699,10),(qz,7),(oJ,7),(mD,9),(61203521145,8),(v2,8)]
abbrev kl:=[(pA,10),(mD,10)]
abbrev km:=[(ou,10)]
abbrev kn:=inpA 1703
abbrev ko:=[(m4,9),(ou,9),(tI,9),(pC,9),(nM,9),(vZ,9),(29444126400,9),(44711451200,7),(v3,7),(v4,7),(oV,6),(oJ,6),(q3,6),(q4,6),(pF,6),(208050,6)]
abbrev kp:=[(tO,9),(224694,9),(nF,10),(lP,10),(lM,12),(pU,7),(sU,5)]
abbrev kq:=inpA 1651
abbrev kr:=[(sR,10),(m4,10),(q6,10),(pC,10),(sn,10),(qq,12),(qQ,8),(224694,8),(tL,9),(om,9),(50163878784,7),(771754926,7)]
abbrev ks:=[(145600,5)]
abbrev kt:=[(ux,7)]
abbrev ku:=[(145600,5),(ux,6),(2929344,5),(11451072,7)]
abbrev kv:=[(sH,9),(qc,9),(mr,9),(ue,5),(845,5),(sF,6),(oW,6)]
abbrev kw:=[(tE,10),(49085340480,11),(lM,12),(qy,9),(mh,11),(uB,9)]
abbrev kx:=[(ui,9),(pY,9)]
abbrev ky:=[(sR,10)]
abbrev kz:=[(rC,8),(sR,9),(nM,9),(EC,9),(En,9),(om,9),(845,5),(ue,5)]
abbrev l7:=[63,rR,mR,mi,mq,lF,mt,l5,lV]
abbrev l8:=[63,mi,mq,lF,mt,lQ,lV,lG]
abbrev l9:=[lF,lV]
abbrev lC:=[mt,l5,lQ,lV]
abbrev lE:=[lF,lQ,lG]
abbrev lH:=[mt,l5,lV]
abbrev lL:=[lF,lQ,lV,lG]
abbrev lN:=[lF,l5,lQ,lV]
abbrev lO:=[lQ,lG]
abbrev lY:=[63,rR,nr,mR,mq,lF,mt,l5,lQ,lV]
abbrev la:=[(oJ,8)]
abbrev lc:=inpA 718
abbrev ld:=[(pR,7),(qy,8),(24702185472,8),(rY,5),(20401172480,5),(uz,6),(22554084672,5)]
abbrev le:=[(lD,12),(937390135,11),(12516335,11),(ou,10),(pB,9),(rh,9),(vK,9),(ss,9),(ui,9),(qQ,8),(224694,8),(48330181440,7),(187245,7),(vN,7),(vu,7),(pS,7),(ux,7),(45108338688,7),(47982840576,6),(qk,6),(tT,6),(tB,6),(tv,5),(704643114,5),(167977,5)]
abbrev lf:=[(qk,7),(pY,8),(qT,8),(mu,9),(qi,6),(Eu,7),(sK,9)]
abbrev lg:=[(tL,10),(py,10),(lI,10),(51266908160,11),(ly,11),(lM,12),(sl,7),(vc,7),(uw,7),(qk,7),(rc,8)]
abbrev lh:=inpA 2967
abbrev li:=[(tH,7),(p6,9),(798723,5)]
abbrev lj:=[(31138514781,7),(v9,7),(ov,9),(lP,9),(ow,9),(vD,9),(vB,9),(qs,9),(6125015,9),(tN,10),(798723,5),(3933135,7),(62415,7),(3994575,9)]
abbrev lk:=[(vs,9),(pW,9)]
abbrev ll:=[(py,10)]
abbrev lm:=[(16110120960,9)]
abbrev ln:=[(qy,8),(nG,8),(ov,9),(24702185495,9),(uz,6),(ub,6),(5506389,6),(AU,6),(58254,6),(vD,9),(3994575,9),(vB,9)]
abbrev lp:=[(lT,12),(tP,10),(sh,10),(pA,10),(su,10),(sH,10),(om,10),(24702185495,9),(oL,9),(721423083,7),(13897077,7),(162279,7),(v4,7),(rf,7)]
abbrev lq:=[(lT,12),(lM,12),(lK,12),(lD,12),(lS,12),(33806219200,11),(lZ,11),(ly,11),(32715696030,11),(51254590400,11),(qX,10),(25082033623,10),(Et,10),(29444126400,9),(24702185495,9),(nK,9),(511303710,9),(nF,9),(pC,9),(nM,9),(v8,9),(tI,9),(m4,9),(10385895,9),(ov,9),(3994575,9),(vK,9),(31632773120,9),(EB,8),(oK,8),(qT,8),(vt,8),(qw,8),(pt,8),(r7,8),(pV,8),(rC,8),(rc,8),(Eu,7)]
abbrev lz:=[lF,l5,lQ,lG]
abbrev m0:=[lF,lG]
abbrev m1:=[63,nr,lF,l5,lQ,lV,lG]
abbrev m2:=[lF,mt,l5,lV]
abbrev m3:=[lF,mt,lQ,lV]
abbrev m5:=[nr,lF,l5,lQ,lV,lG]
abbrev mA:=[63,nr,mi,mq,lF,l5,lQ,lV,lG]
abbrev mB:=[63,nr,mi,mq,lF,mt,lQ,lV,lG]
abbrev mC:=[63,rR,nr,mi,mt,l5,lG]
abbrev mF:=[63,mi,mt,l5,lQ,lV]
abbrev mG:=[63,nr,mR,mi,mq,mt,l5,lQ,lV]
abbrev mI:=[lF,l5,lQ,lV,lG]
abbrev mJ:=[lF,mt,lQ,lV,lG]
abbrev mK:=[63,rR,nr,mi,lF,mt,l5,lQ,lG]
abbrev mL:=[mt,lV]
abbrev mP:=[63,rR,mi,lF,mt,l5]
abbrev mS:=[63,rR,mR,mq,lF,lQ,lV,lG]
abbrev mV:=[63,rR,nr,mi,l5,lG]
abbrev mW:=[63,mq,lF,mt,lQ,lV,lG]
abbrev mX:=[63,lF,mt,l5,lG]
abbrev mY:=[mq,lF,mt,lQ,lV,lG]
abbrev ma:=[63,rR,nr,mR,mq,lF,mt,lQ,lV]
abbrev mb:=[63,mR,mi,mq,mt,l5,lQ,lV]
abbrev md:=[63,nr,mq,lF,l5,lQ,lV,lG]
abbrev me:=[lF,l5,lV]
abbrev mf:=[63,rR,mi,mq,lF,mt,l5,lV]
abbrev mg:=[63,rR,mR,mq,lF,mt,lQ,lV]
abbrev mj:=[lQ]
abbrev ml:=[lF]
abbrev mm:=[63,rR,nr,mi,lF,mt,l5,lG]
abbrev ms:=[63,mR,mi,mt,l5,lQ,lV]
abbrev mv:=[63,rR,mq,lF,lQ,lV,lG]
abbrev mw:=[63,rR,mq,lF,mt,l5,lV]
abbrev mx:=[63,rR,mq,lF,mt,lQ,lV]
abbrev my:=[63,rR,nr,mR,mi,mq,lF,mt,l5,lV]
abbrev mz:=[lF,mt,lV,lG]
abbrev n0:=[l5,lQ,lV]
abbrev n1:=[l5,lQ,lG]
abbrev n6:=[lF,lQ,lV]
abbrev n8:=[63,nr,mR,mi,mq,lF,mt,l5,lV,lG]
abbrev n9:=[63,nr,mR,mi,mq,lF,mt,l5,lQ,lV]
abbrev nA:=[mq,lF,mt,lQ,lV]
abbrev nB:=[63,rR,nr,mi,lG]
abbrev nC:=[rR,nr,mR,mi,mq,lF,mt,l5,lQ,lV,lG]
abbrev nD:=[l5,lG]
abbrev nE:=[63,nr,mR,mi,mq,lF,mt,l5,lQ,lV,lG]
abbrev nH:=[63,rR,mi]
abbrev nI:=[63,mt,l5,lG]
abbrev nJ:=[63,rR,mR,mi,mq,lF,mt,l5,lQ,lV,lG]
abbrev nL:=[63,rR,nr,mi,mq,lF,mt,l5,lQ,lV,lG]
abbrev nN:=[mR]
abbrev nO:=[63,rR,nr,mR,mq,lF,mt,l5,lQ,lV,lG]
abbrev nP:=[63,rR,nr,mR,mi,mq,lF,mt,lQ,lV,lG]
abbrev nQ:=[63,rR,nr,mR,mi,mq,lF,mt,l5,lV,lG]
abbrev nR:=[63,rR,nr,mR,mi,mq,mt,l5,lQ,lV,lG]
abbrev nS:=[nr,mi]
abbrev nT:=[lF,lV,lG]
abbrev nU:=[63,rR,lF,mt,l5,lQ]
abbrev nV:=[rR,nr,mi,lV]
abbrev nW:=[63,rR,nr,mR,mi,lF,mt,l5,lQ,lV,lG]
abbrev nX:=[63,rR,nr,mR,mi,mq,lF,mt,l5,lQ,lV]
abbrev nY:=[63,rR,mR,mi,mq,lQ]
abbrev nc:=[63,rR,mi,lF,mt,l5,lQ]
abbrev nd:=[lV]
abbrev nh:=[63,mq,lF,lQ,lV,lG]
abbrev ni:=[63,rR,lF,mt,l5]
abbrev nj:=[63,rR,mi,lF,mt]
abbrev nm:=[63,mq,lF,mt,l5,lV]
abbrev nn:=[63,mq,lF,mt,lQ,lV]
abbrev ns:=[63,lF,mt,l5,lQ,lG]
abbrev nt:=[63,rR,mR,mi,lQ]
abbrev nu:=[mq,lF,lQ,lV,lG]
abbrev nv:=[nr,mR,mi,mq]
abbrev nx:=[63,rR,nr,mR,mi,mq,lF,mt,l5,lQ,lV,lG]
abbrev nz:=[mq,lF,mt,l5,lV]
abbrev o0:=[63,rR,nr,mi]
abbrev o1:=[63,rR,nr,mi,mq]
abbrev oA:=[l5,lV]
abbrev oB:=[lQ,mt,l5,lV]
abbrev oC:=[lF,mt,l5,lG]
abbrev oD:=[63,rR,lF,mt]
abbrev oE:=[63,rR,mi,mt]
abbrev oG:=[lF,lQ]
abbrev oH:=[nr,mi,lF]
abbrev oP:=[rR,mi,lV]
abbrev oQ:=[nr,lF,lQ,lG]
abbrev oT:=[63,rR,nr,mq]
abbrev oU:=[nr,mR,mi]
abbrev oZ:=[63,l5,lG]
abbrev oa:=[lF,l5,lQ]
abbrev ob:=[lF,mt,l5]
abbrev od:=[63,mt,l5,lQ,lV]
abbrev oe:=[63,rR,nr,mi,mq,lF,mt,l5,lV,lG]
abbrev og:=[63,rR,nr,mi,mq,mt,l5,lQ,lV,lG]
abbrev oh:=[63,rR,nr,mi,mq,lF,mt,l5,lQ,lV]
abbrev oi:=[63,rR,nr,mi,mq,lF,mt,l5,lQ,lG]
abbrev oj:=[rR,nr,mi,lV,lG]
abbrev ot:=[rR,mi]
abbrev pI:=[lV,lG]
abbrev pJ:=[rR,nr,mq]
abbrev pK:=[mt,lV,lG]
abbrev pM:=[lG,lQ]
abbrev pN:=[lF,l5,lG]
abbrev pO:=[rR,nr,mR,mq]
abbrev qD:=[63,rR,mR,lQ]
abbrev qG:=[63,rR,lF]
abbrev qK:=[mt]
abbrev qL:=[mi]
abbrev qV:=[rR,mR,lQ]
abbrev qY:=[rR,mq]
abbrev qd:=[63,nr,mR,mi]
abbrev qe:=[nr,lF,lG]
abbrev qf:=[mR,mi]
abbrev qx:=[nr,mq]
abbrev rB:=[63,nr,mq]
abbrev rG:=[lF,l5]
abbrev rL:=[63,lG]
abbrev rO:=[63,nr,mR,mi,mq]
abbrev rS:=[mR,lQ]
abbrev rm:=[lV,lF,lQ,lG]
abbrev ro:=[63,mR,mi]
abbrev rp:=[mq,lQ]
abbrev rq:=[l5,lF,lQ,lG]
abbrev rr:=[lV,lF]
abbrev ry:=[nr]
abbrev s9:=[l5]
abbrev sM:=[nr,lF]
abbrev sN:=[l5,mt,lV]
abbrev sO:=[mi,mq,lQ]
abbrev sP:=[l5,lF,lV]
abbrev sT:=[63,nr,mi,lF]
abbrev t0:=[lV,mt]
abbrev t1:=[lG]
abbrev t4:=[lG,lF]
abbrev tr:=[63,rR]
abbrev uA:=[rR]
abbrev uC:=[63,nr,mi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3:((((((((((checkNodeS sU 1654784 4202496 255 0 0 4 [])&&(chkTr (unpackSw 0x35941a39b31d45e3dc4dd59951b49a5de55c1c72870411017df89f) sx sU ae a1))&&(a1.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x65d6dd75d38934b3c844a40c30708904c0cb14810a0071ca24c2cb4d75575d77e38638e3) qg sx ae bZ))&&((((bZ.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x6946166d37157576585185942021842412832c51c608610238e31040e44e8207a28a08e0) q0 qg ad bp))&&(bp.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5594da49c51e5db59d0c704800a08c14910b3cd39285f824) t9 q0 ae aL)))&&((((aL.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x1c21812c62852442037c27818c6885844803) 587202595 t9 ae b2))&&(b2.all (fun a=>ae.contains a)))&&(checkNodeS ny 570560515 16785440 tS 32 34 7 fM)))&&((((an.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x55750558b4d15dd4a324b2041d02dc1a20c504f15b0213d145a3206dd624863) uv q0 af aL))&&(chkTr (unpackSw 0x41d29d39b21b3dc25c31919945e2de35a1da) ua uv af df))&&(df.all (fun a=>af.contains a))))&&(((((((chkTr (unpackSw 0x58e71a4141028a028850f5d475a44e1428e02c84ce55048d) rs ua al b3)&&(b3.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x8669e20c51882439210671e28c5988a4412) pP rs al b4))&&(b4.all (fun a=>al.contains a)))&&((((chkTr (unpackSw tc) pP pP ai bq)&&(bq.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x59871e4061128a428c51469a38208e8202083c4301) qh ua ai b3))&&(chkTr (unpackSw p7) sy qh ai b5)))&&((((b5.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x2c68c61817812448441c27c2285885203803) 553783329 sy ai b6))&&(b6.all (fun a=>ai.contains a)))&&(checkNodeS u9 8925478912 21609054208 511 0 0 4 [])))&&((((chkTr (unpackSw rT) va u9 ah br)&&(br.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x85f5532473d96cd0c139b41d35a45e) tu va ag dg))&&(dg.all (fun a=>ah.contains a)))))&&(((((((chkTr (unpackSw 0x49d01a19b31c79e58510271a2834048864c21d53567d850338a80c5c415675c2ca4508d03e2) 553650273 tu ae br)&&(br.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x8910b14c0070ca048) pE ny an aO))&&(aO.all (fun a=>an.contains a)))&&((((checkNodeS 805309488 805306384 3104 511 0 0 3 [])&&(checkNodeS D9 839057554 11296 qS pp 2274 7 fN))&&(an.all (fun a=>ai.contains a)))&&(checkNodeS ol 571084800 25436160 rP 0 0 6 [])))&&((((chkTr (unpackSw 0x4513d13915d755751775d6dd69d2cb24b20b1450c50858e3863823) qM ol ac a2)&&(a2.all (fun a=>ac.contains a)))&&(chkTr (unpackSw oS) qi qM ak bs))&&(bs.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x14310300375b71b61b8e18a17a144f40f30f5d55954952c9289189) rt qi ak b7)&&(b7.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x450057e37a365d61d3954583573143d64134d34971cb18b) td rt ak b8))&&(b8.all (fun a=>ak.contains a)))))&&(((((((chkTr (unpackSw 0x4985d70061456ca64860c68974b70718b2cb3124517a48e3) qr td ak dh)&&(dh.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x5465015844c55c248324c20728c1cc0de09911c05d15a01b3dd39941a35e45c31b86481f8a47e4) pQ qr ae bt))&&(bt.all (fun a=>ak.contains a)))&&((((chkTr (unpackSw p8) oV pQ ae b9)&&(b9.all (fun a=>ae.contains a)))&&(checkNodeS mD sB sV n7 oY 0x9658e58a2965962 10 fO))&&(chkTr (unpackSw 0x39251869e1e02a322419f2e1262086) q1 mD aS ca)))&&((((ca.all (fun a=>an.contains a))&&(chkKill q1 10 14 aS))&&(chkKill mD 10 14 an))&&(chkTr (unpackSw 0x30a7a219649c61000440b29759d3567e21dc4d064a04438c82421851e6920863dc25c55c4582de) vb tu ah br)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uF:X sU ac 4:=O (G (G (G o3))) J (by decide +kernel)
lemma yh:X sx ae 4:=U _ (H (G (G o3))) (Z (F (G (G o3))) uF)
lemma wW:X qg ae 4:=U _ (I (G (G o3))) (Z (G (H (G o3))) yh)
lemma t5:X q0 ad 4:=U _ (H (H (G o3))) (Z (F (H (G o3))) wW)
lemma wc:X t9 ae 4:=U _ (I (H (G o3))) (Z (G (F (G o3))) t5)
lemma yi:X 587202595 ae 4:=U _ (H (F (G o3))) (Z (F (F (G o3))) wc)
lemma t6:X ny an 7:=O (I (F (G o3))) (E (Z (G (I (G o3))) yi) J) (by decide +kernel)
lemma EE:X uv af 4:=U _ (H (I (G o3))) (Z (G (F (G o3))) t5)
lemma AX:X ua af 4:=U _ (F (I (G o3))) (Z (I (I (G o3))) EE)
lemma wd:X rs al 4:=U _ (G (G (H o3))) (Z (H (G (H o3))) AX)
lemma yj:X pP al 4:=U _ (F (G (H o3))) (Z (I (G (H o3))) wd)
lemma yn:X pP ai 4:=U _ (G (H (H o3))) (Z (H (H (H o3))) yj)
lemma yk:X qh ai 4:=U _ (F (H (H o3))) (Z (H (G (H o3))) AX)
lemma yl:X sy ai 4:=U _ (I (H (H o3))) (Z (G (F (H o3))) yk)
lemma A0:X 553783329 ai 4:=U _ (H (F (H o3))) (Z (F (F (H o3))) yl)
lemma EF:X u9 ah 4:=O (I (F (H o3))) J (by decide +kernel)
lemma AY:X va ah 4:=U _ (G (I (H o3))) (Z (H (I (H o3))) EF)
lemma ym:X tu ag 4:=U _ (F (I (H o3))) (Z (I (I (H o3))) AY)
lemma EH:X 553650273 ae 4:=U _ (G (G (F o3))) (Z (H (G (F o3))) ym)
lemma wg:X pE an 7:=U _ (F (G (F o3))) (Z (I (G (F o3))) t6)
lemma EG:X 805309488 an 3:=O (G (H (F o3))) J (by decide +kernel)
lemma A3:X D9 an 7:=O (H (H (F o3))) (E (Z (F (H (F o3))) yn) (E EG J)) (by decide +kernel)
lemma we:X ol ac 6:=O (I (H (F o3))) J (by decide +kernel)
lemma wf:X qM ac 6:=U _ (G (F (F o3))) (Z (H (F (F o3))) we)
lemma yo:X qi ak 6:=U _ (F (F (F o3))) (Z (I (F (F o3))) wf)
lemma wX:X rt ak 6:=U _ (G (I (F o3))) (Z (H (I (F o3))) yo)
lemma AZ:X td ak 6:=U _ (F (I (F o3))) (Z (I (I (F o3))) wX)
lemma yp:X qr ak 6:=U _ (G (G (I o3))) (Z (H (G (I o3))) AZ)
lemma uT:X pQ ae 6:=U _ (F (G (I o3))) (Z (I (G (I o3))) yp)
lemma wh:X oV ae 6:=U _ (G (H (I o3))) (Z (H (H (I o3))) uT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yq:X mD an 10:=O (F (H (I o3))) (E t6 (E (Z (F (H (F o3))) yn) (E (Z (F (H (F o3))) A0) (E (Z (G (I (G o3))) EH) (E wg (E A3 (E (Z (G (I (G o3))) wc) (E (Z (G (I (G o3))) wh) (E (Z (G (I (G o3))) yi) (E (Z (F (H (F o3))) yl) J)))))))))) (by decide +kernel)
lemma EI:X q1 aS 10:=U _ (I (H (I o3))) (Z (G (F (I o3))) yq)
lemma Ro:T lw aS 14 [63,rR,nr,mR,mq,lF,mt,lQ,lV,lG]:=killP (H (F (I o3))) EI
lemma Rp:T lw an 14 lY:=killP (F (F (I o3))) yq
lemma A5:X vb ah 4:=U _ (I (F (I o3))) (Z (H (G (F o3))) ym)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:((((((((((chkTr (unpackSw 0x41231259849871e61e28c18c1060068a47a4) sW sU ac a1)&&(chkTr (unpackSw 0x3cf3913515c64815435054c45827466016c56826437042c61812422041c52838618237e3) 229432 sW ac cb))&&(cb.all (fun a=>ac.contains a)))&&(checkNodeS qt 8590131224 51539640352 rP pp 2210 7 fP))&&((((az.all (fun a=>ah.contains a))&&(az.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x35a7c831c61078a1a200449645e8cc39b80941d88b) oV qt aD bu))&&(bu.all (fun a=>az.contains a))))&&((((chkTr (unpackSw 0x40f59571b1c22832051812c62448a1) pQ oV aD bv)&&(bv.all (fun a=>aD.contains a)))&&(chkTr (unpackSw 0x6816066c370574464251349855820d19224f2912d01ce08600439231081f7a4864) te pQ aH di))&&(di.all (fun a=>aD.contains a))))&&((((checkNodeS q2 1410334720 21496070144 rP 32 33 6 fQ)&&(chkTr (unpackSw 0x201a23234a46211c43454c664321c39d51e3cb54c10628c41759871e8a4458) rU q2 ao cc))&&(cc.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x8c67818447c2803885) qj rU ak a7)))&&(((((((a7.all (fun a=>ao.contains a))&&(chkTr (unpackSw yd) qk qj ak a7))&&(a7.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x35a7a200418a31c49661041d45e39b) on q2 ah cc))&&((((chkTr (unpackSw 0x54a48750958b4c85cc) vc on ah cd)&&(cd.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x437cf1c936165b4d50c585124b3e36dd55778d8d2) oJ vc af dj))&&(dj.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw vd) pR oJ af ce)&&(ce.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x58b70c40910888a2875076983870948162135cc44c15a8dc2d94c83487c41c154a3ca25f307) oo pR aj dk))&&(dk.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x2041c22432c528618109004e0cf15111200d8107ce84f8d189278d5165d769c75d) uw oo ak aP)&&(aP.all (fun a=>aj.contains a)))&&(chkTr (unpackSw rV) tT uw ak cf))&&(cf.all (fun a=>ak.contains a)))))&&(((((((checkNodeS ve 1048592 21479030788 255 0 0 4 [])&&(chkTr (unpackSw 0x55b51e59c4dd5da49924920c28c1cc0c30861060463cf3924123526e16a472266376061f8608238a47e4) qN ve ae cg))&&(cg.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6c660168364270574455824c8643d2) qN qN ak a8))&&((((a8.all (fun a=>ae.contains a))&&(checkNodeS 51130368 34082816 17047552 511 0 0 4 []))&&(chkTr (unpackSw oS) Ea 51130368 ak dl))&&(dl.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x1641240de05201808c76272265061668a8e37d179780b4574183d634d3133874d35082cb1c7) vf Ea ai dm)&&(dm.all (fun a=>ak.contains a)))&&(chkTr (unpackSw oq) tf vf ai dn))&&(dn.all (fun a=>ai.contains a))))&&((((checkNodeS vg 9663676736 4294967808 255 0 0 4 [])&&(chkTr (unpackSw 0x8552533d76d40d878f49718d31160e01220f3a36a00a429170810c1ce05e2d2) ye vg ad dp))&&(dp.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x51b4da4995de59d55c8037c27818c688584438934830744c40b3ca2031c21812c6285244) tU ye ae dq))))&&(((((((dq.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6d060e69164d70f7520d601409705311515825018d20f1ce2912d285078e8117cd88f8d2) ru tU ac bw))&&(bw.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x36441239831e44c3c64e258651649c5ca54465f71e69c7476c11e02a422219f2e024206312008601f1640e07e18e2) tv ru ai bx))&&((((bx.all (fun a=>ac.contains a))&&(chkTr (unpackSw oq) 167977 tv ai bz))&&(bz.all (fun a=>ai.contains a)))&&(checkNodeS mu sC sD lR oF 0x9659658e38e2 10 fR)))&&((((aH.all (fun a=>ak.contains a))&&(aH.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x3434013823054443c64d55935d666171f6a06237626e41e02a322119f2e42627e189f8e2) nF mu az bA))&&(bA.all (fun a=>aH.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma A4:X sW ac 4:=U _ (G (G (G o4))) (Z (F (G (G o3))) uF)
lemma A6:X 229432 ac 4:=U _ (H (G (G o4))) (Z (F (G (G o4))) A4)
lemma yr:X qt az 7:=O (I (G (G o4))) (E (Z (G (H (G o4))) A5) (E (Z (H (H (G o4))) A6) J)) (by decide +kernel)
lemma wY:X oV aD 7:=U _ (F (H (G o4))) (Z (I (H (G o4))) yr)
lemma yu:X pQ aD 7:=U _ (G (F (G o4))) (Z (H (F (G o4))) wY)
lemma Bb:X te aH 7:=U _ (F (F (G o4))) (Z (I (F (G o4))) yu)
lemma A7:X q2 ag 6:=O (G (I (G o4))) (E ym J) (by decide +kernel)
lemma wZ:X rU ao 6:=U _ (H (I (G o4))) (Z (F (I (G o4))) A7)
lemma w1:X qj ak 6:=U _ (I (I (G o4))) (Z (G (G (H o4))) wZ)
lemma w2:X qk ak 6:=U _ (H (G (H o4))) (Z (F (G (H o4))) w1)
lemma wi:X on ah 6:=U _ (I (G (H o4))) (Z (F (I (G o4))) A7)
lemma A8:X vc ah 6:=U _ (G (H (H o4))) (Z (H (H (H o4))) wi)
lemma uU:X oJ af 6:=U _ (F (H (H o4))) (Z (I (H (H o4))) A8)
lemma A9:X pR af 6:=U _ (G (F (H o4))) (Z (H (F (H o4))) uU)
lemma uV:X oo aj 6:=U _ (F (F (H o4))) (Z (I (F (H o4))) A9)
lemma Ba:X uw ak 6:=U _ (G (I (H o4))) (Z (H (I (H o4))) uV)
lemma Bc:X tT ak 6:=U _ (F (I (H o4))) (Z (I (I (H o4))) Ba)
lemma EJ:X ve ad 4:=O (G (G (F o4))) J (by decide +kernel)
lemma uW:X qN ae 4:=U _ (H (G (F o4))) (Z (F (G (F o4))) EJ)
lemma Bd:X qN ak 4:=U _ (I (G (F o4))) (Z (G (H (F o4))) uW)
lemma EK:X 51130368 ac 4:=O (H (H (F o4))) J (by decide +kernel)
lemma EL:X Ea ak 4:=U _ (F (H (F o4))) (Z (I (H (F o4))) EK)
lemma yv:X vf ai 4:=U _ (G (F (F o4))) (Z (H (F (F o4))) EL)
lemma Be:X tf ai 4:=U _ (F (F (F o4))) (Z (I (F (F o4))) yv)
lemma EM:X vg ah 4:=O (G (I (F o4))) J (by decide +kernel)
lemma EN:X ye ad 4:=U _ (H (I (F o4))) (Z (F (I (F o4))) EM)
lemma wj:X tU ae 4:=U _ (I (I (F o4))) (Z (G (G (I o4))) EN)
lemma yw:X ru ac 4:=U _ (H (G (I o4))) (Z (F (G (I o4))) wj)
lemma yx:X tv ai 4:=U _ (I (G (I o4))) (Z (G (H (I o4))) yw)
lemma Bf:X 167977 ai 4:=U _ (H (H (I o4))) (Z (F (H (I o4))) yx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w3:X mu aH 10:=O (I (H (I o4))) (E Bb (E (Z (G (F (I o4))) w1) (E (Z (G (F (I o4))) w2) (E (Z (G (F (I o4))) Bc) (E (Z (H (F (I o4))) A0) (E (Z (G (F (I o4))) Bd) (E (Z (H (F (I o4))) Be) (E (Z (H (F (I o4))) Bf) J)))))))) (by decide +kernel)
lemma Bg:X nF az 10:=U _ (F (F (I o4))) (Z (I (F (I o4))) w3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:((((((((((chkTr (unpackSw 0x417527116d064d60e68f7df5cc58b54a4c7488509) m4 nF aG dr)&&(dr.all (fun a=>az.contains a)))&&(chkKill m4 10 14 aG))&&(chkTr (unpackSw wU) q3 ny an aO))&&((((chkTr (unpackSw rv) q4 q3 aA ch)&&(ch.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x68f60e6d071275164d49459818828c0021067a08a4) pF pE aA bB))&&(bB.all (fun a=>an.contains a))))&&((((chkTr (unpackSw 0x54a4875094c858b5cc) Eb qN ae a8)&&(chkTr (unpackSw 0xa10600e216412301f5214e05625e45a349f) 43620764160 Eb ae ds))&&(ds.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6cc6066986647120c709305f10d54a48750a4e25905cc2491e128f86188e3cf) Ec qN ai a8)))&&((((checkNodeS pS 10200547392 34510735872 rP qH 141474 7 fS)&&(chkTr (unpackSw rv) oJ pS aA bC))&&(bC.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x7c27818c6885844803) oW pS an bC)))&&(((((((chkTr (unpackSw 0x4e6604c81504447628dc5ca2d600f30362179b48919510441071c8a259628a0d06e254a) on oW aM ci)&&(ci.all (fun a=>an.contains a)))&&(checkNodeS lP ql pT lx 32 33 9 dt))&&(chkTr (unpackSw 0x1240d205e01808c7206ce61468885179780b31638a507) qi qi ai b7))&&((((checkNodeS Ed 571080714 144744480 lw nf 8796387 8 fT)&&(chkTr (unpackSw 0x16104f01b0d51097d279e85888c64d6d37073954583503133d640a5095cc4ca48755758b1cb) rW Ed a6 du))&&(du.all (fun a=>an.contains a)))&&(checkNodeS lP ql pT lx 32 32 9 fU)))&&((((chkTr (unpackSw 0x15c11d0de05a01b0998e27a145030f5ca58b54c4c8489507) oW qk ae dv)&&(dv.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x68f6516d075270d60e34d40d0451012151d72562d82931944d35937e389f) rx oW ac dw))&&(dw.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw vh) ux rx ac cj)&&(cj.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x3103cf5cc48a5495074c858b74c6096c768a64870b0040c37a2861) 145600 sW ac cb))&&(checkNodeS uy 135371 43552 os pp 2208 7 fV))))&&(((((((chkTr (unpackSw 0x3434053813024443c64c15855024835c654464970b68760874a6cc1c22852031812c42460410811447e181f8e2) sE uy ak ck)&&(ck.all (fun a=>ac.contains a)))&&(checkNodeS oJ 10737483904 17179911680 rP 0 0 5 []))&&(chkTr (unpackSw 0x1d41932972562d8215) pR oJ INP_ALL bD))&&((((chkTr (unpackSw 0x8447c259841288612428c71e4983127a400618c61e8c6803) rx pR INP_ALL fW)&&(chkTr (unpackSw 0x4135964d7df4c71d345e5cc41d58b3dc54a39b509) oW rx INP_ALL dx))&&(chkTr (unpackSw 0x45030f5d64957446036c66816427052ca1898e27a1) sF oW INP_ALL fX))&&(chkTr (unpackSw 0x61c0042152972d81962531d43107a2) qj sF INP_ALL fY)))&&((((chkTr (unpackSw 0x31049661c18a0047a2) qk qj INP_ALL bE)&&(chkTr (unpackSw vi) tT qk INP_ALL fZ))&&(checkNodeS pU 2149203968 38663102464 rP 0 0 5 []))&&(chkTr (unpackSw 0x51f4e04a15e35a456269975d38d4512072cb081145) tw pU INP_ALL dy)))&&((((chkTr (unpackSw 0x31f78742288a29059671c1043617c91cf4d565b04338a81022251669c0843e284a4648cc) tx tw INP_ALL dz)&&(chkTr (unpackSw 0x8c68038447818857c25de51b55c49959d4da) qO tx INP_ALL dA))&&(chkTr (unpackSw 0x6956136d6717758654) qr qO INP_ALL dB))&&(chkTr (unpackSw 0x55050f5914d25cd48e1cc2c704614134d44d65e7597e48df) 58254 qr INP_ALL c3))))&&(((((((chkTr (unpackSw rV) 3727374 58254 INP_ALL dC)&&(chkTr (unpackSw 0x78788b7c880984a8cc) uz tw INP_ALL dz))&&(chkTr (unpackSw 0x29921b2de1da19d25c40d59310189f) qM uz INP_ALL f0))&&(chkTr (unpackSw 0x3124c858b50948c5c754a6427056836067416c47a4) 208050 qM INP_ALL f1))&&((((chkTr (unpackSw 0x1d410140d29358771989f2d8256215) tR 208050 INP_ALL f2)&&(chkTr (unpackSw yf) tV tR INP_ALL dD))&&(chkTr (unpackSw sX) 10117158 tV INP_ALL f3))&&(checkNodeS qT 1720330 10526756 lw nf 8788065 7 f4)))&&((((chkTr (unpackSw 0x41239231259851849871e69e61e28c20c18c1060860068a48247a4) qh ru ac bx)&&(chkTr (unpackSw 0x44830c3c738a34b4095cb48854c5074c958a75a61a6da69a65d2c918b2481420020c20820458e07a08608207e3) sG qh aj bF))&&(bF.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x2832052c61c218124471b40f5855035c64c24815441038a1) rs sG ak cl)))&&((((cl.all (fun a=>aj.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma EO:X m4 aG 10:=U _ (G (G (G o2))) (Z (H (G (G o2))) Bg)
lemma Rr:T lw aG 14 [63,rR,nr,mR,mq,lF,mt,l5,lV,lG]:=killP (F (G (G o2))) EO
lemma Bh:X q3 an 7:=U _ (I (G (G o2))) (Z (I (G (F o3))) t6)
lemma E5:X q4 aA 7:=U _ (G (H (G o2))) (Z (H (H (G o2))) Bh)
lemma E6:X pF aA 7:=U _ (F (H (G o2))) (Z (I (H (G o2))) wg)
lemma Bi:X Eb ae 4:=U _ (G (F (G o2))) (Z (G (H (F o4))) uW)
lemma Bj:X 43620764160 ae 4:=U _ (H (F (G o2))) (Z (F (F (G o2))) Bi)
lemma Bk:X Ec ai 4:=U _ (I (F (G o2))) (Z (G (H (F o4))) uW)
lemma w4:X pS an 7:=O (G (I (G o2))) (E (Z (G (I (G o3))) Bj) (E (Z (F (H (F o3))) yv) (E (Z (F (H (F o3))) Bk) J))) (by decide +kernel)
lemma By:X oJ aA 7:=U _ (H (I (G o2))) (Z (F (I (G o2))) w4)
lemma wk:X oW an 7:=U _ (I (I (G o2))) (Z (F (I (G o2))) w4)
lemma Bl:X on aM 7:=U _ (G (G (H o2))) (Z (H (G (H o2))) wk)
lemma E2:T lP aM 9 []:=N (F (G (H o2))) (E Bl J) (by decide +kernel)
lemma EP:X qi ai 6:=U _ (I (G (H o2))) (Z (H (I (F o3))) yo)
lemma EQ:X Ed an 8:=O (G (H (H o2))) (E (Z (F (H (F o3))) yn) (E (Z (G (I (G o3))) uW) (E (Z (F (H (F o3))) yk) (E (Z (F (H (F o3))) EP) J)))) (by decide +kernel)
lemma ER:X rW a6 8:=U _ (H (H (H o2))) (Z (F (H (H o2))) EQ)
lemma E0:T lP a6 9 mj:=N (I (H (H o2))) (E ER J) (by decide +kernel)
lemma wl:X oW ae 6:=U _ (G (F (H o2))) (Z (H (F (H o2))) w2)
lemma w5:X rx ac 6:=U _ (F (F (H o2))) (Z (I (F (H o2))) wl)
lemma Bm:X ux ac 6:=U _ (G (I (H o2))) (Z (H (I (H o2))) w5)
lemma Bn:X 145600 ac 4:=U _ (F (I (H o2))) (Z (F (G (G o4))) A4)
lemma yy:X uy ac 7:=O (I (I (H o2))) (E Bm (E Bn J)) (by decide +kernel)
lemma ES:X sE ak 7:=U _ (G (G (F o2))) (Z (H (G (F o2))) yy)
lemma yz:X oJ INP_ALL 5:=O (F (G (F o2))) J (by decide +kernel)
lemma Bo:X pR INP_ALL 5:=U _ (I (G (F o2))) (Y 1702 yz)
lemma w6:X rx INP_ALL 5:=U _ (G (H (F o2))) (Y 1708 Bo)
lemma wm:X oW INP_ALL 5:=U _ (H (H (F o2))) (Y 2701 w6)
lemma yA:X sF INP_ALL 5:=U _ (F (H (F o2))) (Y 2643 wm)
lemma um:X qj INP_ALL 5:=U _ (I (H (F o2))) (Y 2835 yA)
lemma un:X qk INP_ALL 5:=U _ (G (F (F o2))) (Y 2393 um)
lemma uX:X tT INP_ALL 5:=U _ (H (F (F o2))) (Y 2841 un)
lemma Bp:X pU INP_ALL 5:=O (F (F (F o2))) J (by decide +kernel)
lemma yB:X tw INP_ALL 5:=U _ (I (F (F o2))) (Y 2476 Bp)
lemma yC:X tx INP_ALL 5:=U _ (G (I (F o2))) (Y 1260 yB)
lemma yD:X qO INP_ALL 5:=U _ (H (I (F o2))) (Y 874 yC)
lemma w7:X qr INP_ALL 5:=U _ (F (I (F o2))) (Y 851 yD)
lemma yE:X 58254 INP_ALL 5:=U _ (I (I (F o2))) (Y 843 w7)
lemma yI:X 3727374 INP_ALL 5:=U _ (G (G (I o2))) (Y 903 yE)
lemma wn:X uz INP_ALL 5:=U _ (H (G (I o2))) (Y 1260 yB)
lemma yF:X qM INP_ALL 5:=U _ (F (G (I o2))) (Y 1230 wn)
lemma yG:X 208050 INP_ALL 5:=U _ (I (G (I o2))) (Y 1244 yF)
lemma uo:X tR INP_ALL 5:=U _ (G (H (I o2))) (Y 3207 yG)
lemma yH:X tV INP_ALL 5:=U _ (H (H (I o2))) (Y 2253 uo)
lemma Bq:X 10117158 INP_ALL 5:=U _ (F (H (I o2))) (Y 3213 yH)
lemma wo:X qT INP_ALL 7:=O (I (H (I o2))) (E uX (E w6 (E yI (E Bq J)))) (by decide +kernel)
lemma yJ:X qh ac 4:=U _ (G (F (I o2))) (Z (G (H (I o4))) yw)
lemma Br:X sG aj 4:=U _ (H (F (I o2))) (Z (F (F (I o2))) yJ)
lemma Bs:X rs ak 4:=U _ (I (F (I o2))) (Z (G (I (I o2))) Br)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:((((((((((chkTr (unpackSw wV) pP rs ak dE)&&(dE.all (fun a=>ak.contains a)))&&(checkNodeS qm 639254538 144744484 lx mn 2513118308514 9 f5))&&(chkTr (unpackSw 0x55750558b4d15e349d2512022881ce2e019a0c510204f16101b3ce46231c6dd71a75f8638a0) lP qm aq cm))&&((((cm.all (fun a=>ak.contains a))&&(aU.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x35c42239031644a3c44dd5a35224a35cb54572069c6207486c21c22a12041a22c424306011f09f0231620e38a481f) qu ru ah bx))&&(chkTr (unpackSw 0x54a25c10358929b71540f8a14c81da51b21b5cc2de487199) 15036055552 qu ah bG)))&&((((bG.all (fun a=>ah.contains a))&&(checkNodeS oK 10739073024 21481168896 lw qH 141537 8 f6))&&(au.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x69a0823a020880e51431f6dd0c53e324b851557464) oK oK ap cn)))&&((((cn.all (fun a=>au.contains a))&&(chkTr (unpackSw 0x5dd48b4c55115638dc78a7c481060c6466921c120d343) nG oK ap co))&&(co.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x3843014053c344634252249f5a35615e44e020a69c) nG nG aw a9)))&&(((((((a9.all (fun a=>ap.contains a))&&(checkNodeS lP ql pT lx 32 32 9 cp))&&(chkTr (unpackSw 0x25020f2911ce2d218d0e20a112306016401f6e26a172366076461f) ty qr ao bt))&&(chkTr (unpackSw vj) ps oo ad aP))&&((((chkTr (unpackSw 0x5615225a34e05e449f2490cf09011104e15200d6db) on ps ao aP)&&(aP.all (fun a=>ad.contains a)))&&(chkTr (unpackSw sY) on tT INP_ALL f7))&&(chkTr (unpackSw 0x54a3dc48731950939b58b41d4c835a5cc45e) q5 on INP_ALL f8)))&&((((chkTr (unpackSw 0x68409c39022280a5166421e060119f7052a37462e4) oo q5 INP_ALL dF)&&(chkTr (unpackSw 0x2d82152561932971d4) ps oo INP_ALL dG))&&(checkNodeS lP ql pT lx qH 145570 9 f9))&&(ao.all (fun a=>a==lV||aw.contains a))))&&((((lN.all (fun r=>[lV,lF,l5,lQ].contains r))&&(ao.all (fun a=>a==l5||aU.contains a)))&&(oa.all (fun r=>[l5,lF,lQ].contains r)))&&(ao.all (fun a=>a==lF||a6.contains a)))))&&(((((((ao.all (fun a=>a==lQ||aM.contains a))&&(chkTr (unpackSw 0xa116105501b0cf1098247d879e85288c69e6536cd7073984553543133d44084d658a20c1ca) q6 lP ai dH))&&(dH.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x45175d8e32cb1455d7) vk q6 af cq))&&((((cq.all (fun a=>ai.contains a))&&(chkTr (unpackSw p9) vl vk af cq))&&(cq.all (fun a=>af.contains a)))&&(checkNodeS mo q7 q8 l6 nf 9062692 12 ga)))&&((((aA.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x71e0a112416301f0e20602212a32e419f2621e05215a45e349f5624e0412) qv te aw dI))&&(dI.all (fun a=>aH.contains a)))&&(chkTr (unpackSw 0x39b31c41d3d945e35a49621b19929d25c2de1da0047a261c) pt nG ap a9)))&&((((chkTr (unpackSw 0x5a1d44e009c68421652280a39011d2975a315e2d85e400461c1a248a7963100dc) pV pt aw bH)&&(bH.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x3843014053c344634252249f5a35615e44e022119f2a32622e41e082269c) q9 nG aw a9))&&(chkTr (unpackSw 0x2611e019f2e42222a33cf5556c3642601746684705) q5 oo ao aP))))&&(((((((chkTr (unpackSw 0x4543183d63953534175d349474860c6ca68964770b2c71881420028e07a0) 798912 qh ad bF)&&(chkTr (unpackSw 0x2972152d81d4193256) ru sG ad cl))&&(checkNodeS qn 302584000 21242880 os qH 137378 7 gb))&&(chkTr (unpackSw 0x38d4e05a351f4a15e45626427056816037466c41e02a322119f2e426281f) pW qn ao a3))&&((((a3.all (fun a=>ad.contains a))&&(chkTr (unpackSw rN) oL pW ao cr))&&(cr.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x623506447dc4d61ca1634517458dd5d72cb01c31062278449618a11d7230a16a1) ra pP ah bq)))&&((((chkTr (unpackSw 0x3dc31939b41d35a45e) pu ra ah dJ)&&(dJ.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x24b5570d185d6e33c528759310d89971f40100d79904e7da1528de08f81b) rX pu af a4))&&(a4.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Bt:X pP ak 4:=U _ (G (G (G o5))) (Z (H (G (G o5))) Bs)
lemma Bu:X qm ak 9:=O (F (G (G o5))) (E Bc (E yo (E wX (E ES (E (Y 4094 wo) (E Bt (E Bs J))))))) (by decide +kernel)
lemma w8:X lP aq 9:=U _ (I (G (G o5))) (Z (G (H (G o5))) Bu)
lemma EY:T lP aU 9 oG:=rootFree_of_subRefuteFrom _ (Z (H (H (G o5))) w8)
lemma w9:X qu ah 4:=U _ (F (H (G o5))) (Z (G (H (I o4))) yw)
lemma ET:X 15036055552 ah 4:=U _ (I (H (G o5))) (Z (G (F (G o5))) w9)
lemma yK:X oK au 8:=O (H (F (G o5))) (E (Z (F (F (G o5))) wi) (E (Z (F (F (G o5))) ET) (E (Y 3575 Bo) J))) (by decide +kernel)
lemma yL:X oK ap 8:=U _ (I (F (G o5))) (Z (G (I (G o5))) yK)
lemma uY:X nG ap 8:=U _ (H (I (G o5))) (Z (F (I (G o5))) yL)
lemma EU:X nG aw 8:=U _ (I (I (G o5))) (Z (G (G (H o5))) uY)
lemma EW:T lP aw 9 oa:=N (H (G (H o5))) (E EU J) (by decide +kernel)
lemma EV:X ty ao 6:=U _ (F (G (H o5))) (Z (I (G (I o3))) yp)
lemma uG:X ps ad 6:=U _ (I (G (H o5))) (Z (H (I (H o4))) uV)
lemma yO:X on ao 6:=U _ (G (H (H o5))) (Z (H (H (H o5))) uG)
lemma yM:X on INP_ALL 5:=U _ (F (H (H o5))) (Y 2829 uX)
lemma xc:X q5 INP_ALL 5:=U _ (I (H (H o5))) (Y 1836 yM)
lemma yN:X oo INP_ALL 5:=U _ (G (F (H o5))) (Y 1842 xc)
lemma Bv:X ps INP_ALL 5:=U _ (H (F (H o5))) (Y 1827 yN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EX:T lP ao 9 lN:=N (F (F (H o5))) (E EV (E yO (E (Y 4063 Bv) J))) (by decide +kernel)
lemma EZ:T lP ao 9 oa:=B lV (I (F (H o5))) EW (rootFree_reqMono (G (I (H o5))) EX)
lemma E1:T lP ao 9 oG:=B l5 (H (I (H o5))) EY (rootFree_reqMono (F (I (H o5))) EZ)
lemma E3:T lP ao 9 mj:=B lF (I (I (H o5))) E0 E1
lemma E4:T lP ao 9 []:=B lQ (G (G (F o5))) E2 E3
lemma yP:X lP ao 9:=subRefuteFrom_of_rootFree E4
lemma Bw:X q6 ai 9:=U _ (H (G (F o5))) (Z (F (G (F o5))) yP)
lemma Bx:X vk af 9:=U _ (I (G (F o5))) (Z (G (H (F o5))) Bw)
lemma wp:X vl af 9:=U _ (H (H (F o5))) (Z (F (H (F o5))) Bx)
lemma Hw:T mo aA 12 []:=N (I (H (F o5))) (E E5 (E E6 (E By (E (Z (G (F (F o5))) wp) J)))) (by decide +kernel)
lemma E8:X qv aw 7:=U _ (H (F (F o5))) (Z (F (F (F o5))) Bb)
lemma uH:X pt ap 8:=U _ (I (F (F o5))) (Z (G (G (H o5))) uY)
lemma E9:X pV aw 8:=U _ (G (I (F o5))) (Z (H (I (F o5))) uH)
lemma Fa:X q9 aw 8:=U _ (F (I (F o5))) (Z (G (G (H o5))) uY)
lemma Fb:X q5 ao 6:=U _ (I (I (F o5))) (Z (H (I (H o4))) uV)
lemma Bz:X 798912 ad 4:=U _ (G (G (I o5))) (Z (F (F (I o2))) yJ)
lemma xd:X ru ad 4:=U _ (H (G (I o5))) (Z (G (I (I o2))) Br)
lemma uI:X qn ad 7:=O (F (G (I o5))) (E Bz (E xd (E (Y 4087 yF) J))) (by decide +kernel)
lemma yQ:X pW ao 7:=U _ (I (G (I o5))) (Z (G (H (I o5))) uI)
lemma BA:X oL ao 7:=U _ (H (H (I o5))) (Z (F (H (I o5))) yQ)
lemma E7:X ra ah 4:=U _ (I (H (I o5))) (Z (H (H (H o3))) yj)
lemma uZ:X pu ah 4:=U _ (G (F (I o5))) (Z (H (F (I o5))) E7)
lemma BB:X rX af 4:=U _ (F (F (I o5))) (Z (I (F (I o5))) uZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:((((((((((checkNodeS 31625172829 9999307097 21625865732 lt lG 41398970531 11 gc)&&(aw.all (fun a=>ao.contains a)))&&(aw.all (fun a=>af.contains a)))&&(checkNodeS mo q7 q8 l6 32 32 12 ge))&&((((chkTr (unpackSw 0x6816036c47067456425034815445855c64c220728c08110638d41281f8a4) ub pE aI bB)&&(chkTr (unpackSw 0x6876d370175f64d50a5845e24d02832e11cf1630513a131f3e24234643648e0) pv pQ ag b9))&&(chkTr (unpackSw 0x1847a261c00a4963102838a171b10959540f1ca7e265c0444d63502c48e275c14a5d6450) nZ pv ah cs))&&(cs.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x8620c69e518392824) pw nZ ah bd)&&(bd.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x24b5570dd8516e33c528859411a88e72040201978d60d1cc4d805e7d266434609b80f68f) pX pw af a5))&&(a5.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x71168f7524d364d3590417df1c76d0) qv pX af ct)&&(ct.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x2cb75d8e31455d74511cb65d7e30454d7351) rY tv af bz))&&(chkTr (unpackSw 0x8600c23ce5542486da8e014244e5d42c875a) 20401172480 rY af bz)))&&(((((((bz.all (fun a=>af.contains a))&&(chkTr (unpackSw 0xc524b6e35573d185d66010128771f59340d89961f6a1764) 20719861760 qu af bG))&&(chkTr (unpackSw 0x5e32d775d4518cb14550b22369d3918170854e01e049f19f562262) 19629416448 qh af b5))&&(checkNodeS rZ 12113219584 17330905088 os mn 2443359172705 8 gf))&&((((chkTr (unpackSw 0x59571b40f1218832891640600e201f) pY rZ aq bf)&&(bf.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x69108e38d20d81051265d05d3591d17dc4de60b01130778a48c6d70de3cc25285655870589e5868d8) qn pY ac cu))&&(cu.all (fun a=>aq.contains a))))&&((((checkNodeS qP 370757632 21241856 qS 32 32 7 dK)&&(chkTr (unpackSw qa) sZ qP ac cv))&&(cv.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x40d59371928710189f) s3 sU ac a1)))&&((((chkTr (unpackSw s4) 91520 s3 ac bI)&&(bI.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x40d4da59951b49d5de55c28710189f) sx sU ac a1))&&(checkNodeS Ee 370758080 21242880 n7 mn 2513169422432 9 gg))))&&(((((((chkTr (unpackSw 0x36341d38531d4573cb4e259c50448b5d654a6607206826237626c81df2a32011a02e32600611210211440e17e48a2) 29444124699 Ee af dL)&&(dL.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x436491d54db7cf36169521570b2978911417472d35d98cd45f00460a19649c790322850) r3 ol aE bJ))&&(bJ.all (fun a=>an.contains a)))&&((((chkTr (unpackSw 0x5c72d375f4598cd14151320768d39f8190814c866036058a29672241c8901044876d03e2) vm Ec ag dM)&&(dM.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x3107a218a49661c0043507e21ca4d665c044) vn vm ah cw))&&(cw.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x84755925f3d36cd0c178949b1a131560f00380b51d22339769108559d41d7c84da35a8cc5de45e) 419432000 vn ag cw)&&(cw.all (fun a=>ah.contains a)))&&(checkNodeS qw 9999221056 21625832960 lw qH 137441 8 gh))&&(aE.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x6e160365570974f0df05310714d5605885ce2632d18d0) pV qw aI bK)&&(bK.all (fun a=>aE.contains a)))&&(checkNodeS vo 11106517402 21609055748 mk 32 32 9 gi))&&(chkTr (unpackSw 0x7525d218860e7a000249a3146d05506544ce71159168f50f) 31138633565 vo aI dN))))&&(((((((dN.all (fun a=>aI.contains a))&&(checkNodeS mo q7 q8 l6 nf 9054372 12 gj))&&(aI.all (fun a=>af.contains a)))&&(chkTr (unpackSw vd) qy oK aJ co))&&((((chkTr (unpackSw vh) q9 nG aJ a9)&&(chkTr (unpackSw 0x1d42152972d800461c19648a7a2310) pV pt aJ bH))&&(chkTr (unpackSw 0x4f34365b7e14d51c914344f75b8e15d52c908f0d000d111) rz ny ar aO))&&(chkTr (unpackSw 0x5172442052831c22c618139169d823) pF rz ar bL)))&&((((bL.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0xdc25c05a1da11b28370959540f8a100919b60349530f7a115e2de) ub pF aT dO))&&(dO.all (fun a=>ar.contains a)))&&(checkNodeS lU tg tW qU 32 33 9 dP)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Fc:X 31625172829 aw 11:=O (G (G (G o6))) (E E8 (E E9 (E Fa (E (Z (H (G (G o6))) Fb) (E (Z (H (G (G o6))) BA) (E (Z (F (G (G o6))) BB) J)))))) (by decide +kernel)
lemma Hu:T mo aw 12 ry:=N (I (G (G o6))) (E Fc J) (by decide +kernel)
lemma Fo:X ub aI 7:=U _ (G (H (G o6))) (Z (I (H (G o2))) wg)
lemma yR:X pv ag 6:=U _ (H (H (G o6))) (Z (H (H (I o3))) uT)
lemma u0:X nZ ah 6:=U _ (F (H (G o6))) (Z (I (H (G o6))) yR)
lemma wq:X pw ah 6:=U _ (G (F (G o6))) (Z (H (F (G o6))) u0)
lemma yS:X pX af 6:=U _ (F (F (G o6))) (Z (I (F (G o6))) wq)
lemma Fd:X qv af 6:=U _ (G (I (G o6))) (Z (H (I (G o6))) yS)
lemma yT:X rY af 4:=U _ (F (I (G o6))) (Z (F (H (I o4))) yx)
lemma yU:X 20401172480 af 4:=U _ (I (I (G o6))) (Z (G (G (H o6))) yT)
lemma BC:X 20719861760 af 4:=U _ (H (G (H o6))) (Z (G (F (G o5))) w9)
lemma Fe:X 19629416448 af 4:=U _ (F (G (H o6))) (Z (G (F (H o3))) yk)
lemma yV:X rZ af 8:=O (I (G (H o6))) (E Fd (E yS (E BB (E yT (E yU (E BC (E Fe J))))))) (by decide +kernel)
lemma u2:X pY aq 8:=U _ (G (H (H o6))) (Z (H (H (H o6))) yV)
lemma BD:X qn ac 8:=U _ (F (H (H o6))) (Z (I (H (H o6))) u2)
lemma yW:X qP ac 7:=O (G (F (H o6))) (E wf J) (by decide +kernel)
lemma BE:X sZ ac 7:=U _ (H (F (H o6))) (Z (F (F (H o6))) yW)
lemma xe:X s3 ac 4:=U _ (I (F (H o6))) (Z (F (G (G o3))) uF)
lemma Ff:X 91520 ac 4:=U _ (G (I (H o6))) (Z (H (I (H o6))) xe)
lemma Fg:X sx ac 4:=U _ (F (I (H o6))) (Z (F (G (G o3))) uF)
lemma Fh:X Ee ac 9:=O (I (I (H o6))) (E BD (E BE (E yW (E Ff (E Fg (E xe (E uF J))))))) (by decide +kernel)
lemma yZ:X 29444124699 af 9:=U _ (G (G (F o6))) (Z (H (G (F o6))) Fh)
lemma yX:X ol an 6:=O (I (H (F o3))) J (by decide +kernel)
lemma Fk:X r3 aE 6:=U _ (F (G (F o6))) (Z (I (G (F o6))) yX)
lemma Fi:X vm ag 4:=U _ (G (H (F o6))) (Z (H (H (F o6))) Bk)
lemma Fj:X vn ah 4:=U _ (F (H (F o6))) (Z (I (H (F o6))) Fi)
lemma Fl:X 419432000 ag 4:=U _ (G (F (F o6))) (Z (H (F (F o6))) Fj)
lemma yY:X qw aE 8:=O (F (F (F o6))) (E Fk (E (Z (I (F (F o6))) Fl) (E (Z (I (F (F o6))) yR) J))) (by decide +kernel)
lemma Fm:X pV aI 8:=U _ (G (I (F o6))) (Z (H (I (F o6))) yY)
lemma BF:X vo aI 9:=O (F (I (F o6))) (E Fm J) (by decide +kernel)
lemma Fp:X 31138633565 aI 9:=U _ (I (I (F o6))) (Z (G (G (I o6))) BF)
lemma Hs:T mo aI 12 qx:=N (H (G (I o6))) (E Fo (E (Z (F (G (I o6))) yZ) (E BF (E Fp J)))) (by decide +kernel)
lemma BM:X qy aJ 8:=U _ (I (G (I o6))) (Z (F (I (G o5))) yL)
lemma FF:X q9 aJ 8:=U _ (G (H (I o6))) (Z (G (G (H o5))) uY)
lemma FG:X pV aJ 8:=U _ (H (H (I o6))) (Z (H (I (F o5))) uH)
lemma xf:X rz ar 7:=U _ (F (H (I o6))) (Z (I (G (F o3))) t6)
lemma BG:X pF ar 7:=U _ (I (H (I o6))) (Z (G (F (I o6))) xf)
lemma Fq:X ub aT 7:=U _ (H (F (I o6))) (Z (F (F (I o6))) BG)
lemma FC:T lU aT 9 []:=N (I (F (I o6))) (E Fq J) (by decide +kernel)
abbrev y1:List St:=(Rq lU tg gl al nH qU nl 613566756 9).flatMap (kidsL lU qU nl 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fx:(Rq lU tg gl al nH qU nl 613566756 9).all (fun s=>!isGoalW tg s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fw:(y1.take 31).all (Fn lU tg tW qU nl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fv:(y1.drop 31).all (Fn lU tg tW qU nl 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:((((((((((checkNodeS lU tg tW qU 32 33 9 gk)&&(chkTr (unpackSw 0x59d72342312351e6a439809280620c5da76045414e8c22c84d965f35304d7c11c755c6e23e20e248d60d30101f) sQ ny aW aO))&&(chkTr (unpackSw 0x2211e02622e429f1a30950540d61581130178157d48568d889779340d719) ub sQ bg bM))&&(bM.all (fun a=>aW.contains a)))&&((((chkTr (unpackSw vp) 83906565 tU ae bw)&&(chkTr (unpackSw 0x6826c875472060e3853603cb4574233230c91551210212d62a21a25a44a489f) 90134 83906565 al bL))&&(bL.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x8669e20c518824392) 204850 90134 al dQ)))&&((((dQ.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x10140d28759371989f) tX 204850 al dR))&&(dR.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x5a15944d7418df5d32c701d3116057a349718b11d0dc09b) uc tX al bN)))&&((((bN.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x54a4c84875095cc58b6ca64860768974c70b) 910 q0 aj aL))&&(chkTr (unpackSw qI) rb 910 aj aL))&&(aL.all (fun a=>aj.contains a))))&&(((((((chkTr (unpackSw 0x24e1a02d421a28284d8d381988145639c40451e586703) 50344128 rb al bh)&&(bh.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x4808b69d20551782339114c0070ca) sG rs al b4))&&(checkNodeS lU tg tW qU nl 613566756 9 gl))&&((((al.all (fun a=>a==63||bg.contains a))&&(al.all (fun a=>a==mi||ar.contains a)))&&(ot.all (fun r=>[mi,rR].contains r)))&&(al.all (fun a=>a==rR||aT.contains a))))&&((((chkTr (unpackSw 0x4734b6497cc4ca15f4637615e230560348470f5906d5) lU lU aj cx)&&(cx.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x21d2d11d718526374f6556036e13583063e44825600df) qz oo af aP))&&(chkTr (unpackSw 0x1631240e006201f0a17647236e266061f6a18e38604513ce5d75542cb248) ra pP ao dS)))&&((((dS.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x88b7878487ca8098cc0c23ce6da554) 74898 ra aj dT))&&(dT.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x69d5172051812442832c61c2391823) th qg ae bp))))&&(((((((chkTr (unpackSw 0x6877017536cd65f08b1570d10632d524f1e15524e4362) rA th ag bO)&&(bO.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x19d7a360b00549731121b1da2de25c) rA rA af bP))&&(bP.all (fun a=>ag.contains a)))&&((((checkNodeS mo q7 q8 l6 pG 0x279e59628a38e3 12 gm)&&(aJ.all (fun a=>af.contains a)))&&(aJ.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x890480070ca71e10c4122868a4598) pF ny aK aO)))&&((((chkTr (unpackSw r4) q4 q3 aK ch)&&(chkTr (unpackSw r4) qz pS aK bC))&&(chkTr (unpackSw 0x5024da48e5c85a055a68465c61074a7228037c478f8c98838423813504474012051c21812cb283244086044) nG qw aA bK))&&(aV.all (fun a=>aq.contains a))))&&((((chkTr (unpackSw r5) pZ qt az bu)&&(checkNodeS lP ql pT lx 32 33 9 dU))&&(chkTr (unpackSw 0x2501cd18e2d221128f7df8234d351765969d041085) rY rb ac bh))&&(chkTr (unpackSw 0x4413043c63823434055d34965147446066c16836427052c61812442021c32851410048df7a2820) AQ ol aB bJ))))&&(((((((chkTr (unpackSw 0x4965145d600408214418a2082ca71161068e64f74d6d289179280f7ce8d084d38e) ty ol aB bJ)&&(chkTr (unpackSw 0x36338531d4573cb4e258b50449c5d654a65f68175c6c71e02a320219f2e22600611440e17e4) vq qP af cv))&&(chkTr (unpackSw 0x2605640df6e13e328e59210d70f1824866034cc649755) 31138631709 vq ac dV))&&(dV.all (fun a=>af.contains a)))&&((((checkNodeS pH 605179905 25428004 os 0 0 6 [])&&(chkTr (unpackSw 0x41238d4e05a451f4a15e35626427066816037456c41c22852031812c62440601230a101f1640e28a481f) vr pH ac bE))&&(bE.all (fun a=>ac.contains a)))&&(checkNodeS lP ql pT lx nl 579217572 9 gn)))&&((((aB.all (fun a=>ac.contains a))&&(chkTr (unpackSw r6) uB qT INP_ALL gp))&&(chkTr (unpackSw qb) rC uB INP_ALL dW))&&(chkTr (unpackSw 0x16401f0e20a1060123) rc rC INP_ALL gq)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma FA:T lU ar 9 uA:=N (G (G (G o7))) (E xf J) (by decide +kernel)
lemma y0:X sQ aW 7:=U _ (H (G (G o7))) (Z (I (G (F o3))) t6)
lemma Fr:X ub bg 7:=U _ (F (G (G o7))) (Z (I (G (G o7))) y0)
lemma Fy:T lU bg 9 ot:=N (I (F (I o6))) (E Fr J) (by decide +kernel)
lemma Fs:X 83906565 ae 4:=U _ (G (H (G o7))) (Z (F (G (I o4))) wj)
lemma BH:X 90134 al 4:=U _ (H (H (G o7))) (Z (F (H (G o7))) Fs)
lemma Ft:X 204850 al 4:=U _ (I (H (G o7))) (Z (G (F (G o7))) BH)
lemma xg:X tX al 4:=U _ (H (F (G o7))) (Z (F (F (G o7))) Ft)
lemma BI:X uc al 4:=U _ (I (F (G o7))) (Z (G (I (G o7))) xg)
lemma Fu:X 910 aj 4:=U _ (H (I (G o7))) (Z (G (F (G o3))) t5)
lemma xh:X rb aj 4:=U _ (F (I (G o7))) (Z (I (I (G o7))) Fu)
lemma BJ:X 50344128 al 4:=U _ (G (G (H o7))) (Z (H (G (H o7))) xh)
lemma BK:X sG al 4:=U _ (F (G (H o7))) (Z (I (G (H o3))) wd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:T lU al 9 nH:=N (I (G (H o7))) (E wd (E BI (E BJ (E BK (E BH J))))) (expandR lU tg tW qU nl 6 (Rq lU tg gl al nH qU nl 613566756 9) Fx (all_first y1 (Fn lU tg tW qU nl 8) 31 Fw Fv))
lemma FB:T lU al 9 ot:=B 63 (G (H (H o7))) Fy Fz
lemma FD:T lU al 9 uA:=B mi (H (H (H o7))) FA (rootFree_reqMono (F (H (H o7))) FB)
lemma FE:T lU al 9 []:=B rR (I (H (H o7))) FC FD
lemma y2:X lU al 9:=subRefuteFrom_of_rootFree FE
lemma xi:X lU aj 9:=U _ (G (F (H o7))) (Z (H (F (H o7))) y2)
lemma u3:X qz af 6:=U _ (F (F (H o7))) (Z (H (I (H o4))) uV)
lemma BL:X ra ao 4:=U _ (I (F (H o7))) (Z (G (I (H o7))) Bt)
lemma xj:X 74898 aj 4:=U _ (H (I (H o7))) (Z (F (I (H o7))) BL)
lemma wr:X th ae 4:=U _ (I (I (H o7))) (Z (F (H (G o3))) wW)
lemma y3:X rA ag 4:=U _ (G (G (F o7))) (Z (H (G (F o7))) wr)
lemma FH:X rA af 4:=U _ (F (G (F o7))) (Z (I (G (F o7))) y3)
lemma Hq:T mo aJ 12 rB:=N (G (H (F o7))) (E BM (E FF (E FG (E (Z (H (H (F o7))) wp) (E (Z (F (H (F o7))) xi) (E (Z (H (H (F o7))) uU) (E (Z (H (H (F o7))) u3) (E (Z (F (H (F o7))) xj) (E (Z (H (H (F o7))) FH) J))))))))) (by decide +kernel)
lemma Hh:X pF aK 7:=U _ (I (H (F o7))) (Z (I (G (F o3))) t6)
lemma Cb:X q4 aK 7:=U _ (G (F (F o7))) (Z (H (H (G o2))) Bh)
lemma Hi:X qz aK 7:=U _ (H (F (F o7))) (Z (F (I (G o2))) w4)
lemma FI:X nG aA 8:=U _ (F (F (F o7))) (Z (H (I (F o6))) yY)
lemma FQ:T lP aA 9 []:=N (H (G (H o5))) (E FI J) (by decide +kernel)
lemma FO:T lP aV 9 nd:=rootFree_of_subRefuteFrom _ (Z (I (F (F o7))) w8)
lemma y4:X pZ az 7:=U _ (G (I (F o7))) (Z (I (H (G o4))) yr)
lemma FM:T lP az 9 oA:=N (H (I (F o7))) (E y4 J) (by decide +kernel)
lemma y6:X rY ac 4:=U _ (F (I (F o7))) (Z (H (G (H o7))) xh)
lemma BO:X AQ aB 6:=U _ (I (I (F o7))) (Z (I (G (F o6))) yX)
lemma FJ:X ty aB 6:=U _ (G (G (I o7))) (Z (I (G (F o6))) yX)
lemma BN:X vq af 7:=U _ (H (G (I o7))) (Z (F (F (H o6))) yW)
lemma BP:X 31138631709 ac 7:=U _ (F (G (I o7))) (Z (I (G (I o7))) BN)
lemma y5:X pH ac 6:=O (G (H (I o7))) J (by decide +kernel)
lemma BQ:X vr ac 6:=U _ (H (H (I o7))) (Z (F (H (I o7))) y5)
lemma FK:T lP aB 9 n0:=N (I (H (I o7))) (E (Z (G (F (I o7))) y6) (E BO (E FJ (E (Z (G (F (I o7))) BP) (E (Z (G (F (I o7))) BQ) J))))) (by decide +kernel)
lemma wt:X uB INP_ALL 7:=U _ (H (F (I o7))) (Y 2957 wo)
lemma t7:X rC INP_ALL 7:=U _ (F (F (I o7))) (Y 2951 wt)
lemma u4:X rc INP_ALL 7:=U _ (I (F (I o7))) (Y 2899 t7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:((((((((((chkTr (unpackSw rd) r7 rc INP_ALL dX)&&(chkTr (unpackSw rT) nG r7 INP_ALL c4))&&(chkTr (unpackSw 0x55050f58e4d15d248d25020f2911ce2d218d10240e71a8a0) 114716 q0 ac aL))&&(checkNodeS lP ql pT lx nf 9586785 9 gr))&&((((ac.all (fun a=>a==lF||aB.contains a))&&(ac.all (fun a=>a==lQ||az.contains a)))&&(n0.all (fun r=>[lQ,l5,lV].contains r)))&&(ac.all (fun a=>a==l5||aV.contains a))))&&((((ac.all (fun a=>a==lV||aA.contains a))&&(chkTr (unpackSw 0x35340738145f3d94d658a5044995e255c65c7086827601ca2052e30441617e2) sH lP ag dY))&&(dY.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x48202060e19431a7885a010871a28240e8944c60646521d835e7cc5030a168f2215440e26d0262) re sH al cy)))&&((((cy.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x69e08620c518392824) ud th ae bO))&&(chkTr (unpackSw 0x71e59828c1064128a4) ue qg ae bp))&&(checkNodeS qQ 872415569 16780324 os mn 2305920219361 8 gt)))&&(((((((chkTr (unpackSw 0x50849a5e058254e68775f7016cd80c88685238a404283) oL qQ ag bi)&&(bi.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6d07111884940027a060e31a75268f) vs oL al dZ))&&(dZ.all (fun a=>ag.contains a)))&&((((chkTr (unpackSw 0x1d42152972d8193256) pW vs al d0)&&(d0.all (fun a=>al.contains a)))&&(checkNodeS lI p0 p3 lx 32 32 9 c5))&&(checkNodeS lZ oM oN lt pp pp 10 gu)))&&((((aQ.all (fun a=>al.contains a))&&(checkNodeS lI p0 p3 lx 32 32 9 cp))&&(chkTr (unpackSw 0x6541e008669822451e80c39210171329f59988740d0046161a249c78a3106d6262) ps oW aF ci))&&(checkNodeS lI p0 p3 lx 32 33 9 d1)))&&((((checkNodeS lI p0 p3 lx 32 32 9 d2)&&(chkTr (unpackSw qI) vt uB INP_ALL dW))&&(chkTr (unpackSw 0x2cb8e34515d775d145) qy vt INP_ALL gv))&&(chkTr (unpackSw rV) oK qy INP_ALL gw))))&&(((((((chkTr (unpackSw r8) 5767190 q0 ad aL)&&(checkNodeS lI p0 p3 lx nl 596265249 9 gx))&&(ad.all (fun a=>a==lQ||au.contains a)))&&(lC.all (fun r=>oB.contains r)))&&((((ad.all (fun a=>a==l5||aF.contains a))&&(lH.all (fun r=>sN.contains r)))&&(ad.all (fun a=>a==lV||ap.contains a)))&&(mL.all (fun r=>t0.contains r))))&&((((ad.all (fun a=>a==mt||aQ.contains a))&&(chkTr (unpackSw 0x34341531b4493e14c549d5cb5636417476df1c62640e0) lI lI af bQ))&&(bQ.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x2566d02977111944880027a060e31a2d875221568f) re vl af d3)))&&((((d3.all (fun a=>af.contains a))&&(checkNodeS lZ oM oN lt pp pp 10 gy))&&(checkNodeS mH r9 sc mk 32 33 9 dU))&&(chkTr (unpackSw 0x35a14345b74f8e15d52c93dc31941d) nZ qt aG bu))))&&(((((((checkNodeS mH r9 sc mk 32 33 9 gz)&&(chkTr (unpackSw 0xd924d6c15473df85305d1d16454cb3637d72a359101b18f60348932179509e21268650c3a4818) sd D9 aX d4))&&(d4.all (fun a=>an.contains a)))&&(checkNodeS mH r9 sc mk qH 137378 9 gA))&&((((aX.all (fun a=>ah.contains a))&&(aX.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x10359528971b40f8a1) tz qu ah bG))&&(chkTr (unpackSw rT) pZ nZ ah bd)))&&((((checkNodeS mH r9 sc mk lG 37120788644 9 gB)&&(ah.all (fun a=>a==63||aX.contains a)))&&(ah.all (fun a=>a==mi||aG.contains a)))&&(nS.all (fun r=>[mi,nr].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma up:X r7 INP_ALL 7:=U _ (G (G (G o8))) (Y 2930 u4)
lemma u5:X nG INP_ALL 7:=U _ (H (G (G o8))) (Y 1849 up)
lemma y7:X 114716 ac 4:=U _ (F (G (G o8))) (Z (G (F (G o3))) t5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FL:T lP ac 9 lN:=N (I (G (G o8))) (E (Y 4091 u5) (E BP (E y7 (E y6 J)))) (by decide +kernel)
lemma FN:T lP ac 9 n0:=B lF (G (H (G o8))) FK FL
lemma FP:T lP ac 9 oA:=B lQ (H (H (G o8))) FM (rootFree_reqMono (F (H (G o8))) FN)
lemma FR:T lP ac 9 nd:=B l5 (I (H (G o8))) FO FP
lemma FT:T lP ac 9 []:=B lV (G (F (G o8))) FQ FR
lemma wu:X lP ac 9:=subRefuteFrom_of_rootFree FT
lemma xk:X sH ag 9:=U _ (H (F (G o8))) (Z (F (F (G o8))) wu)
lemma FU:X re al 9:=U _ (I (F (G o8))) (Z (G (I (G o8))) xk)
lemma y8:X ud ae 4:=U _ (H (I (G o8))) (Z (H (G (F o7))) wr)
lemma y9:X ue ae 4:=U _ (F (I (G o8))) (Z (F (H (G o3))) wW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xl:X qQ ae 8:=O (I (I (G o8))) (E wh (E wr (E y8 (E wj (E y9 (E wW (E uT J))))))) (by decide +kernel)
lemma zd:X oL ag 8:=U _ (G (G (H o8))) (Z (H (G (H o8))) xl)
lemma BR:X vs al 8:=U _ (F (G (H o8))) (Z (I (G (H o8))) zd)
lemma xm:X pW al 8:=U _ (G (H (H o8))) (Z (H (H (H o8))) BR)
lemma ze:X lI al 9:=O (F (H (H o8))) (E xm J) (by decide +kernel)
lemma He:T lZ al 10 []:=N (I (H (H o8))) (E FU (E ze J)) (by decide +kernel)
lemma F1:T lI aQ 9 []:=rootFree_of_subRefuteFrom _ (Z (G (F (H o8))) ze)
lemma FZ:T lI ap 9 qK:=N (H (F (H o8))) (E uY J) (by decide +kernel)
lemma BS:X ps aF 7:=U _ (F (F (H o8))) (Z (H (G (H o2))) wk)
lemma FX:T lI aF 9 mL:=N (I (F (H o8))) (E BS J) (by decide +kernel)
lemma FV:T lI au 9 lH:=N (G (I (H o8))) (E yK J) (by decide +kernel)
lemma zf:X vt INP_ALL 7:=U _ (H (I (H o8))) (Y 2951 wt)
lemma zg:X qy INP_ALL 7:=U _ (F (I (H o8))) (Y 2982 zf)
lemma zh:X oK INP_ALL 7:=U _ (I (I (H o8))) (Y 1958 zg)
lemma BT:X 5767190 ad 4:=U _ (G (G (F o8))) (Z (G (F (G o3))) t5)
lemma FW:T lI ad 9 lC:=N (H (G (F o8))) (E (Y 4087 zh) (E t5 (E BT (E uG (E (Y 4087 yM) J))))) (by decide +kernel)
lemma FY:T lI ad 9 lH:=B lQ (F (G (F o8))) FV (rootFree_reqMono (I (G (F o8))) FW)
lemma F0:T lI ad 9 mL:=B l5 (G (H (F o8))) FX (rootFree_reqMono (H (H (F o8))) FY)
lemma F2:T lI ad 9 qK:=B lV (F (H (F o8))) FZ (rootFree_reqMono (I (H (F o8))) F0)
lemma F3:T lI ad 9 []:=B mt (G (F (F o8))) F1 F2
lemma uJ:X lI ad 9:=subRefuteFrom_of_rootFree F3
lemma xn:X lI af 9:=U _ (H (F (F o8))) (Z (F (F (F o8))) uJ)
lemma F4:X re af 9:=U _ (I (F (F o8))) (Z (G (I (F o8))) wp)
lemma Hc:T lZ af 10 qK:=N (H (I (F o8))) (E xn (E F4 J)) (by decide +kernel)
lemma Gd:T mH az 9 []:=N (F (I (F o8))) (E y4 J) (by decide +kernel)
lemma F5:X nZ aG 7:=U _ (I (I (F o8))) (Z (I (H (G o4))) yr)
lemma Gb:T mH aG 9 ry:=N (G (G (I o8))) (E F5 J) (by decide +kernel)
lemma F6:X sd aX 7:=U _ (H (G (I o8))) (Z (F (G (I o8))) A3)
lemma F9:T mH aX 9 nS:=N (I (G (I o8))) (E (Z (G (H (I o8))) u0) (E (Z (H (H (I o8))) wX) (E F6 J))) (by decide +kernel)
lemma F7:X tz ah 4:=U _ (F (H (I o8))) (Z (G (F (G o5))) w9)
lemma F8:X pZ ah 6:=U _ (I (H (I o8))) (Z (H (F (G o6))) u0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ga:T mH ah 9 uC:=N (G (F (I o8))) (E w9 (E u0 (E uZ (E F7 (E AY (E F8 J)))))) (by decide +kernel)
lemma Gc:T mH ah 9 nS:=B 63 (H (F (I o8))) F9 Ga
lemma Ge:T mH ah 9 ry:=B mi (F (F (I o8))) Gb (rootFree_reqMono (I (F (I o8))) Gc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:((((((((((ah.all (fun a=>a==nr||az.contains a))&&(chkTr (unpackSw 0x5d7d11cb3636454d70de85224c3e46c655808682420c39269e51801e79218c324606498) ou mH ai bY))&&(bY.all (fun a=>ah.contains a)))&&(chkTr (unpackSw r5) mH ou aq bl))&&((((bl.all (fun a=>ai.contains a))&&(chkTr (unpackSw s5) ti qn ak d5))&&(d5.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8d88138567958977d420715e0990dc01b11d05a38d) oL ti ae d6)))&&((((d6.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x5e34914dd50554b7927de80684c60e6826c82912d218d1ce20124d310384004) qA oL al cz))&&(cz.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x4f34365b7e14d51c915044475c8e25d62ca01130561d7a349718b) AR qA aq bR)))&&((((bR.all (fun a=>al.contains a))&&(checkNodeS lZ oM oN lt pp 2144 10 gC))&&(chkTr (unpackSw 0x54950a5884cb5cc4872432042821c52c61810c31023e13a242036346431f6db71a) tA pZ aU cg))&&(cg.all (fun a=>az.contains a))))&&(((((((checkNodeS lI p0 p3 lx 32 33 9 gD)&&(aW.all (fun a=>al.contains a)))&&(checkNodeS lI p0 p3 lx 32 33 9 dt))&&(chkTr (unpackSw p7) tB pU INP_ALL dy))&&((((chkTr (unpackSw px) pv tB INP_ALL d7)&&(chkTr (unpackSw 0x1812838a171b10959540f1c22c6244) tC pv INP_ALL gE))&&(chkTr (unpackSw 0x47a268f75264e6106cd71149618a) pZ tC INP_ALL d8))&&(chkTr (unpackSw 0xa116406001f0e21236957586546136d6717) tA rt ao b8)))&&((((checkNodeS lI p0 p3 lx nl 562710754 9 gF)&&(ao.all (fun a=>a==mt||aW.contains a)))&&(chkTr (unpackSw 0x56351158b4c55cb49d26421228c1c619e0e008e10601a3e141231b6df71e8a4) py lI ah d9))&&(d9.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x1d41932d8256215297) lI py ah ea)&&(ea.all (fun a=>ah.contains a)))&&(checkNodeS lZ oM oN lt pp pp 10 gG))&&(chkTr (unpackSw 0x2972152d81d319425671168f75264d60e6d04173954583543133d60417df) s6 qQ ac bi))))&&(((((((chkTr (unpackSw 0x3434023853014443c64c55835024815c654465b71b75c1c92892ca1447e18a18e2) AR s6 ak cA)&&(cA.all (fun a=>ac.contains a)))&&(checkNodeS lZ oM oN lt 32 33 10 eb))&&(chkTr (unpackSw 0xdd55a25e3d985b5822864018831d83537d522439f447) nZ nZ ae bd))&&((((checkNodeS qo 838861011 16780320 qS pp 2208 7 gH)&&(chkTr (unpackSw 0x2a32242e11e01a225f69e61c4233a146436031f3e25a35245e14e04a255f086004) 32715571230 qo ae bS))&&(bS.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x861061991da21e25c29b2dd3924124994da51d55c59e5db8248a4) qi 58254 INP_ALL dC)))&&((((chkTr (unpackSw 0x75b1435d544f2c98e1) rt qi INP_ALL gI)&&(checkNodeS pH 605179905 25428004 os 32 32 6 gJ))&&(chkTr (unpackSw l3) Ef pH INP_ALL c6))&&(chkTr (unpackSw 0x61c49618a0043107a2) sE Ef INP_ALL gK)))&&((((chkTr (unpackSw 0x8c68038447858817c22de21b25c19d2991da497311) td tx INP_ALL dA)&&(checkNodeS Eg 102236170 136314884 tS 0 0 4 []))&&(checkNodeS Eh 370671642 140509188 qS pp 2144 6 gL))&&(chkTr (unpackSw pL) qP Eh INP_ALL gM))))&&(((((((chkTr (unpackSw qa) sZ qP INP_ALL ec)&&(chkTr (unpackSw 0x28c2081c771268e75164d60f6d038d34d5865025c54c14835440810418a48207df) sI sZ INP_ALL ed))&&(chkTr (unpackSw p8) qo sI INP_ALL gN))&&(chkTr (unpackSw 0x2e419f2621e02a3221) vu qo INP_ALL ee))&&((((chkTr (unpackSw vv) vw vu INP_ALL gO)&&(chkTr (unpackSw 0x14e11a0e00140887516e361768b8d079680a31838c507) sd vw INP_ALL gP))&&(chkTr (unpackSw 0x5d7d11cb3636454d70db84f2493e16c355501978d15e8d2) vx sd INP_ALL bl))&&(chkTr (unpackSw 0x4e008669e20c5248183925a349f562) uf vx INP_ALL bY)))&&((((chkTr (unpackSw sX) Ei uf INP_ALL ef)&&(checkNodeS 3146508 1048840 2097668 511 0 0 3 []))&&(chkTr (unpackSw 0x55c50459c4ca5d04a22592012a21c72cd19f0de08611004d1520243db39241e3643216dd6626237df) tf 3146508 INP_ALL gQ))&&(chkTr (unpackSw 0x15c11d0de05a01b0998e27a145030f5d64952ca189) 738197548 tf INP_ALL gR)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Gf:T mH ah 9 []:=B nr (G (G (G o9))) Gd Ge
lemma zi:X mH ah 9:=subRefuteFrom_of_rootFree Gf
lemma xo:X ou ai 9:=U _ (H (G (G o9))) (Z (F (G (G o9))) zi)
lemma Gg:X mH aq 9:=U _ (I (G (G o9))) (Z (G (H (G o9))) xo)
lemma xp:X ti ak 8:=U _ (H (H (G o9))) (Z (F (H (G o9))) BD)
lemma xq:X oL ae 8:=U _ (I (H (G o9))) (Z (G (F (G o9))) xp)
lemma xr:X qA al 8:=U _ (H (F (G o9))) (Z (F (F (G o9))) xq)
lemma Gh:X AR aq 8:=U _ (I (F (G o9))) (Z (G (I (G o9))) xr)
lemma Ha:T lZ aq 10 mL:=N (H (I (G o9))) (E Gg (E Gh J)) (by decide +kernel)
lemma Gr:T lI aw 9 []:=rootFree_of_subRefuteFrom _ (Z (F (G (G o6))) xn)
lemma Gi:X tA aU 7:=U _ (F (I (G o9))) (Z (I (I (G o9))) y4)
lemma Gp:T lI aU 9 nd:=N (G (G (H o9))) (E Gi J) (by decide +kernel)
lemma Gn:T lI aW 9 oA:=rootFree_of_subRefuteFrom _ (Z (H (G (H o9))) ze)
lemma Gl:T lI aM 9 lH:=N (F (G (H o9))) (E Bl J) (by decide +kernel)
lemma zj:X tB INP_ALL 5:=U _ (I (G (H o9))) (Y 2476 Bp)
lemma Gj:X pv INP_ALL 5:=U _ (G (H (H o9))) (Y 2418 zj)
lemma zk:X tC INP_ALL 5:=U _ (H (H (H o9))) (Y 1394 Gj)
lemma zl:X pZ INP_ALL 5:=U _ (F (H (H o9))) (Y 1393 zk)
lemma Gk:X tA ao 6:=U _ (I (H (H o9))) (Z (I (I (F o3))) wX)
lemma Gm:T lI ao 9 lC:=N (G (F (H o9))) (E yO (E (Y 4063 zl) (E BL (E Gk (E yQ J))))) (by decide +kernel)
lemma Go:T lI ao 9 lH:=B lQ (G (G (F o5))) Gl (rootFree_reqMono (I (G (F o8))) Gm)
lemma Gq:T lI ao 9 oA:=B mt (H (F (H o9))) Gn Go
lemma Gs:T lI ao 9 nd:=B l5 (H (I (H o5))) Gp Gq
lemma Gt:T lI ao 9 []:=B lV (I (F (H o5))) Gr Gs
lemma xt:X lI ao 9:=subRefuteFrom_of_rootFree Gt
lemma zm:X py ah 9:=U _ (F (F (H o9))) (Z (I (F (H o9))) xt)
lemma zn:X lI ah 9:=U _ (G (I (H o9))) (Z (H (I (H o9))) zm)
lemma G8:T lZ ah 10 lH:=N (F (I (H o9))) (E zi (E zn J)) (by decide +kernel)
lemma zo:X s6 ac 8:=U _ (I (I (H o9))) (Z (H (G (H o8))) xl)
lemma zp:X AR ak 8:=U _ (G (G (F o9))) (Z (H (G (F o9))) zo)
lemma G6:T lZ ak 10 lC:=N (F (G (F o9))) (E zp J) (by decide +kernel)
lemma GS:X nZ ae 6:=U _ (I (G (F o9))) (Z (H (F (G o6))) u0)
lemma xu:X qo ae 7:=O (G (H (F o9))) (E wh (E wc J)) (by decide +kernel)
lemma GT:X 32715571230 ae 7:=U _ (H (H (F o9))) (Z (F (H (F o9))) xu)
lemma zq:X qi INP_ALL 5:=U _ (I (H (F o9))) (Y 903 yE)
lemma zv:X rt INP_ALL 5:=U _ (G (F (F o9))) (Y 2709 zq)
lemma xv:X pH INP_ALL 6:=O (H (F (F o9))) (E um J) (by decide +kernel)
lemma wv:X Ef INP_ALL 6:=U _ (F (F (F o9))) (Y 2397 xv)
lemma xx:X sE INP_ALL 6:=U _ (I (F (F o9))) (Y 2521 wv)
lemma Gu:X td INP_ALL 5:=U _ (G (I (F o9))) (Y 874 yC)
lemma BU:X Eg INP_ALL 4:=O (H (I (F o9))) J (by decide +kernel)
lemma Gv:X Eh INP_ALL 6:=O (F (I (F o9))) (E Gu (E BU J)) (by decide +kernel)
lemma BV:X qP INP_ALL 6:=U _ (I (I (F o9))) (Y 1945 Gv)
lemma zr:X sZ INP_ALL 6:=U _ (G (G (I o9))) (Y 1500 BV)
lemma BW:X sI INP_ALL 6:=U _ (H (G (I o9))) (Y 1486 zr)
lemma zt:X qo INP_ALL 6:=U _ (F (G (I o9))) (Y 2515 BW)
lemma BX:X vu INP_ALL 6:=U _ (I (G (I o9))) (Y 3283 zt)
lemma Gw:X vw INP_ALL 6:=U _ (G (H (I o9))) (Y 3313 BX)
lemma BY:X sd INP_ALL 6:=U _ (H (H (I o9))) (Y 3761 Gw)
lemma zu:X vx INP_ALL 6:=U _ (F (H (I o9))) (Y 1717 BY)
lemma xw:X uf INP_ALL 6:=U _ (I (H (I o9))) (Y 1461 zu)
lemma xy:X Ei INP_ALL 6:=U _ (G (F (I o9))) (Y 3229 xw)
lemma Gx:X 3146508 INP_ALL 3:=O (H (F (I o9))) J (by decide +kernel)
lemma Gy:X tf INP_ALL 3:=U _ (F (F (I o9))) (Y 779 Gx)
lemma GA:X 738197548 INP_ALL 3:=U _ (I (F (I o9))) (Y 2641 Gy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pa:((((((((((chkTr (unpackSw pL) Ej Eg INP_ALL gS)&&(chkTr (unpackSw 0x41439a3024483e04da59551b4835c956164870969e60674c6e428c1852631030860df8a1824) 637689894 Ej INP_ALL gT))&&(checkNodeS Ek 637681674 134258724 os pp 2146 6 gU))&&(checkNodeS qm 639254538 144744484 lx mn 2303738914976 8 gV))&&((((chkTr (unpackSw 0x59871e41212488628c0a10600e201f) re qm INP_ALL c7)&&(chkTr (unpackSw vj) 4792338 74898 ad cB))&&(cB.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x19f1e02212622a32e4) tD qn ad a3)))&&((((chkTr (unpackSw r4) vy tD ad cC)&&(cC.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8097c87878cc88b84a) El vy ad eg))&&(eg.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw vz) tj El ad cD)&&(cD.all (fun a=>ad.contains a)))&&(checkNodeS nK tk tY mk qH 133347 8 gW))&&(chkTr (unpackSw 0x5a15944d7418df5d32c711d0dc09b) ol tR INP_ALL dD)))&&(((((((chkTr (unpackSw 0x2475530cd85f6d93c111104e15208f) rX pu ag a4)&&(chkTr (unpackSw 0x31d79a19b49c01e88e28f5901121e14e206450a08c0d8) uc rX ae eh))&&(eh.all (fun a=>ag.contains a)))&&(checkNodeS nK tk tY mk nl 562968802 8 gX))&&((((chkTr (unpackSw 0xc52426c65413c384504b64c4c73497cb11d28c71e59941b88601961831579809b692812764) Em pu ak a4)&&(chkTr (unpackSw 0xc10416d965985f7df3cd34d5534d32471c7) ud Em ak ei))&&(ei.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x7056835d374144d1598df2c76425536d93cd0c185f247601) 323825683 uf INP_ALL ef)))&&((((checkNodeS nK tk tY mk nf 8796322 8 gY)&&(chkTr (unpackSw 0x44d5d37416066c46836427052c61812442031c22851418df) tR ol ac a2))&&(chkTr (unpackSw 0x3124986427056836067416c41c22852031812c62440067a4) tV qM ac bs))&&(checkNodeS nK tk tY mk pp uD 8 gZ)))&&((((checkNodeS pF 302059712 16786432 tS 0 0 5 [])&&(chkTr (unpackSw vA) pE pF INP_ALL a3))&&(chkTr (unpackSw vz) ny pE INP_ALL cD))&&(checkNodeS nK tk tY mk nl 562440354 8 g0))))&&(((((((INP_ALL.all (fun a=>a==nr||ac.contains a))&&(qd.all (fun r=>[nr,63,mR,mi].contains r)))&&(INP_ALL.all (fun a=>a==63||ak.contains a)))&&(INP_ALL.all (fun a=>a==mi||ae.contains a)))&&((((qf.all (fun r=>[mi,mR].contains r))&&(INP_ALL.all (fun a=>a==mR||ad.contains a)))&&(chkTr (unpackSw l3) 10385895 nK INP_ALL g1))&&(chkTr (unpackSw 0x4513d15d755775d6dd2cb24b16301f0e40a10601228e2863) vB 10385895 INP_ALL g2)))&&((((chkTr (unpackSw 0x31f49942289028a59c7161043617cf1c94db6550434645de) vC vB INP_ALL g3)&&(chkTr (unpackSw 0x7586956136547176d6) vD vC INP_ALL g4))&&(chkTr (unpackSw vE) 3994575 vD INP_ALL c8))&&(chkTr (unpackSw 0x55c51b59d4da5de499) En 3994575 INP_ALL g5)))&&((((chkTr (unpackSw 0x64874c6896ca00531160b7a349719d) Eo En INP_ALL g6)&&(chkTr (unpackSw 0x2561d42971932152d8) 511303710 Eo INP_ALL g7))&&(chkTr (unpackSw 0x25c1da1992de21b29d3dc35a31945e39b41d55c4da4995de51b59d) tz rb ae bh))&&(chkTr (unpackSw 0xda25955b3de85d1c14c33467c529f5a142448930c398) qu pu ae a4))))&&(((((((chkTr (unpackSw 0x61c00418a4963107a2) 469762076 th ae bO)&&(checkNodeS lZ oM oN lt oF 0x8e59658618a3 10 g8))&&(checkNodeS lZ oM oN lt 32 32 10 cE))&&(chkTr (unpackSw 0x51b4d949a5de59d55c68f64d60e7527116d07df38934730844c40b3ca041) pW oL ac cz))&&((((checkNodeS lZ oM oN lt 32 33 10 c5)&&(chkTr (unpackSw 0x69d0a339120580b5170601e061d00b3111a37854970e22621642e4) pX rt INP_ALL g9))&&(chkTr (unpackSw 0x1038a128940f71b595) 15267323904 pX INP_ALL ej))&&(chkTr (unpackSw 0x8602480c23ce6da554) 23622410262 pZ INP_ALL hk)))&&((((checkNodeS mH r9 sc mk lG vF 8 hB)&&(checkNodeS vG 9663811584 34370519040 rP 0 0 4 []))&&(chkTr (unpackSw 0x8540d36d82553d779a49801961e19b31d8ce5d715d7522cf4518a059411a70e2a14207c264e1c380309b68f) Ep vG INP_ALL hC))&&(checkNodeS lZ oM oN lt oY 0x9649249228a2861 10 hE)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Gz:X Ej INP_ALL 4:=U _ (G (G (G pa))) (Y 921 BU)
lemma GB:X 637689894 INP_ALL 4:=U _ (H (G (G pa))) (Y 476 Gz)
lemma BZ:X Ek INP_ALL 6:=O (F (G (G pa))) (E GA (E GB J)) (by decide +kernel)
lemma zw:X qm INP_ALL 8:=O (I (G (G pa))) (E wo (E un (E zv (E zq (E xx (E xy (E BZ J))))))) (by decide +kernel)
lemma GU:X re INP_ALL 8:=U _ (G (H (G pa))) (Y 2973 zw)
lemma B0:X 4792338 ad 4:=U _ (H (H (G pa))) (Z (F (H (G pa))) xj)
lemma zx:X tD ad 7:=U _ (I (H (G pa))) (Z (G (H (I o5))) uI)
lemma GC:X vy ad 7:=U _ (G (F (G pa))) (Z (H (F (G pa))) zx)
lemma zy:X El ad 7:=U _ (F (F (G pa))) (Z (I (F (G pa))) GC)
lemma ww:X tj ad 7:=U _ (G (I (G pa))) (Z (H (I (G pa))) zy)
lemma GN:T nK ad 8 []:=N (F (I (G pa))) (E B0 (E xd (E ww J))) (by decide +kernel)
lemma GE:X ol INP_ALL 5:=U _ (I (I (G pa))) (Y 2253 uo)
lemma GD:X rX ag 4:=U _ (G (G (H pa))) (Z (I (F (I o5))) uZ)
lemma B1:X uc ae 4:=U _ (H (G (H pa))) (Z (F (G (H pa))) GD)
lemma GK:T nK ae 8 nN:=N (I (G (H pa))) (E (Y 4079 GE) (E B1 (E y8 (E yi (E (Y 4079 xw) J))))) (by decide +kernel)
lemma B2:X Em ak 4:=U _ (G (H (H pa))) (Z (I (F (I o5))) uZ)
lemma GF:X ud ak 4:=U _ (H (H (H pa))) (Z (F (H (H pa))) B2)
lemma B3:X 323825683 INP_ALL 6:=U _ (I (H (H pa))) (Y 3229 xw)
lemma GI:T nK ak 8 qf:=N (G (F (H pa))) (E (Y 4094 yH) (E (Y 4094 uo) (E GF (E (Y 4094 B3) J)))) (by decide +kernel)
lemma B4:X tR ac 6:=U _ (H (F (H pa))) (Z (H (F (F o3))) we)
lemma zz:X tV ac 6:=U _ (F (F (H pa))) (Z (I (F (F o3))) wf)
lemma GG:T nK ac 8 ro:=N (I (F (H pa))) (E B4 (E zz J)) (by decide +kernel)
lemma wx:X pF INP_ALL 5:=O (G (I (H pa))) J (by decide +kernel)
lemma xz:X pE INP_ALL 5:=U _ (H (I (H pa))) (Y 1238 wx)
lemma wy:X ny INP_ALL 5:=U _ (F (I (H pa))) (Y 2262 xz)
lemma GH:T nK INP_ALL 8 qd:=N (I (I (H pa))) (E yH (E wy (E yF (E xw (E B3 J))))) (by decide +kernel)
lemma GJ:T nK INP_ALL 8 ro:=B nr (G (G (F pa))) GG (rootFree_reqMono (H (G (F pa))) GH)
lemma GM:T nK INP_ALL 8 qf:=B 63 (F (G (F pa))) GI GJ
lemma GP:T nK INP_ALL 8 nN:=B mi (I (G (F pa))) GK (rootFree_reqMono (G (H (F pa))) GM)
lemma GQ:T nK INP_ALL 8 []:=B mR (H (H (F pa))) GN GP
lemma zA:X nK INP_ALL 8:=subRefuteFrom_of_rootFree GQ
lemma xA:X 10385895 INP_ALL 8:=U _ (F (H (F pa))) (Y 3293 zA)
lemma xB:X vB INP_ALL 8:=U _ (I (H (F pa))) (Y 2511 xA)
lemma GR:X vC INP_ALL 8:=U _ (G (F (F pa))) (Y 1518 xB)
lemma zB:X vD INP_ALL 8:=U _ (H (F (F pa))) (Y 1014 GR)
lemma wz:X 3994575 INP_ALL 8:=U _ (F (F (F pa))) (Y 1006 zB)
lemma zC:X En INP_ALL 8:=U _ (I (F (F pa))) (Y 975 wz)
lemma B5:X Eo INP_ALL 8:=U _ (G (I (F pa))) (Y 983 zC)
lemma wB:X 511303710 INP_ALL 8:=U _ (H (I (F pa))) (Y 1943 B5)
lemma GV:X tz ae 4:=U _ (F (I (F pa))) (Z (H (G (H o7))) xh)
lemma GW:X qu ae 4:=U _ (I (I (F pa))) (Z (I (F (I o5))) uZ)
lemma GX:X 469762076 ae 4:=U _ (G (G (I pa))) (Z (H (G (F o7))) wr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G4:T lZ ae 10 od:=N (H (G (I pa))) (E GS (E GT (E (Y 4079 GU) (E (Y 4079 wB) (E GV (E GW (E GX (E (Y 4079 zu) J)))))))) (by decide +kernel)
lemma G2:T lZ ad 10 mF:=N (F (G (I pa))) (E uJ J) (by decide +kernel)
lemma G0:T lZ ao 10 ms:=N (F (G (I pa))) (E xt J) (by decide +kernel)
lemma B6:X pW ac 8:=U _ (I (G (I pa))) (Z (F (F (G o9))) xq)
lemma GY:T lZ ac 10 mb:=N (G (H (I pa))) (E B6 J) (by decide +kernel)
lemma zD:X pX INP_ALL 5:=U _ (H (H (I pa))) (Y 917 zv)
lemma B7:X 15267323904 INP_ALL 5:=U _ (F (H (I pa))) (Y 1716 zD)
lemma zE:X 23622410262 INP_ALL 5:=U _ (I (H (I pa))) (Y 1829 zl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:X mH INP_ALL 8:=O (G (F (I pa))) (E zl (E B7 (E zE (E zv (E BY (E zu J)))))) (by decide +kernel)
lemma B8:X vG INP_ALL 4:=O (H (F (I pa))) J (by decide +kernel)
lemma B9:X Ep INP_ALL 4:=U _ (F (F (I pa))) (Y 2668 B8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GZ:T lZ INP_ALL 10 mG:=N (I (F (I pa))) (E zF (E wB (E zh (E u5 (E up (E yI (E zD (E zE (E B7 (E B9 J)))))))))) (by decide +kernel)
abbrev zH:List St:=(Rq mo q7 hO af o1 l6 0x20820820820820820820820 0x269e79e39249658a28a28a2 12).flatMap (kidsL mo l6 0x20820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:(Rq mo q7 hO af o1 l6 0x20820820820820820820820 0x269e79e39249658a28a28a2 12).all (fun s=>!isGoalW q7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:(zH.take 8).all (Fn mo q7 q8 l6 0x20820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:(zH.drop 8).all (Fn mo q7 q8 l6 0x20820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pb:((((((((((mG.all (fun r=>[nr,63,mR,mi,mq,mt,l5,lQ,lV].contains r))&&(INP_ALL.all (fun a=>a==mq||ao.contains a)))&&(mb.all (fun r=>[mq,63,mR,mi,mt,l5,lQ,lV].contains r)))&&(ms.all (fun r=>[mR,63,mi,mt,l5,lQ,lV].contains r)))&&((((mF.all (fun r=>[mi,63,mt,l5,lQ,lV].contains r))&&(INP_ALL.all (fun a=>a==lQ||ah.contains a)))&&(INP_ALL.all (fun a=>a==l5||aq.contains a)))&&(INP_ALL.all (fun a=>a==lV||af.contains a))))&&((((INP_ALL.all (fun a=>a==mt||al.contains a))&&(chkTr (unpackSw vH) 32715696030 lZ INP_ALL hG))&&(checkNodeS mo q7 q8 l6 nf 8800548 12 hH))&&(chkTr (unpackSw 0x4c85cc50954a48758b) py lI af ek)))&&((((ek.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x417df1c735964d4d33dc41d39b45e) tE py af el))&&(el.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x4565d1d14d77e334b20f2d218d250) lU lU af cx)))&&(((((((chkTr (unpackSw vI) pV r7 INP_ALL c4)&&(chkTr (unpackSw 0x58b50954a4875cc4c8) q9 nG INP_ALL hI))&&(chkTr (unpackSw 0x69a3823433c4446405301208514820) 117440519 sx ae bZ))&&(checkNodeS qR 370757651 21241860 n7 nf 9320675 8 hJ))&&((((chkTr (unpackSw 0x4493153e134341b5c755f4c159974b6e36452641c60e0) qR qR af em)&&(em.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0xdc56205a4e011d5a301b1896034a130f79515e5e4) q1 qR af bT))&&(bT.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0xc524b6e35573d185d66061f6a1764) pu pu af a4)&&(checkNodeS mo q7 q8 l6 0x20820820820820820820820 0x269e79e39249658a28a28a2 12 hO))&&(af.all (fun a=>a==mi||aK.contains a)))&&(o1.all (fun r=>[mi,63,rR,nr,mq].contains r))))&&((((af.all (fun a=>a==rR||aJ.contains a))&&(oT.all (fun r=>[rR,63,nr,mq].contains r)))&&(af.all (fun a=>a==63||aI.contains a)))&&(af.all (fun a=>a==mq||aw.contains a)))))&&(((((((qx.all (fun r=>[mq,nr].contains r))&&(af.all (fun a=>a==nr||aA.contains a)))&&(chkKill mo 12 14 aK))&&(aK.all (fun a=>af.contains a)))&&((((chkTr (unpackSw 0x1e02a322119f2e4262) rf oV aD bv)&&(chkTr (unpackSw 0x40f39259551871b69e1e02a122419f2e32620601240a301f1610e2) pv oV aD bv))&&(checkNodeS tF 1946157393 55851355172 lR qH 141474 10 hQ))&&(chkKill tF 10 14 aD)))&&((((chkTr (unpackSw px) 318768320 t9 ae b2)&&(checkNodeS ug 370753554 4202500 134217727 32 34 7 hU))&&(ar.all (fun a=>al.contains a)))&&(chkTr (unpackSw r6) 369190294 ug ar cF)))&&((((cF.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0x3874013d345f3595094875835495e14db20a2842e21dc08416305d8227de69c) 385877463 ug ar cF))&&(checkNodeS lU tg tW qU oY 0x9658a29659658a2 10 hV))&&(ar.all (fun a=>ae.contains a)))))&&(((((((chkKill lU 10 14 ar)&&(checkNodeS mr qp p4 lx 32 33 9 c9))&&(chkTr (unpackSw 0x44931b3cf3953434215ca49c5554c45a27476db64171f2491c62a40c3120861) qO ol aq a2))&&(checkNodeS mr qp p4 lx qH 141540 9 hW))&&((((aS.all (fun a=>ae.contains a))&&(aS.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x8d67847d081c88a75560364f7094864d258c04d107408) qk rU ah a7))&&(chkTr (unpackSw 0x54a3ca4c83485cc44c50938948730758b40b) sF qk ah en)))&&((((en.all (fun a=>ah.contains a))&&(checkNodeS mr qp p4 lx nf 9054371 9 hX))&&(aG.all (fun a=>ae.contains a)))&&(aG.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma G1:T lZ INP_ALL 10 mb:=B nr (G (G (F pa))) GY (rootFree_reqMono (G (G (G pb))) GZ)
lemma G3:T lZ INP_ALL 10 ms:=B mq (H (G (G pb))) G0 (rootFree_reqMono (F (G (G pb))) G1)
lemma G5:T lZ INP_ALL 10 mF:=B mR (H (H (F pa))) G2 (rootFree_reqMono (I (G (G pb))) G3)
lemma G7:T lZ INP_ALL 10 od:=B mi (I (G (F pa))) G4 (rootFree_reqMono (G (H (G pb))) G5)
lemma G9:T lZ INP_ALL 10 lC:=B 63 (F (G (F pa))) G6 G7
lemma Hb:T lZ INP_ALL 10 lH:=B lQ (H (H (G pb))) G8 (rootFree_reqMono (I (G (F o8))) G9)
lemma Hd:T lZ INP_ALL 10 mL:=B l5 (F (H (G pb))) Ha (rootFree_reqMono (H (H (F o8))) Hb)
lemma Hf:T lZ INP_ALL 10 qK:=B lV (I (H (G pb))) Hc (rootFree_reqMono (I (H (F o8))) Hd)
lemma Hg:T lZ INP_ALL 10 []:=B mt (G (F (G pb))) He Hf
lemma Ca:X lZ INP_ALL 10:=subRefuteFrom_of_rootFree Hg
lemma xC:X 32715696030 INP_ALL 10:=U _ (H (F (G pb))) (Y 1981 Ca)
lemma Ho:T mo aK 12 oT:=N (F (F (G pb))) (E Hh (E Cb (E Hi (E (Y 3055 xC) J)))) (by decide +kernel)
lemma zG:X py af 9:=U _ (I (F (G pb))) (Z (G (I (G pb))) xn)
lemma Cd:X tE af 9:=U _ (H (I (G pb))) (Z (F (I (G pb))) zG)
lemma Ce:X lU af 9:=U _ (I (I (G pb))) (Z (H (F (H o7))) y2)
lemma zI:X pV INP_ALL 7:=U _ (G (G (H pb))) (Y 1849 up)
lemma Hn:X q9 INP_ALL 7:=U _ (H (G (H pb))) (Y 1837 u5)
lemma Cc:X 117440519 ae 4:=U _ (F (G (H pb))) (Z (G (H (G o3))) yh)
lemma Hj:X qR ae 8:=O (I (G (H pb))) (E wr (E Cc (E B1 (E yh J)))) (by decide +kernel)
lemma wC:X qR af 8:=U _ (G (H (H pb))) (Z (H (H (H pb))) Hj)
lemma zJ:X q1 af 8:=U _ (F (H (H pb))) (Z (I (H (H pb))) wC)
lemma Cf:X pu af 4:=U _ (G (F (H pb))) (Z (I (F (I o5))) uZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:T mo af 12 o1:=N (H (F (H pb))) (E Bx (E zG (E wp (E Cd (E yZ (E Ce (E uU (E u3 (E (Y 3071 zI) (E (Y 3071 Hn) (E zJ (E Cf (E BC (E yU (E (Y 3071 xc) J))))))))))))))) (expandR mo q7 q8 l6 0x20820820820820820820820 9 (Rq mo q7 hO af o1 l6 0x20820820820820820820820 0x269e79e39249658a28a28a2 12) Hm (all_first zH (Fn mo q7 q8 l6 0x20820820820820820820820 11) 8 Hl Hk))
lemma Hr:T mo af 12 oT:=B mi (F (F (H pb))) Ho (rootFree_reqMono (I (F (H pb))) Hp)
lemma Ht:T mo af 12 rB:=B rR (G (I (H pb))) Hq (rootFree_reqMono (H (I (H pb))) Hr)
lemma Hv:T mo af 12 qx:=B 63 (F (I (H pb))) Hs Ht
lemma Hx:T mo af 12 ry:=B mq (I (I (H pb))) Hu (rootFree_reqMono (G (G (F pb))) Hv)
lemma Hy:T mo af 12 []:=B nr (H (G (F pb))) Hw Hx
lemma u6:X mo af 12:=subRefuteFrom_of_rootFree Hy
lemma Rs:T lw aK 14 [63,rR,nr,mR,mq,lF,mt,l5,lQ,lG]:=killP (F (G (F pb))) (Z (I (G (F pb))) u6)
lemma Hz:X rf aD 7:=U _ (G (H (F pb))) (Z (H (F (G o4))) wY)
lemma HA:X pv aD 7:=U _ (H (H (F pb))) (Z (H (F (G o4))) wY)
lemma Cg:X tF aD 10:=O (F (H (F pb))) (E Hz (E HA (E yu J))) (by decide +kernel)
lemma Ru:T lw aD 14 [63,rR,nr,mR,mq,mt,l5,lQ,lV,lG]:=killP (I (H (F pb))) Cg
lemma Ci:X 318768320 ae 4:=U _ (G (F (F pb))) (Z (F (F (G o3))) wc)
lemma Ch:X ug ar 7:=O (H (F (F pb))) (E (Z (F (F (F pb))) wd) J) (by decide +kernel)
lemma HB:X 369190294 ar 7:=U _ (I (F (F pb))) (Z (G (I (F pb))) Ch)
lemma HC:X 385877463 ar 7:=U _ (H (I (F pb))) (Z (G (I (F pb))) Ch)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zK:X lU ar 10:=O (F (I (F pb))) (E xf (E BG (E (Z (F (F (F pb))) BI) (E (Z (F (F (F pb))) BJ) (E (Z (I (I (F pb))) Ci) (E (Z (I (I (F pb))) Cc) (E HB (E HC (E (Z (F (F (F pb))) wd) (E (Z (F (F (F pb))) BK) J)))))))))) (by decide +kernel)
lemma Rv:T lw ar 14 [63,rR,nr,mR,mq,lF,l5,lQ,lV,lG]:=killP (G (G (I pb))) zK
lemma HK:T mr an 9 []:=N (H (G (I pb))) (E wk J) (by decide +kernel)
lemma HD:X qO aq 6:=U _ (F (G (I pb))) (Z (H (F (F o3))) we)
lemma HI:T mr aS 9 t1:=N (I (G (I pb))) (E (Z (G (H (I pb))) y9) (E (Y 3823 un) (E (Z (H (H (I pb))) HD) J))) (by decide +kernel)
lemma u7:X qk ah 6:=U _ (F (H (I pb))) (Z (G (G (H o4))) wZ)
lemma Cj:X sF ah 6:=U _ (I (H (I pb))) (Z (G (F (I pb))) u7)
lemma HG:T mr aG 9 nD:=N (H (F (I pb))) (E (Y 3567 yD) (E (Z (F (F (I pb))) wl) (E (Z (I (F (I pb))) u7) (E (Z (I (F (I pb))) Cj) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pc:((((((((((checkNodeS mr qp p4 lx 32 33 9 hY)&&(chkTr (unpackSw 0x6d90c155324785f3cd) 562298913 qN ae a8))&&(checkNodeS mr qp p4 lx mn 2375730481442 9 hZ))&&(ae.all (fun a=>a==lF||aD.contains a)))&&((((ae.all (fun a=>a==lQ||aG.contains a))&&(n1.all (fun r=>[lQ,l5,lG].contains r)))&&(ae.all (fun a=>a==l5||aS.contains a)))&&(ae.all (fun a=>a==lG||an.contains a))))&&((((chkTr (unpackSw mO) p5 mr ae bn)&&(bn.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x24d54e0d18526d03cf28158288671140348878c60d3097d864e35575246168f) qt pw ac a5))&&(chkTr (unpackSw sY) pR rx ac cj)))&&((((checkNodeS nF 10738139162 51554328608 lR nf 9054370 9 h5)&&(chkTr (unpackSw 0x35941d39a31b45e3dc4c758b5084895cc54a65b6991c92070410817df81f) m4 nF ae eo))&&(eo.all (fun a=>ac.contains a)))&&(checkNodeS Er 839061523 16785440 134217727 32 32 8 ep)))&&(((((((chkTr (unpackSw 0x65160b75d7056e36971d218c2c52862642187d07a48e388481604d0050934cf4985d7312451) 318846163 Er aK er)&&(er.all (fun a=>an.contains a)))&&(checkNodeS mD sB sV n7 32 32 9 h6))&&(checkNodeS mD sB sV n7 32 33 9 h7))&&((((chkTr (unpackSw tc) ny ny ar aO)&&(checkNodeS mD sB sV n7 32 33 9 ep))&&(checkNodeS mD sB sV n7 32 33 9 h8))&&(checkNodeS mD sB sV n7 nf 9586978 9 h9)))&&((((ae.all (fun a=>a==mt||ar.contains a))&&(pI.all (fun r=>[lG,lV].contains r)))&&(ae.all (fun a=>a==lV||aK.contains a)))&&(chkTr (unpackSw 0x1e019f2e42a3262221) pA mD ae cG)))&&((((cG.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x55c51b59d4da5de4993dc39b41d35a45e319) qO qr ak bt))&&(checkNodeS sJ 302583808 157589504 os 32 32 7 dK))&&(chkTr (unpackSw 0x34641238c31e4643d84c459850a49c5e264171e68775f1c22862021812e024404512408601f1630e27e3824) rD sJ ai es))))&&(((((((es.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x6016345175d8c55d72cb01f0e20a1) se rD af cH))&&(cH.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x4e66010d40128759371f8991504442ca5d67628dc08f6a1) rg se ag et))&&((((et.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x1d431061c7a219600448a2d8215297) qB rg ah cI))&&(cI.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x2465450c18416c33c228c58c1078867094081a448601f6213201de4c90617c365b35b2d875544968f) sf qB ak eu)))&&((((eu.all (fun a=>ah.contains a))&&(checkNodeS mr qp p4 lx lG 39217146018 9 ia))&&(chkTr (unpackSw qI) p5 mr ao bU))&&(bU.all (fun a=>ak.contains a))))&&((((chkTr (unpackSw 0x51e4d248658c56464f6037096e17d078488a302408185) pB p5 ah bU)&&(bU.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x6d064e75268f60d711) rh pB ah cJ))&&(cJ.all (fun a=>ah.contains a)))))&&(((((((checkNodeS lK n2 n3 lA pp uD 11 ib)&&(chkTr (unpackSw mO) oO mu aY bA))&&(checkNodeS lK n2 n3 lA 32 32 11 ic))&&(chkTr (unpackSw wU) ri rD ai cH))&&((((checkNodeS 971477049 805507097 165969952 lR 32 32 8 ev)&&(chkTr (unpackSw 0x2a32212e41e019f2624233a146436031f3e25a35215e44e049f562) rf oV ae ew))&&(ew.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x85e5590dd25a3db7980171943151632e0461282403349) pw pw ae a5)))&&((((checkNodeS lK n2 n3 lA nl 613574819 11 ie)&&(checkNodeS mr qp p4 lx pp 2144 8 ig))&&(chkTr (unpackSw 0x25c1da59340d89f1012997072de21b) 2929344 Ep INP_ALL ii))&&(checkNodeS 6657600 69696 6587904 tS 0 0 3 [])))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma HE:T mr aD 9 n1:=N (G (G (G pc))) (E yu J) (by decide +kernel)
lemma Ck:X 562298913 ae 4:=U _ (H (G (G pc))) (Z (G (H (F o4))) uW)
lemma HF:T mr ae 9 lz:=N (F (G (G pc))) (E wl (E Bi (E uW (E Ck (E wj (E y9 (E uT J))))))) (by decide +kernel)
lemma HH:T mr ae 9 n1:=B lF (I (G (G pc))) HE HF
lemma HJ:T mr ae 9 nD:=B lQ (G (H (G pc))) HG (rootFree_reqMono (H (H (G pc))) HH)
lemma HL:T mr ae 9 t1:=B l5 (F (H (G pc))) HI HJ
lemma HM:T mr ae 9 []:=B lG (I (H (G pc))) HK HL
lemma zL:X mr ae 9:=subRefuteFrom_of_rootFree HM
lemma I7:X p5 ae 9:=U _ (G (F (G pc))) (Z (H (F (G pc))) zL)
lemma HN:X qt ac 6:=U _ (F (F (G pc))) (Z (I (F (G o6))) wq)
lemma HO:X pR ac 6:=U _ (I (F (G pc))) (Z (H (I (H o2))) w5)
lemma Cl:X nF ac 9:=O (G (I (G pc))) (E HN (E HO (E w5 (E zz J)))) (by decide +kernel)
lemma CQ:X m4 ae 9:=U _ (H (I (G pc))) (Z (F (I (G pc))) Cl)
lemma HP:X Er an 8:=O (I (I (G pc))) (E t6 J) (by decide +kernel)
lemma HQ:X 318846163 aK 8:=U _ (G (G (H pc))) (Z (H (G (H pc))) HP)
lemma HY:T mD aK 9 []:=N (F (G (H pc))) (E HQ J) (by decide +kernel)
lemma HW:T mD an 9 nd:=N (I (G (H pc))) (E wg J) (by decide +kernel)
lemma HR:X ny ar 7:=U _ (G (H (H pc))) (Z (I (G (F o3))) t6)
lemma HU:T mD ar 9 pI:=N (H (H (H pc))) (E HR J) (by decide +kernel)
lemma HS:T mD aD 9 pK:=N (F (H (H pc))) (E wY J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HT:T mD ae 9 mz:=N (I (H (H pc))) (E wh (E wc (E y8 (E Ci J)))) (by decide +kernel)
lemma HV:T mD ae 9 pK:=B lF (I (G (G pc))) HS HT
lemma HX:T mD ae 9 pI:=B mt (G (F (H pc))) HU HV
lemma HZ:T mD ae 9 nd:=B lG (I (H (G pc))) HW (rootFree_reqMono (H (F (H pc))) HX)
lemma H0:T mD ae 9 []:=B lV (F (F (H pc))) HY HZ
lemma Cm:X mD ae 9:=subRefuteFrom_of_rootFree H0
lemma CR:X pA ae 9:=U _ (I (F (H pc))) (Z (G (I (H pc))) Cm)
lemma H2:X qO ak 6:=U _ (H (I (H pc))) (Z (I (G (I o3))) yp)
lemma H1:X sJ ac 7:=O (F (I (H pc))) (E wf J) (by decide +kernel)
lemma xD:X rD ai 7:=U _ (I (I (H pc))) (Z (G (G (F pc))) H1)
lemma xE:X se af 7:=U _ (H (G (F pc))) (Z (F (G (F pc))) xD)
lemma xF:X rg ag 7:=U _ (I (G (F pc))) (Z (G (H (F pc))) xE)
lemma Cn:X qB ah 7:=U _ (H (H (F pc))) (Z (F (H (F pc))) xF)
lemma H3:X sf ak 7:=U _ (I (H (F pc))) (Z (G (F (F pc))) Cn)
lemma xG:X mr ak 9:=O (H (F (F pc))) (E H2 (E w1 (E w2 (E H3 (E (Y 4094 t7) (E Bd J)))))) (by decide +kernel)
lemma Co:X p5 ao 9:=U _ (F (F (F pc))) (Z (I (F (F pc))) xG)
lemma xH:X pB ah 9:=U _ (G (I (F pc))) (Z (H (I (F pc))) Co)
lemma Cp:X rh ah 9:=U _ (F (I (F pc))) (Z (I (I (F pc))) xH)
lemma I4:T lK ah 11 []:=N (G (G (I pc))) (E Cp (E xH J)) (by decide +kernel)
lemma Cq:X oO aY 10:=U _ (H (G (I pc))) (Z (I (F (I o4))) w3)
lemma Iq:T lK aY 11 mj:=N (F (G (I pc))) (E Cq J) (by decide +kernel)
lemma Cr:X ri ai 7:=U _ (I (G (I pc))) (Z (F (G (F pc))) xD)
lemma H4:X 971477049 ai 8:=O (G (H (I pc))) (E xD J) (by decide +kernel)
lemma zM:X rf ae 6:=U _ (H (H (I pc))) (Z (F (H (I pc))) wh)
lemma zN:X pw ae 6:=U _ (I (H (I pc))) (Z (I (F (G o6))) wq)
lemma Io:T lK an 11 rp:=N (G (F (I pc))) (E (Z (F (H (F o3))) Cr) (E (Z (F (H (F o3))) H4) (E (Z (F (H (F o3))) yv) (E (Z (G (I (G o3))) zM) (E (Z (G (I (G o3))) zN) J))))) (by decide +kernel)
lemma H5:T mr ah 8 []:=N (H (F (I pc))) (E (Y 3583 t7) (E u7 J)) (by decide +kernel)
lemma zO:X 2929344 INP_ALL 4:=U _ (F (F (I pc))) (Y 1692 B9)
lemma zP:X 6657600 INP_ALL 3:=O (I (F (I pc))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pd:((((((((((checkNodeS AS 594112 6596096 os qH 133281 6 ij)&&(chkTr (unpackSw rE) vJ AS INP_ALL ex))&&(chkTr (unpackSw 0x88612441259828c71e8038447817c2) sf vJ INP_ALL ik))&&(checkNodeS mr qp p4 lx nl 562702496 8 il))&&((((chkTr (unpackSw mO) p5 mr INP_ALL im)&&(chkTr (unpackSw qC) sg p5 INP_ALL io))&&(chkTr (unpackSw 0x88a10740858c70981008d38e51220868e0df3e05646e030248660245475435a) vK sg INP_ALL ip))&&(chkTr (unpackSw vL) rh vK INP_ALL iq)))&&((((chkTr (unpackSw 0x35a45e31941d3dc39b) pB rh INP_ALL ir)&&(chkTr (unpackSw 0x4135964d7df4c71d345e5cc39b5093dc54a41d58b) 187245 sE INP_ALL ey))&&(chkTr (unpackSw 0x2d67628dc14a5c445019562179b00948330f2440d61d466005428371b8a111558940f6a1) tG qo INP_ALL ee))&&(chkTr (unpackSw vE) 3933135 tG INP_ALL ez)))&&((((chkTr (unpackSw 0x55050f5914cd5d248e1c70416597df) 62415 3933135 INP_ALL it)&&(chkTr (unpackSw 0x20824c08e04f0d215011100d82086451455869a6de) 162279 62415 INP_ALL eA))&&(chkTr (unpackSw 0x6a06c274871460e39f3c14474130a30540c514b1170132211e02632e129519f5225575e3824) tH pH ag bE))&&(chkTr (unpackSw 0xe228c59812488671e41201f0600a1) uy tH ag bD)))&&(((((((bD.all (fun a=>ag.contains a))&&(checkNodeS sR 152011 43556 tm nf 8788065 8 iu))&&(checkNodeS sR 152011 43556 tm 32 32 8 iv))&&(INP_ALL.all (fun a=>a==lF||ag.contains a)))&&((((chkTr (unpackSw 0x218831a35939b3dc41d45e4994da51b55c59d5de61a7a0) Es sR INP_ALL iw)&&(chkTr (unpackSw 0x5a4c815c4507448e25ca2d609938d68181f50721311d58b) 721423083 sE INP_ALL ey))&&(checkNodeS Et 639107531 p4 lB lG 37086701600 9 ix))&&(chkTr (unpackSw l3) 57811619893 Et INP_ALL iy)))&&((((chkTr (unpackSw 0x4135964d7df4d31c745e41d3dc39b) tI ou ai bl)&&(chkTr (unpackSw 0x610619e1da21b25c2992dd31241249859861d71e7a48a4) Eu AS INP_ALL ex))&&(chkTr (unpackSw 0x31e3d838c34642449c50a4c45a268764171f1c32a1120) rD Eu INP_ALL iz))&&(chkTr (unpackSw 0xa116406001f0e2123) ri rD INP_ALL iA)))&&((((chkTr (unpackSw 0x5094c848b5ca58754c6a166062376271f6e43833423054444013c6) qB ri INP_ALL eB)&&(chkTr (unpackSw 0x1d41932d8297256215) tJ qB INP_ALL eC))&&(chkTr (unpackSw 0x35940738145f3d34da5885024995e055a65d70b6856077636c81e328c20619f2e42600451061610e17e38e2) vM uy ag ck))&&(chkTr (unpackSw oq) pH vM ag eD))))&&(((((((eD.all (fun a=>ag.contains a))&&(checkNodeS mu sC sD lR 32 32 8 iB))&&(checkNodeS mu sC sD lR 32 32 8 ev))&&(chkTr (unpackSw 0x25020f2911ce2d218d) AQ qr INP_ALL c3))&&((((chkTr (unpackSw 0x35941a39b31d45e3dc4d359365d7191c72870411017df89f) 755159085 Ek INP_ALL iC)&&(checkNodeS mu sC sD lR nl 562436258 8 iD))&&(checkNodeS mu sC sD lR 32 33 8 iE))&&(chkTr (unpackSw vp) 218157069 qO INP_ALL dB)))&&((((checkNodeS mu sC sD lR lG vF 8 iF)&&(oQ.all (fun r=>[lQ,nr,lF,lG].contains r)))&&(INP_ALL.all (fun a=>a==lG||ai.contains a)))&&(m0.all (fun r=>t4.contains r))))&&((((checkNodeS lK n2 n3 lA mn 2375679355043 11 iG)&&(ai.all (fun a=>a==mi||an.contains a)))&&(ai.all (fun a=>a==mq||aY.contains a)))&&(chkTr (unpackSw 0x35a45e39b0c13d96cd85f55324741d) sh rh ag eE))))&&(((((((eE.all (fun a=>ah.contains a))&&(chkTr (unpackSw s7) sI qo ae bS))&&(chkTr (unpackSw 0x6d368164d70775f0d801f08605210c1645184d058a5e220c1d12e38247cf392) 53435633713 sI ag eF))&&(eF.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw 0xd52576d33d485810970740888c04f64d7d268180675f) si Es INP_ALL iH)&&(chkTr (unpackSw 0x49918d59a10271428e4088a051b20f5de2d255c250) 798723 rA ag bP))&&(chkTr (unpackSw 0xd04f1c93434d565b7e10d0111152) AT 798723 ag cK))&&(cK.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x4df3537cd0416591c750d39f8130816992075643d88520c66de24c5d24645a3423) vN tG INP_ALL ez)&&(chkTr (unpackSw 0x1c21812c624439169d82320508b517) vO vN INP_ALL iI))&&(chkTr (unpackSw 0x4435065c7e24d61ca) 61203517497 vO INP_ALL da))&&(checkNodeS lK n2 n3 lA mn 2515283097825 11 iJ)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cs:X AS INP_ALL 6:=O (G (G (G pd))) (E zO (E zP (E wn J))) (by decide +kernel)
lemma Ct:X vJ INP_ALL 6:=U _ (H (G (G pd))) (Y 1742 Cs)
lemma wD:X sf INP_ALL 6:=U _ (F (G (G pd))) (Y 1898 Ct)
lemma H6:T mr INP_ALL 8 mj:=N (I (G (G pd))) (E t7 (E un (E um (E w7 (E wD J))))) (by decide +kernel)
lemma H7:T mr INP_ALL 8 []:=B lQ (H (H (G pb))) H5 H6
lemma wE:X mr INP_ALL 8:=subRefuteFrom_of_rootFree H7
lemma Cu:X p5 INP_ALL 8:=U _ (G (H (G pd))) (Y 2907 wE)
lemma zQ:X sg INP_ALL 8:=U _ (H (H (G pd))) (Y 2938 Cu)
lemma zR:X vK INP_ALL 8:=U _ (F (H (G pd))) (Y 1914 zQ)
lemma xI:X rh INP_ALL 8:=U _ (I (H (G pd))) (Y 3879 zR)
lemma wH:X pB INP_ALL 8:=U _ (G (F (G pd))) (Y 3885 xI)
lemma zT:X 187245 INP_ALL 6:=U _ (H (F (G pd))) (Y 2969 xx)
lemma Cv:X tG INP_ALL 6:=U _ (F (F (G pd))) (Y 3283 zt)
lemma zS:X 3933135 INP_ALL 6:=U _ (I (F (G pd))) (Y 1002 Cv)
lemma xJ:X 62415 INP_ALL 6:=U _ (G (I (G pd))) (Y 971 zS)
lemma zU:X 162279 INP_ALL 6:=U _ (H (I (G pd))) (Y 967 xJ)
lemma xK:X tH ag 6:=U _ (F (I (G pd))) (Z (F (H (I o7))) y5)
lemma xL:X uy ag 6:=U _ (I (I (G pd))) (Z (G (G (H pd))) xK)
lemma H8:T sR ag 8 []:=N (H (G (H pd))) (E (Y 4031 zT) (E (Y 4031 xJ) (E (Y 4031 zU) (E xL J)))) (by decide +kernel)
lemma H9:T sR INP_ALL 8 ml:=N (F (G (H pd))) (E wt J) (by decide +kernel)
lemma Ia:T sR INP_ALL 8 []:=B lF (I (G (H pd))) H8 H9
lemma Cw:X sR INP_ALL 8:=subRefuteFrom_of_rootFree Ia
lemma Cx:X Es INP_ALL 8:=U _ (G (H (H pd))) (Y 3015 Cw)
lemma wF:X 721423083 INP_ALL 6:=U _ (H (H (H pd))) (Y 2969 xx)
lemma Cy:X Et INP_ALL 9:=O (F (H (H pd))) (E Cx (E wE (E wF (E xx (E zS (E wv J)))))) (by decide +kernel)
lemma Im:X 57811619893 INP_ALL 9:=U _ (I (H (H pd))) (Y 3035 Cy)
lemma In:X tI ai 9:=U _ (G (F (H pd))) (Z (G (H (G o9))) xo)
lemma zV:X Eu INP_ALL 6:=U _ (H (F (H pd))) (Y 1742 Cs)
lemma uq:X rD INP_ALL 6:=U _ (F (F (H pd))) (Y 2780 zV)
lemma wG:X ri INP_ALL 6:=U _ (I (F (H pd))) (Y 2653 uq)
lemma Cz:X qB INP_ALL 6:=U _ (G (I (H pd))) (Y 2684 wG)
lemma ur:X tJ INP_ALL 6:=U _ (H (I (H pd))) (Y 3635 Cz)
lemma CA:X vM ag 7:=U _ (F (I (H pd))) (Z (H (G (F o2))) yy)
lemma CB:X pH ag 7:=U _ (I (I (H pd))) (Z (G (G (F pd))) CA)
lemma Ij:T mu ag 8 []:=N (H (G (F pd))) (E CB J) (by decide +kernel)
lemma Ih:T mu ai 8 ml:=N (F (G (F pd))) (E xD J) (by decide +kernel)
lemma CC:X AQ INP_ALL 5:=U _ (I (G (F pd))) (Y 843 w7)
lemma CD:X 755159085 INP_ALL 6:=U _ (G (H (F pd))) (Y 2965 BZ)
lemma If:T mu ac 8 m0:=N (H (H (F pd))) (E (Y 4091 uX) (E (Y 4091 CC) (E (Y 4091 CD) (E (Y 4091 uq) (E y5 J))))) (by decide +kernel)
lemma Ic:T mu ah 8 qe:=N (F (H (F pd))) (E u7 J) (by decide +kernel)
lemma Ib:X 218157069 INP_ALL 5:=U _ (I (H (F pd))) (Y 851 yD)
lemma Ie:T mu INP_ALL 8 oQ:=N (G (F (F pd))) (E un (E uX (E Ib (E um (E CD (E uq J)))))) (by decide +kernel)
lemma Ig:T mu INP_ALL 8 qe:=B lQ (H (H (G pb))) Ic (rootFree_reqMono (H (F (F pd))) Ie)
lemma Ii:T mu INP_ALL 8 m0:=B nr (G (G (F pa))) If Ig
lemma Ik:T mu INP_ALL 8 ml:=B lG (F (F (F pd))) Ih (rootFree_reqMono (I (F (F pd))) Ii)
lemma Il:T mu INP_ALL 8 []:=B lF (I (G (H pd))) Ij Ik
lemma ut:X mu INP_ALL 8:=subRefuteFrom_of_rootFree Il
lemma Ip:T lK ai 11 sO:=N (G (I (F pd))) (E Cr (E (Y 2047 wH) (E (Y 2047 xI) (E (Y 2047 Im) (E In (E (Y 2047 ur) (E (Y 2047 ut) J))))))) (by decide +kernel)
lemma Ir:T lK ai 11 rp:=B mi (H (I (F pd))) Io Ip
lemma I2:T lK ai 11 mj:=B mq (F (I (F pd))) Iq Ir
lemma wJ:X sh ag 9:=U _ (I (I (F pd))) (Z (G (G (I pd))) Cp)
lemma Is:X sI ae 7:=U _ (H (G (I pd))) (Z (F (H (F o9))) xu)
lemma It:X 53435633713 ag 7:=U _ (F (G (I pd))) (Z (I (G (I pd))) Is)
lemma CG:X si INP_ALL 8:=U _ (G (H (I pd))) (Y 3027 Cx)
lemma wI:X 798723 ag 4:=U _ (H (H (I pd))) (Z (I (G (F o7))) y3)
lemma xM:X AT ag 4:=U _ (F (H (I pd))) (Z (I (H (I pd))) wI)
lemma CE:X vN INP_ALL 6:=U _ (G (F (I pd))) (Y 1002 Cv)
lemma CF:X vO INP_ALL 6:=U _ (H (F (I pd))) (Y 2534 CE)
lemma Iu:X 61203517497 INP_ALL 6:=U _ (F (F (I pd))) (Y 3301 CF)
lemma I0:T lK ag 11 lO:=N (I (F (I pd))) (E wJ (E CA (E It (E CB (E (Y 4031 CG) (E xM (E (Y 4031 Iu) J))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pe:((((((((((chkTr (unpackSw 0x35964d7df1c70414d345b74f8e12c91435d53dc41d) rj ou aq bl)&&(checkNodeS lK n2 n3 lA pp uD 11 iK))&&(checkNodeS rk 10000355353 21632417796 lB 32 32 10 cL))&&(aA.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x85f5530c16d92473cd) pt r7 INP_ALL c4)&&(checkNodeS qs 1134937 6587908 lx 32 33 8 iL))&&(chkTr (unpackSw 0x29320d2d91c125f7186926466e44153433e14c55630e0) 5592405 sZ INP_ALL ed))&&(checkNodeS qs 1134937 6587908 lx pp 2147 8 iM)))&&((((chkTr (unpackSw 0x2052dd1e31912576866646126d838135f3d35044e2061) qs qs ag eG)&&(eG.all (fun a=>ac.contains a)))&&(chkTr (unpackSw s8) tn qs af eH))&&(eH.all (fun a=>ag.contains a))))&&((((checkNodeS rk 10000355353 21632417796 lB mn 2304830220450 10 iN)&&(checkNodeS lK n2 n3 lA 32 32 11 iO))&&(checkNodeS lK n2 n3 lA 32 33 11 cL))&&(chkTr (unpackSw 0x44d5d374760c6ca68964870b1418df) 9320640 ol ac a2)))&&(((((((chkTr (unpackSw qa) uz qM ac bs)&&(chkTr (unpackSw qb) 212211 qo ac bS))&&(checkNodeS vQ 725203 12856352 lx nl 562702498 9 iP))&&(chkTr (unpackSw 0x3434013823054443c64d55935d664970768860b74a6cc7e189f8e2) tn vQ ak cM))&&((((cM.all (fun a=>ac.contains a))&&(checkNodeS lK n2 n3 lA 32 33 11 iQ))&&(chkTr (unpackSw mO) oO mu INP_ALL cN))&&(checkNodeS lK n2 n3 lA nl 613558435 11 iR)))&&((((chkTr (unpackSw p9) rj mH INP_ALL eI)&&(chkTr (unpackSw 0x39282420c51869e086) tI rj INP_ALL iS))&&(chkTr (unpackSw vi) 60144451640 tJ INP_ALL eJ))&&(chkTr (unpackSw qC) se ri INP_ALL eB)))&&((((chkTr (unpackSw vR) rg tJ INP_ALL eJ)&&(checkNodeS 62174761017 10469183513 51705577504 lX mn 2373548910752 9 iT))&&(chkTr (unpackSw qC) 31632773120 oO INP_ALL iU))&&(chkTr (unpackSw p9) qv pX INP_ALL ej))))&&(((((((chkTr (unpackSw 0x28c5981068a471e4121cc4d80467e465e352) vS qv INP_ALL iV)&&(chkTr (unpackSw oq) te vS INP_ALL iW))&&(chkTr (unpackSw yd) nZ tC INP_ALL d8))&&(chkTr (unpackSw 0x85f0c13cd5532476d9) tK ps INP_ALL iX))&&((((checkNodeS lK n2 n3 lA sj 0x9659658e38e28a28a1 11 iY)&&(mA.all (fun r=>[mi,63,nr,mq,lF,l5,lQ,lV,lG].contains r)))&&(md.all (fun r=>[mq,63,nr,lF,l5,lQ,lV,lG].contains r)))&&(mI.all (fun r=>[lV,lF,l5,lQ,lG].contains r))))&&((((lz.all (fun r=>rq.contains r))&&(lO.all (fun r=>pM.contains r)))&&(checkNodeS lw mT mU lr mn 2374656739621 14 iZ))&&(checkNodeS 956305017 805306457 150998560 lw 32 32 8 c9)))&&((((checkNodeS m4 10468982873 51690606112 lR lG 40358525026 10 i0)&&(chkTr (unpackSw 0x5640df6e12633e04866031853027552d74547094087e14d504365b1c935b68f) ov m4 aF bV))&&(bV.all (fun a=>an.contains a)))&&(chkKill ov 10 14 aF))))&&(((((((chkTr (unpackSw 0x1d42152d81962972537a200431061c) tK oo ad aP)&&(chkTr (unpackSw r8) 5506389 qr INP_ALL c3))&&(checkNodeS ov 9664725337 21481391620 lR nf 9058466 9 i1))&&(ap.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x3484143823084603da4ca59650449a5e255c64b71c68560a7631c72012df0411041617df8a2) mu ov au eK)&&(eK.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x24c5580d285e6e43c628759310d89971f4011c94d504f7db661343) nF mu aC eL))&&(eL.all (fun a=>au.contains a))))&&((((chkTr (unpackSw 0x5dd4a34d150b5458d97cd80784170b75b60764f6896c32c91d224644f3c2143) 24702185472 tD af cC)&&(chkTr (unpackSw ng) q2 qj INP_ALL bE))&&(checkNodeS rl 3591983104 21496078336 mk nl 596527201 9 i2))&&(ap.all (fun a=>af.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma CH:X rj aq 9:=U _ (G (G (G pe))) (Z (G (H (G o9))) xo)
lemma IY:T lK aq 11 lE:=N (H (G (G pe))) (E CH (E w8 J)) (by decide +kernel)
lemma IA:T rk aA 10 []:=N (F (G (G pe))) (E (Z (I (G (G pe))) wu) J) (by decide +kernel)
lemma uK:X pt INP_ALL 7:=U _ (G (H (G pe))) (Y 1849 up)
lemma Iw:T qs aB 8 []:=N (H (H (G pe))) (E BO J) (by decide +kernel)
lemma Iv:X 5592405 INP_ALL 6:=U _ (F (H (G pe))) (Y 1486 zr)
lemma Ix:T qs ac 8 ml:=N (I (H (G pe))) (E y7 (E (Y 4091 Iv) J)) (by decide +kernel)
lemma Iy:T qs ac 8 []:=B lF (G (H (G o8))) Iw Ix
lemma Iz:X qs ac 8:=subRefuteFrom_of_rootFree Iy
lemma CI:X qs ag 8:=U _ (G (F (G pe))) (Z (H (F (G pe))) Iz)
lemma CJ:X tn af 8:=U _ (F (F (G pe))) (Z (I (F (G pe))) CI)
lemma IB:T rk af 10 ry:=N (G (I (G pe))) (E (Y 3071 uK) (E (Y 3071 up) (E (Y 3071 u5) (E Cf (E xE (E BN (E CJ J))))))) (by decide +kernel)
lemma IC:T rk af 10 []:=B nr (H (G (F pb))) IA IB
lemma IE:X rk af 10:=subRefuteFrom_of_rootFree IC
lemma IW:T lK af 11 lz:=N (H (I (G pe))) (E IE J) (by decide +kernel)
lemma IU:T lK ac 11 mI:=N (F (I (G pe))) (E wu J) (by decide +kernel)
lemma IF:X 9320640 ac 6:=U _ (I (I (G pe))) (Z (H (F (F o3))) we)
lemma IG:X uz ac 6:=U _ (G (G (H pe))) (Z (I (F (F o3))) wf)
lemma CK:X 212211 ac 7:=U _ (H (G (H pe))) (Z (F (H (F o9))) xu)
lemma CL:X vQ ac 9:=O (F (G (H pe))) (E B4 (E zz (E IF (E IG (E CK J))))) (by decide +kernel)
lemma zW:X tn ak 9:=U _ (I (G (H pe))) (Z (G (H (H pe))) CL)
lemma IS:T lK ak 11 m5:=N (H (H (H pe))) (E zW J) (by decide +kernel)
lemma IQ:T lK ao 11 m1:=N (F (I (G pe))) (E yP J) (by decide +kernel)
lemma zX:X oO INP_ALL 8:=U _ (F (H (H pe))) (Y 2909 ut)
lemma IN:T lK ae 11 md:=N (I (H (H pe))) (E (Y 4079 uK) (E (Y 4079 ut) (E (Y 4079 zX) (E zM (E zN J))))) (by decide +kernel)
lemma IH:X rj INP_ALL 8:=U _ (G (F (H pe))) (Y 1973 zF)
lemma xN:X tI INP_ALL 8:=U _ (H (F (H pe))) (Y 1909 IH)
lemma CM:X 60144451640 INP_ALL 6:=U _ (F (F (H pe))) (Y 3641 ur)
lemma II:X se INP_ALL 6:=U _ (I (F (H pe))) (Y 2684 wG)
lemma zY:X rg INP_ALL 6:=U _ (G (I (H pe))) (Y 3641 ur)
lemma CN:X 62174761017 INP_ALL 9:=O (H (I (H pe))) (E xN (E wG (E ur (E CM (E II (E zY (E uq J))))))) (by decide +kernel)
lemma CO:X 31632773120 INP_ALL 8:=U _ (F (I (H pe))) (Y 2940 zX)
lemma IJ:X qv INP_ALL 5:=U _ (I (I (H pe))) (Y 1716 zD)
lemma IK:X vS INP_ALL 5:=U _ (G (G (F pe))) (Y 1652 IJ)
lemma CP:X te INP_ALL 5:=U _ (H (G (F pe))) (Y 2676 IK)
lemma IL:X nZ INP_ALL 5:=U _ (F (G (F pe))) (Y 1393 zk)
lemma IM:X tK INP_ALL 5:=U _ (I (G (F pe))) (Y 1833 Bv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IP:T lK INP_ALL 11 mA:=N (G (H (F pe))) (E CN (E CO (E xN (E ut (E zX (E up (E uK (E u5 (E CP (E IL (E IM (E zk J)))))))))))) (by decide +kernel)
lemma IR:T lK INP_ALL 11 md:=B mi (I (G (F pa))) IN (rootFree_reqMono (H (H (F pe))) IP)
lemma IT:T lK INP_ALL 11 m1:=B mq (H (G (G pb))) IQ (rootFree_reqMono (F (H (F pe))) IR)
lemma IV:T lK INP_ALL 11 m5:=B 63 (F (G (F pa))) IS IT
lemma IX:T lK INP_ALL 11 mI:=B nr (G (G (F pa))) IU IV
lemma IZ:T lK INP_ALL 11 lz:=B lV (I (H (G pb))) IW (rootFree_reqMono (I (H (F pe))) IX)
lemma I1:T lK INP_ALL 11 lE:=B l5 (F (H (G pb))) IY (rootFree_reqMono (G (F (F pe))) IZ)
lemma I3:T lK INP_ALL 11 lO:=B lF (I (G (H pd))) I0 I1
lemma I5:T lK INP_ALL 11 mj:=B lG (F (F (F pd))) I2 (rootFree_reqMono (H (F (F pe))) I3)
lemma I6:T lK INP_ALL 11 []:=B lQ (H (H (G pb))) I4 I5
lemma zZ:X lK INP_ALL 11:=subRefuteFrom_of_rootFree I6
lemma Rw:T lw ae 14 nO:=N (F (F (F pe))) (E xq (E I7 (E CQ (E CR (E zL (E (Y 4079 xC) (E (Y 4079 zZ) J))))))) (by decide +kernel)
lemma I8:X 956305017 an 8:=O (I (F (F pe))) (E wk J) (by decide +kernel)
lemma z3:X m4 an 10:=O (G (I (F pe))) (E w4 (E I8 (E (Z (G (I (G o3))) zM) (E (Z (G (I (G o3))) zN) (E (Z (F (H (F o3))) Be) (E (Z (G (I (G o3))) Bj) J)))))) (by decide +kernel)
lemma I9:X ov aF 10:=U _ (H (I (F pe))) (Z (F (I (F pe))) z3)
lemma Rx:T lw aF 14 [63,rR,nr,mi,mq,lF,mt,lQ,lV,lG]:=killP (I (I (F pe))) I9
lemma wK:X tK ad 6:=U _ (G (G (I pe))) (Z (H (I (H o4))) uV)
lemma z4:X 5506389 INP_ALL 5:=U _ (H (G (I pe))) (Y 843 w7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CS:X ov ap 9:=O (F (G (I pe))) (E (Z (I (G (I pe))) uG) (E (Z (I (G (I pe))) wK) (E (Y 3063 z4) (E (Y 3063 Ct) J)))) (by decide +kernel)
lemma xO:X mu au 9:=U _ (G (H (I pe))) (Z (H (H (I pe))) CS)
lemma xU:X nF aC 9:=U _ (F (H (I pe))) (Z (I (H (I pe))) xO)
lemma xP:X 24702185472 af 7:=U _ (G (F (I pe))) (Z (H (F (G pa))) zx)
lemma CT:X q2 INP_ALL 5:=U _ (H (F (I pe))) (Y 2393 um)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ja:X rl ap 9:=O (F (F (I pe))) (E (Z (I (F (I pe))) xP) (E (Z (I (G (I pe))) zx) (E (Z (I (G (I pe))) xd) (E (Y 3063 CT) (E (Y 3063 yB) J))))) (by decide +kernel)
abbrev z6:List St:=(Rq mE rF i7 ad oC lW oF 0x8e49259618a2 10).flatMap (kidsL mE lW oF 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:(Rq mE rF i7 ad oC lW oF 0x8e49259618a2 10).all (fun s=>!isGoalW rF s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:(z6.take 24).all (Fn mE rF sk lW oF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jg:(z6.drop 24).all (Fn mE rF sk lW oF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pf:((((((((((chkTr (unpackSw ng) oX rl aC eM)&&(eM.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x54a50858b4c95cc48725c21a29d1db2de1990d008e11104f15200d69a820) AU rz aF bL))&&(checkNodeS mE rF sk lW 32 34 10 i3))&&((((chkTr (unpackSw 0x2560e229712319301f1d40602d81642150a1) sl sF ah eN)&&(eN.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x8415530df6d92473cd8c68857c2803) qj sl ag eO))&&(eO.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x70480890ca10b14c) 798912 798723 ag cK)&&(checkNodeS mE rF sk lW mn 2373600024931 10 i4))&&(ax.all (fun a=>ag.contains a)))&&(ax.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw s7) om mD ae cG)&&(chkTr (unpackSw 0x6876d371f74164d50a5a25c44d02a12c31cf124052420) om om ag bj))&&(bj.all (fun a=>ae.contains a)))&&(checkNodeS mE rF sk lW 32 32 10 aZ)))&&(((((((ag.all (fun a=>a==mR||ax.contains a))&&(chkTr (unpackSw 0x68f6506d175270d60e3513cd0440c51012151d62572d82931944d75537e286389f) qA qQ ac bi))&&(chkTr (unpackSw 0x4543023c839a42048654c51e5a474c6046ca68a6487221832492a10c311f861) tj qA al bW))&&(bW.all (fun a=>ac.contains a)))&&((((checkNodeS mE rF sk lW 32 33 10 i5)&&(checkNodeS mE rF sk lW 32 32 10 i6))&&(chkTr (unpackSw 0x6956136d671775865420f18d2502912d21ce) AT tU ad bw))&&(chkTr (unpackSw 0x3953144173d64583531880027a061a) s3 s3 ad bI)))&&((((checkNodeS mE rF sk lW oF 0x8e49259618a2 10 i7)&&(ad.all (fun a=>a==lG||aC.contains a)))&&(oC.all (fun r=>[lG,lF,mt,l5].contains r)))&&(ob.all (fun r=>[mt,lF,l5].contains r))))&&((((ad.all (fun a=>a==lF||ax.contains a))&&(chkTr (unpackSw mO) vT mE ad bX))&&(bX.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x2d819661c7a200448a3101d4297215) tL sh ah cJ))))&&(((((((cJ.all (fun a=>ag.contains a))&&(checkNodeS lD np nq lv pp uD 11 i8))&&(chkTr (unpackSw s5) ti qn ad a3))&&(chkTr (unpackSw 0x61c1d41962d82972532157d47938d8897856815004496310) uh qB INP_ALL eC))&&((((chkTr (unpackSw r8) 13897077 sf INP_ALL bn)&&(checkNodeS Ev 873464145 29625380 lR nf 8788128 8 i9))&&(chkTr (unpackSw 0xe201f0a1060123164) 48330181440 sf INP_ALL bn))&&(checkNodeS sn 9664725337 55849520676 lt nf 9054370 9 ja)))&&((((chkTr (unpackSw l3) so sn ai eP)&&(eP.all (fun a=>ad.contains a)))&&(checkNodeS lD np nq lv lG 40290887842 11 jb))&&(aC.all (fun a=>ad.contains a))))&&((((aC.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x40839a3204543c258c51e4a45467096216c31a32450601230a101f1640df7a2) rc pt ay bH))&&(checkNodeS lD np nq lv 32 34 11 jc))&&(checkNodeS lD np nq lv 32 33 11 eQ))))&&(((((((checkNodeS lD np nq lv 32 35 11 c9)&&(checkNodeS lD np nq lv 32 33 11 jd))&&(aY.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x8a410641259828c71e82408639251820c69e) pS qz ai cO))&&((((cO.all (fun a=>af.contains a))&&(chkTr (unpackSw oq) oW pS ai cO))&&(cO.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x80c85879e8867d225519b2831cf49c5844d001d05164d) qQ oL ai eR)))&&((((eR.all (fun a=>ao.contains a))&&(chkTr (unpackSw vI) tL pB INP_ALL eS))&&(chkTr (unpackSw vR) sh pB INP_ALL eS))&&(checkNodeS lD np nq lv lG 40307931428 11 je)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma CX:X oX aC 9:=U _ (G (G (G pf))) (Z (H (G (G pf))) Ja)
lemma Jb:X AU aF 7:=U _ (F (G (G pf))) (Z (G (F (I o6))) xf)
lemma Jq:T mE aF 10 []:=N (I (G (G pf))) (E Jb J) (by decide +kernel)
lemma CU:X sl ah 6:=U _ (G (H (G pf))) (Z (H (H (G pf))) Cj)
lemma CV:X qj ag 6:=U _ (F (H (G pf))) (Z (I (H (G pf))) CU)
lemma z5:X 798912 ag 4:=U _ (G (F (G pf))) (Z (I (H (I pd))) wI)
lemma Jc:T mE ax 10 []:=N (H (F (G pf))) (E (Z (F (F (G pf))) CV) (E (Z (F (F (G pf))) wI) (E (Y 4023 xA) (E (Z (F (F (G pf))) z5) (E (Z (F (F (G pf))) xM) (E (Z (I (F (G pf))) zy) (E (Z (I (F (G pf))) ww) J))))))) (by decide +kernel)
lemma uL:X om ae 9:=U _ (G (I (G pf))) (Z (G (I (H pc))) Cm)
lemma wL:X om ag 9:=U _ (H (I (G pf))) (Z (F (I (G pf))) uL)
lemma Jd:T mE ag 10 nN:=N (I (I (G pf))) (E wL J) (by decide +kernel)
lemma Je:T mE ag 10 []:=B mR (G (G (H pf))) Jc Jd
lemma Jf:X mE ag 10:=subRefuteFrom_of_rootFree Je
lemma Jo:T mE ax 10 s9:=rootFree_of_subRefuteFrom _ (Z (F (F (G pf))) Jf)
lemma xQ:X qA ac 8:=U _ (H (G (H pf))) (Z (H (G (H o8))) xl)
lemma CW:X tj al 8:=U _ (F (G (H pf))) (Z (I (G (H pf))) xQ)
lemma Jm:T mE aQ 10 rG:=N (G (H (H pf))) (E (Z (G (F (H o8))) CW) J) (by decide +kernel)
lemma Jk:T mE aC 10 ob:=N (H (H (H pf))) (E CX J) (by decide +kernel)
lemma z7:X AT ad 4:=U _ (F (H (H pf))) (Z (F (G (I o4))) wj)
lemma Jj:X s3 ad 4:=U _ (I (H (H pf))) (Z (H (I (H o6))) xe)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jl:T mE ad 10 oC:=N (G (F (H pf))) (E ww (E zy (E (Y 4087 xA) (E z7 (E Jj (E (Y 4087 uo) (E (Y 4087 Bq) (E (Y 4087 wv) J)))))))) (expandR mE rF sk lW oF 7 (Rq mE rF i7 ad oC lW oF 0x8e49259618a2 10) Ji (all_first z6 (Fn mE rF sk lW oF 9) 24 Jh Jg))
lemma Jn:T mE ad 10 ob:=B lG (H (F (H pf))) Jk (rootFree_reqMono (F (F (H pf))) Jl)
lemma Jp:T mE ad 10 rG:=B mt (G (F (F o8))) Jm (rootFree_reqMono (I (F (H pf))) Jn)
lemma Jr:T mE ad 10 s9:=B lF (G (I (H pf))) Jo Jp
lemma Js:T mE ad 10 []:=B l5 (G (H (F o8))) Jq Jr
lemma xR:X mE ad 10:=subRefuteFrom_of_rootFree Js
lemma Ad:X vT ad 10:=U _ (H (I (H pf))) (Z (F (I (H pf))) xR)
lemma CY:X tL ah 9:=U _ (I (I (H pf))) (Z (G (G (F pf))) wJ)
lemma JX:T lD ah 11 []:=N (H (G (F pf))) (E CY (E xH J)) (by decide +kernel)
lemma xS:X ti ad 7:=U _ (F (G (F pf))) (Z (G (H (I o5))) uI)
lemma CZ:X uh INP_ALL 6:=U _ (I (G (F pf))) (Y 3635 Cz)
lemma C0:X 13897077 INP_ALL 6:=U _ (G (H (F pf))) (Y 2891 wD)
lemma C3:X Ev ad 8:=O (H (H (F pf))) (E xS (E (Y 4087 um) (E (Y 4087 CZ) (E (Y 4087 C0) J)))) (by decide +kernel)
lemma C1:X 48330181440 INP_ALL 6:=U _ (F (H (F pf))) (Y 2891 wD)
lemma C2:X sn ad 9:=O (I (H (F pf))) (E uG (E wK (E (Y 4087 C1) (E (Y 4087 wD) J)))) (by decide +kernel)
lemma C4:X so ai 9:=U _ (G (F (F pf))) (Z (H (F (F pf))) C2)
lemma JD:T lD aC 11 mj:=N (F (F (F pf))) (E (Y 2039 Cu) (E (Y 2039 wH) (E (Z (I (F (F pf))) C3) (E (Z (I (F (F pf))) C2) (E (Z (G (I (F pf))) C4) (E (Y 2039 um) J)))))) (by decide +kernel)
lemma Jt:X rc ay 8:=U _ (H (I (F pf))) (Z (H (I (F o5))) uH)
lemma JB:T lD ay 11 rS:=N (F (I (F pf))) (E Jt J) (by decide +kernel)
lemma Jz:T lD aH 11 qV:=N (I (I (F pf))) (E (Z (G (F (I o4))) xG) J) (by decide +kernel)
lemma Jx:T lD an 11 qD:=N (G (G (I pf))) (E wk J) (by decide +kernel)
lemma Jv:T lD aY 11 nt:=N (H (G (I pf))) (E (Z (F (G (I pf))) Co) J) (by decide +kernel)
lemma z8:X pS ai 6:=U _ (I (G (I pf))) (Z (G (H (I pf))) u3)
lemma C5:X oW ai 6:=U _ (H (H (I pf))) (Z (F (H (I pf))) z8)
lemma z9:X qQ ai 7:=U _ (I (H (I pf))) (Z (G (F (I pf))) BA)
lemma C6:X tL INP_ALL 8:=U _ (H (F (I pf))) (Y 3897 wH)
lemma Ju:X sh INP_ALL 8:=U _ (F (F (I pf))) (Y 3897 wH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jw:T lD ai 11 nY:=N (I (F (I pf))) (E z8 (E C5 (E z9 (E (Y 2047 C6) (E (Y 2047 Ju) (E (Y 2047 un) J)))))) (by decide +kernel)
abbrev Ae:List St:=(Rt pD 10000355648 js ap lX mn 2305937250467 10).flatMap (kidsL pD lX mn 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J5:(Rt pD 10000355648 js ap lX mn 2305937250467 10).all (fun s=>!isGoalW 10000355648 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J4:(Ae.take 15).all (Fn pD 10000355648 21632419328 lX mn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J3:(Ae.drop 15).all (Fn pD 10000355648 21632419328 lX mn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pg:((((((((((nY.all (fun r=>[mq,63,rR,mR,mi,lQ].contains r))&&(nt.all (fun r=>[mi,63,rR,mR,lQ].contains r)))&&(ai.all (fun a=>a==63||aH.contains a)))&&(ai.all (fun a=>a==rR||ay.contains a)))&&((((ai.all (fun a=>a==mR||aC.contains a))&&(checkNodeS lD np nq lv pp 2146 11 jf))&&(checkNodeS qE 10000269657 21632386564 lX 32 33 10 cP))&&(checkNodeS qE 10000269657 21632386564 lX 32 32 10 eT)))&&((((af.all (fun a=>a==mR||ap.contains a))&&(checkNodeS lD np nq lv 32 32 11 jg))&&(chkTr (unpackSw ng) sg mr ao bU))&&(checkNodeS lD np nq lv 32 33 11 jh)))&&((((checkNodeS lD np nq lv 32 34 11 eU)&&(chkTr (unpackSw r6) py lI aj bQ))&&(chkTr (unpackSw qb) tE py aj bQ))&&(bQ.all (fun a=>aj.contains a))))&&(((((((checkNodeS lD np nq lv 32 33 11 eT)&&(checkNodeS lD np nq lv nl 596781346 11 ji))&&(chkTr (unpackSw 0x3434013823054443c64c958750848b5ca54c66171f6a06237626e4) pC mu INP_ALL cN))&&(chkTr (unpackSw 0x7a018800241d31a3dc35939b45e494) m4 pC INP_ALL eV))&&((((chkTr (unpackSw rd) ov m4 INP_ALL jj)&&(chkTr (unpackSw px) qw rc INP_ALL dX))&&(chkTr (unpackSw vU) pQ tB INP_ALL d7))&&(chkTr (unpackSw p8) oV pQ INP_ALL jk)))&&((((chkTr (unpackSw qW) qz oJ INP_ALL bD)&&(checkNodeS lD np nq lv 0x20820820820820820820 0x259659658e38e38e38a2 11 jl))&&(mS.all (fun r=>[mR,63,rR,mq,lF,lQ,lV,lG].contains r)))&&(INP_ALL.all (fun a=>a==rR||aj.contains a))))&&((((mv.all (fun r=>[rR,63,mq,lF,lQ,lV,lG].contains r))&&(lL.all (fun r=>rm.contains r)))&&(checkNodeS tM 9663811648 34370521600 os 32 33 6 jm))&&(chkTr (unpackSw vU) 10918505 tM ad cQ))))&&(((((((cQ.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x55851459424c2082880d208e10f05115000d39140e6de69a71a8648208a0) 11451072 sf INP_ALL bn))&&(checkNodeS oc yg tZ lR nl 562960546 8 jn))&&(chkTr (unpackSw oI) qc oc ad eW))&&((((eW.all (fun a=>ad.contains a))&&(chkTr (unpackSw qI) vV qc ad eX))&&(eX.all (fun a=>ad.contains a)))&&(checkNodeS lw mT mU lr oY 0x9e79259658a3924 14 jo)))&&((((checkNodeS Ew 605028673 25430052 lw pp 2147 8 jp)&&(chkTr (unpackSw 0x5c35a65b7dd4de1d915645e7558d72d309039b81120d0e23dd6d186355725f02331161d7854971a341d88b) 11980845 Ew aF eY))&&(eY.all (fun a=>an.contains a)))&&(checkNodeS qc 1200457 10783268 lR 32 32 9 jq)))&&((((checkNodeS mh rH rI lX 32 32 10 jr)&&(checkNodeS Ex 268505152 157582848 qS 0 0 6 []))&&(chkTr (unpackSw qC) ow vV ad eZ))&&(eZ.all (fun a=>ad.contains a)))))&&(((((((checkNodeS pD 10000355648 21632419328 lX mn 2305937250467 10 js)&&(checkNodeS pD 10000355648 21632419328 lX 32 32 10 jt))&&(chkTr (unpackSw ng) mh pD ai e0))&&(e0.all (fun a=>af.contains a)))&&((((checkNodeS 698616425 536870985 161745440 qS 32 32 6 ju)&&(chkTr (unpackSw 0x64868910170729959389f40d1417592c75d38df44d6076ca) 698784320 Ex ag e1))&&(e1.all (fun a=>af.contains a)))&&(checkNodeS 13844532 1261584 12582948 rP 0 0 4 [])))&&((((chkTr (unpackSw 0x40f38d4c25835014855c654471b6992892071010818a181f) 9850917 13844532 ac e2)&&(e2.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x4473d339f3594015ca5224dc58474c6076ca6a464c7062c919f2622211e42831430a3063820) vW 9850917 ag e3))&&(e3.all (fun a=>ac.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Jy:T lD ai 11 nt:=B mq (F (I (F pd))) Jv (rootFree_reqMono (G (G (G pg))) Jw)
lemma JA:T lD ai 11 qD:=B mi (H (I (F pd))) Jx (rootFree_reqMono (H (G (G pg))) Jy)
lemma JC:T lD ai 11 qV:=B 63 (F (G (G pg))) Jz JA
lemma JE:T lD ai 11 rS:=B rR (I (G (G pg))) JB JC
lemma JV:T lD ai 11 mj:=B mR (G (H (G pg))) JD JE
lemma JT:T lD ag 11 lO:=N (H (H (G pg))) (E zd (E wJ J)) (by decide +kernel)
lemma JF:T qE ap 10 []:=N (F (H (G pg))) (E uH J) (by decide +kernel)
lemma JG:T qE af 10 nN:=N (I (H (G pg))) (E Cd J) (by decide +kernel)
lemma JH:T qE af 10 []:=B mR (G (F (G pg))) JF JG
lemma C7:X qE af 10:=subRefuteFrom_of_rootFree JH
lemma JR:T lD af 11 lE:=N (H (F (G pg))) (E C7 J) (by decide +kernel)
lemma C8:X sg ao 9:=U _ (F (F (G pg))) (Z (I (F (F pc))) xG)
lemma JP:T lD ao 11 lL:=N (I (F (G pg))) (E C8 J) (by decide +kernel)
lemma JN:T lD ak 11 nu:=N (G (I (G pg))) (E xp J) (by decide +kernel)
lemma C9:X py aj 9:=U _ (H (I (G pg))) (Z (F (F (F o8))) uJ)
lemma Aa:X tE aj 9:=U _ (F (I (G pg))) (Z (I (I (G pg))) C9)
lemma JL:T lD aj 11 nh:=N (G (G (H pg))) (E Aa J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JJ:T lD ad 11 mv:=N (H (G (H pg))) (E (Y 4087 wE) (E uG (E (Y 4087 zQ) (E wK (E xS J))))) (by decide +kernel)
lemma wM:X pC INP_ALL 8:=U _ (F (G (H pg))) (Y 2909 ut)
lemma wN:X m4 INP_ALL 8:=U _ (I (G (H pg))) (Y 3751 wM)
lemma xT:X ov INP_ALL 8:=U _ (G (H (H pg))) (Y 3699 wN)
lemma Db:X qw INP_ALL 7:=U _ (H (H (H pg))) (Y 2930 u4)
lemma Da:X pQ INP_ALL 5:=U _ (F (H (H pg))) (Y 2418 zj)
lemma Ab:X oV INP_ALL 5:=U _ (I (H (H pg))) (Y 2387 Da)
lemma JI:X qz INP_ALL 5:=U _ (G (F (H pg))) (Y 1702 yz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JK:T lD INP_ALL 11 mS:=N (H (F (H pg))) (E wN (E xT (E zI (E up (E uK (E u4 (E Db (E t7 (E z4 (E Ab (E JI (E yN (E un J))))))))))))) (by decide +kernel)
lemma JM:T lD INP_ALL 11 mv:=B mR (H (H (F pa))) JJ (rootFree_reqMono (F (F (H pg))) JK)
lemma JO:T lD INP_ALL 11 nh:=B rR (I (F (H pg))) JL (rootFree_reqMono (G (I (H pg))) JM)
lemma JQ:T lD INP_ALL 11 nu:=B 63 (F (G (F pa))) JN JO
lemma JS:T lD INP_ALL 11 lL:=B mq (H (G (G pb))) JP JQ
lemma JU:T lD INP_ALL 11 lE:=B lV (I (H (G pb))) JR (rootFree_reqMono (H (I (H pg))) JS)
lemma JW:T lD INP_ALL 11 lO:=B lF (I (G (H pd))) JT JU
lemma JY:T lD INP_ALL 11 mj:=B lG (F (F (F pd))) JV (rootFree_reqMono (H (F (F pe))) JW)
lemma JZ:T lD INP_ALL 11 []:=B lQ (H (H (G pb))) JX JY
lemma xV:X lD INP_ALL 11:=subRefuteFrom_of_rootFree JZ
lemma Dc:X tM ad 6:=O (F (I (H pg))) (E (Y 4087 B8) J) (by decide +kernel)
lemma Dd:X 10918505 ad 6:=U _ (I (I (H pg))) (Z (G (G (F pg))) Dc)
lemma De:X 11451072 INP_ALL 6:=U _ (H (G (F pg))) (Y 2891 wD)
lemma Df:X oc ad 8:=O (F (G (F pg))) (E (Y 4087 w6) (E (Y 4087 uo) (E Dd (E Bz (E (Y 4087 De) J))))) (by decide +kernel)
lemma Ac:X qc ad 8:=U _ (I (G (F pg))) (Z (G (H (F pg))) Df)
lemma Dg:X vV ad 8:=U _ (H (H (F pg))) (Z (F (H (F pg))) Ac)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:T lw aC 14 oh:=N (I (H (F pg))) (E xU (E CX (E (Z (I (F (F pf))) Ad) (E (Y 2039 xV) (E (Y 2039 xI) (E (Z (I (F (F pf))) Ac) (E (Z (I (F (F pf))) Dg) (E (Z (G (I (F pf))) C4) (E (Y 2039 ur) (E (Z (G (I (F pf))) C5) J)))))))))) (by decide +kernel)
lemma J0:X Ew an 8:=O (G (F (F pg))) (E (Z (G (I (G o3))) Ck) (E (Z (G (I (G o3))) uT) J)) (by decide +kernel)
lemma J1:X 11980845 aF 8:=U _ (H (F (F pg))) (Z (F (F (F pg))) J0)
lemma J2:X qc aF 9:=O (I (F (F pg))) (E J1 J) (by decide +kernel)
lemma Ku:T mh aF 10 []:=N (G (I (F pg))) (E J2 J) (by decide +kernel)
lemma Dh:X Ex af 6:=O (H (I (F pg))) J (by decide +kernel)
lemma Af:X ow ad 8:=U _ (F (I (F pg))) (Z (I (I (F pg))) Dg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J6:T pD ap 10 []:=N (G (G (I pg))) (E (Z (I (F (I pe))) u3) (E (Z (I (F (I pe))) xE) (E (Y 3063 zQ) (E (Y 3063 CT) (E (Y 3063 yM) (E (Z (I (F (I pe))) Dh) (E (Z (I (G (I pe))) Af) J))))))) (expandR pD 10000355648 21632419328 lX mn 7 (Rt pD 10000355648 js ap lX mn 2305937250467 10) J5 (all_first Ae (Fn pD 10000355648 21632419328 lX mn 9) 15 J4 J3))
lemma J7:T pD af 10 nN:=N (H (G (I pg))) (E wp J) (by decide +kernel)
lemma J8:T pD af 10 []:=B mR (G (F (G pg))) J6 J7
lemma Di:X pD af 10:=subRefuteFrom_of_rootFree J8
lemma Dj:X mh ai 10:=U _ (F (G (I pg))) (Z (I (G (I pg))) Di)
lemma Kr:T mh aC 10 s9:=rootFree_of_subRefuteFrom _ (Z (G (I (F pf))) Dj)
lemma Dk:X 698616425 ag 6:=O (G (H (I pg))) (E (Y 4031 wm) J) (by decide +kernel)
lemma Ke:X 698784320 ag 6:=U _ (H (H (I pg))) (Z (F (H (I pg))) Dh)
lemma J9:X 13844532 ac 4:=O (I (H (I pg))) J (by decide +kernel)
lemma Ka:X 9850917 ac 4:=U _ (G (F (I pg))) (Z (H (F (I pg))) J9)
lemma Kb:X vW ag 4:=U _ (F (F (I pg))) (Z (I (F (I pg))) Ka)
abbrev t8:List St:=(Rq mh rH jz ad lz lX oY 0x9a38e4924961861 10).flatMap (kidsL mh lX oY 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:(Rq mh rH jz ad lz lX oY 0x9a38e4924961861 10).all (fun s=>!isGoalW rH s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:(t8.take 9).all (Fn mh rH rI lX oY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:((t8.drop 9).take 5).all (Fn mh rH rI lX oY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:((t8.drop 14).take 9).all (Fn mh rH rI lX oY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:((t8.drop 23).take 22).all (Fn mh rH rI lX oY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:(t8.drop 45).all (Fn mh rH rI lX oY 9)=true:=by decide +kernel
abbrev Ai:List St:=(Rq m6 sp jH ad mz lv pG 0x249249238a28a1 11).flatMap (kidsL m6 lv pG 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KD:(Rq m6 sp jH ad mz lv pG 0x249249238a28a1 11).all (fun s=>!isGoalW sp s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KC:(Ai.take 8).all (Fn m6 sp sq lv pG 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KB:(Ai.drop 8).all (Fn m6 sp sq lv pG 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ph:((((((((((chkTr (unpackSw 0xe228c59812488671e41201f1cc4d80467e465e3521640a1) 170601 vW ag e4)&&(e4.all (fun a=>ag.contains a)))&&(checkNodeS oc yg tZ lR nf 9058529 8 jv))&&(chkTr (unpackSw oI) qc oc ag e5))&&((((e5.all (fun a=>ag.contains a))&&(checkNodeS mh rH rI lX mn 2235053258981 10 jw))&&(checkNodeS mh rH rI lX 32 32 10 e6))&&(chkTr (unpackSw s8) Ey 6657600 INP_ALL jx)))&&((((chkTr (unpackSw 0x41239259851871e69e28c20c1060868a4824) 698781696 Ey INP_ALL jy)&&(checkNodeS mh rH rI lX oY 0x9a38e4924961861 10 jz))&&(lz.all (fun r=>[lQ,lF,l5,lG].contains r)))&&(nD.all (fun r=>[lG,l5].contains r))))&&((((chkTr (unpackSw ng) pD mh ad e7)&&(e7.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x34b41d38531d4573e34ca59c5044a35d656264870868260b74a6e01c72012e325f06311f0860201620e4822) sK Ev ah e8))&&(e8.all (fun a=>ad.contains a))))&&(((((((chkTr (unpackSw 0x6d30d43d82558576413461c37c574d2cf8d168780b79d) sK sK ad e9)&&(e9.all (fun a=>ah.contains a)))&&(chkTr (unpackSw ta) 29451202560 sK ad fa))&&(fa.all (fun a=>ad.contains a)))&&((((checkNodeS qX 873680921 165969956 lB 32 32 9 jA)&&(checkNodeS qX 873680921 165969956 lB 32 32 9 jB))&&(chkTr (unpackSw 0x55851459324c2082870d208e10d04f1500116e46a071f661762623) 63366475835 qX INP_ALL jC))&&(checkNodeS m6 sp sq lv lG 38194518178 11 jD)))&&((((chkTr (unpackSw vL) nF pC INP_ALL eV)&&(checkNodeS m6 sp sq lv nl 596789410 11 jE))&&(checkNodeS m6 sp sq lv 32 33 11 jF))&&(chkTr (unpackSw 0x4543023da38842048655e50c5a460468a7222e418526220b1e02a308511f823) 54774411315 vQ al cM)))&&((((checkNodeS m6 sp sq lv 32 33 11 jG)&&(checkNodeS m6 sp sq lv pG 0x249249238a28a1 11 jH))&&(mz.all (fun r=>[mt,lF,lV,lG].contains r)))&&(nT.all (fun r=>[lG,lF,lV].contains r)))))&&(((((((l9.all (fun r=>rr.contains r))&&(checkNodeS lw mT mU lr nl 579750180 14 jI))&&(au.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8e35d714575d2cb451) 26850203200 tM ad cQ))&&((((checkNodeS ow 9664811328 21481424384 lR nf 9066722 9 jJ)&&(chkTr (unpackSw 0xc524b6dd5573e38510431c965b4d53617cf31f464) p6 ow ap fb))&&(fb.all (fun a=>au.contains a)))&&(checkNodeS tN 11811754203 17186465280 lt 32 32 10 jK)))&&((((chkTr (unpackSw 0x1d52142d81932972567e104f08e15200d1110d065b) uv 74898 ad cB)&&(checkNodeS sJ 302583808 157589504 os 0 0 6 []))&&(chkTr (unpackSw 0x5a65d1db4de7dc35909c6a322152482239f11d29c5868844011597412df5d28d044d00461c1a249f78a322250562) uh sJ ap fc))&&(fc.all (fun a=>aG.contains a))))&&((((checkNodeS qq 907760083 29633572 l6 pG 9730994233567459 11 jL)&&(checkNodeS qq 907760083 29633572 l6 32 32 11 jM))&&(checkNodeS so 10468982873 51705548320 lt pp 2210 9 jN))&&(checkNodeS 64356093691 12650545371 51705548320 lA 32 32 10 jO))))&&(((((((checkNodeS lw mT mU lr pG 0x259a38a38e4925 14 jP)&&(chkTr (unpackSw 0x2501cd18e2d220f2917df4d3659041) 13958696960 rb ac bh))&&(checkNodeS rW 9664811008 21481422848 lw qH 145633 8 jQ))&&(chkTr (unpackSw 0x8a112241f5a12a47208030843815222066820d63d32586d47860183074a418c6088d815844c74e7c2054348) 22554084693 rW ax fd))&&((((fd.all (fun a=>az.contains a))&&(checkNodeS lw mT mU lr mn 2585143163108 14 jR))&&(chkTr (unpackSw 0x6066016476401f61f1237230e26e20a16a1) tO qA al bR))&&(chkTr (unpackSw yf) s6 qA al bR)))&&((((chkTr (unpackSw 0x59a71442010288e28851469a38e0828202085dc7564621448d02ca4da36049931f) pU pX al ct)&&(chkTr (unpackSw 0xc25542486ce3da86071108651820c69239e82460d) 53687296050 nZ al bd))&&(chkTr (unpackSw 0x3943024203c845a81778584b8dd2161842dc0931595db) 24702091287 vr al fe))&&(fe.all (fun a=>ac.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Kc:X 170601 ag 4:=U _ (G (G (G ph))) (Z (H (G (G ph))) Kb)
lemma Kd:X oc ag 8:=O (F (G (G ph))) (E xL (E z5 (E Kc (E (Y 4031 uo) J)))) (by decide +kernel)
lemma Dl:X qc ag 8:=U _ (I (G (G ph))) (Z (G (H (G ph))) Kd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ag:X mh ag 10:=O (H (H (G ph))) (E xM (E (Y 4031 uq) (E CV (E Dk (E Ke (E Dl (E xk J))))))) (by decide +kernel)
lemma Kp:T mh ax 10 nD:=rootFree_of_subRefuteFrom _ (Z (F (F (G pf))) Ag)
lemma Kn:T mh au 10 pN:=N (F (H (G ph))) (E xO J) (by decide +kernel)
lemma Kf:X Ey INP_ALL 3:=U _ (I (H (G ph))) (Y 1614 zP)
lemma Km:X 698781696 INP_ALL 3:=U _ (G (F (G ph))) (Y 1628 Kf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:T mh ad 10 lz:=N (H (F (G ph))) (E (Y 4087 wE) (E Ac (E (Y 4087 ut) (E z7 (E (Y 4087 uX) (E (Y 4087 CC) (E (Y 4087 um) (E Dd (E (Y 4087 uq) (E (Y 4087 Km) J)))))))))) (expandR mh rH rI lX oY 7 (Rq mh rH jz ad lz lX oY 0x9a38e4924961861 10) Kl (all_first t8 (Fn mh rH rI lX oY 9) 9 Kk (all_next t8 (Fn mh rH rI lX oY 9) 9 5 Kj (all_next t8 (Fn mh rH rI lX oY 9) 14 9 Ki (all_next t8 (Fn mh rH rI lX oY 9) 23 22 Kh Kg)))))
lemma Kq:T mh ad 10 pN:=B lQ (F (G (F o8))) Kn (rootFree_reqMono (F (F (G ph))) Ko)
lemma Kt:T mh ad 10 nD:=B lF (G (I (H pf))) Kp Kq
lemma Kv:T mh ad 10 s9:=B lG (H (F (H pf))) Kr (rootFree_reqMono (I (F (G ph))) Kt)
lemma Kw:T mh ad 10 []:=B l5 (G (H (F o8))) Ku Kv
lemma Dm:X mh ad 10:=subRefuteFrom_of_rootFree Kw
lemma Aj:X pD ad 10:=U _ (G (I (G ph))) (Z (H (I (G ph))) Dm)
lemma Dn:X sK ah 8:=U _ (F (I (G ph))) (Z (I (I (G ph))) C3)
lemma Ah:X sK ad 8:=U _ (G (G (H ph))) (Z (H (G (H ph))) Dn)
lemma Dp:X 29451202560 ad 8:=U _ (F (G (H ph))) (Z (I (G (H ph))) Ah)
lemma Kx:T qX af 9 []:=N (G (H (H ph))) (E CJ J) (by decide +kernel)
lemma Ky:T qX INP_ALL 9 nd:=N (H (H (H ph))) (E ut J) (by decide +kernel)
lemma Kz:T qX INP_ALL 9 []:=B lV (I (H (G pb))) Kx Ky
lemma Do:X qX INP_ALL 9:=subRefuteFrom_of_rootFree Kz
lemma KA:X 63366475835 INP_ALL 9:=U _ (F (H (H ph))) (Y 3933 Do)
lemma KK:T m6 ax 11 []:=N (I (H (H ph))) (E (Z (I (F (G pf))) Dp) (E (Z (I (F (G pf))) Ah) (E (Y 4023 KA) (E (Y 4023 wG) (E (Y 4023 uq) (E (Z (F (F (G pf))) xF) J)))))) (by decide +kernel)
lemma xW:X nF INP_ALL 8:=U _ (G (F (H ph))) (Y 3751 wM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KI:T m6 ap 11 ml:=N (H (F (H ph))) (E (Y 3063 xW) (E (Y 3063 zA) (E (Y 3063 ur) (E (Y 3063 CM) (E (Z (I (F (I pe))) xE) J))))) (by decide +kernel)
lemma KG:T m6 aC 11 l9:=N (F (F (H ph))) (E xU J) (by decide +kernel)
lemma Dq:X 54774411315 al 9:=U _ (I (F (H ph))) (Z (G (H (H pe))) CL)
lemma KE:T m6 aQ 11 nT:=N (G (I (H ph))) (E (Z (G (F (H o8))) Dq) J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KF:T m6 ad 11 mz:=N (H (I (H ph))) (E (Y 4087 CN) (E (Y 4087 xW) (E Dp (E Ah (E ww (E (Y 4087 wG) (E (Y 4087 ur) (E (Y 4087 zY) (E (Y 4087 uq) J))))))))) (expandR m6 sp sq lv pG 8 (Rq m6 sp jH ad mz lv pG 0x249249238a28a1 11) KD (all_first Ai (Fn m6 sp sq lv pG 10) 8 KC KB))
lemma KH:T m6 ad 11 nT:=B mt (G (F (F o8))) KE (rootFree_reqMono (F (I (H ph))) KF)
lemma KJ:T m6 ad 11 l9:=B lG (H (F (H pf))) KG (rootFree_reqMono (I (I (H ph))) KH)
lemma KL:T m6 ad 11 ml:=B lV (F (H (F o8))) KI (rootFree_reqMono (G (G (F ph))) KJ)
lemma KM:T m6 ad 11 []:=B lF (G (I (H pf))) KK KL
lemma Ak:X m6 ad 11:=subRefuteFrom_of_rootFree KM
lemma Rz:T lw au 14 oe:=N (H (G (F ph))) (E (Z (F (F (G o5))) xH) (E (Z (F (G (F ph))) uJ) (E xO (E (Z (F (G (F ph))) Aj) (E (Z (F (G (F ph))) Ak) J))))) (by decide +kernel)
lemma KN:X 26850203200 ad 6:=U _ (I (G (F ph))) (Z (G (G (F pg))) Dc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:X ow au 9:=O (G (H (F ph))) (E (Z (F (F (G o5))) wi) (E (Y 3575 yC) (E (Y 3575 zP) (E (Z (F (G (F ph))) KN) J)))) (by decide +kernel)
lemma KO:X p6 ap 9:=U _ (H (H (F ph))) (Z (F (H (F ph))) Dr)
lemma KT:X tN ap 10:=O (I (H (F ph))) (E KO J) (by decide +kernel)
lemma Ds:X uv ad 4:=U _ (G (F (F ph))) (Z (F (H (G pa))) xj)
lemma KP:X sJ aG 6:=O (H (F (F ph))) J (by decide +kernel)
lemma Dt:X uh ap 6:=U _ (F (F (F ph))) (Z (I (F (F ph))) KP)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KQ:T qq ap 11 []:=N (G (I (F ph))) (E (Z (I (G (I pe))) xS) (E (Z (I (G (I pe))) uI) (E (Z (I (G (I pe))) BT) (E (Z (I (G (I pe))) Ds) (E (Z (I (G (I pe))) B0) (E (Z (I (G (I pe))) xd) (E (Y 3063 zr) (E Dt (E (Z (I (F (I pe))) wC) J))))))))) (by decide +kernel)
lemma KR:T qq ad 11 nd:=N (H (I (F ph))) (E xR J) (by decide +kernel)
lemma KS:T qq ad 11 []:=B lV (F (H (F o8))) KQ KR
lemma Dv:X qq ad 11:=subRefuteFrom_of_rootFree KS
lemma Du:X so ap 9:=O (F (I (F ph))) (E (Z (I (F (I pe))) u3) (E Dt J)) (by decide +kernel)
lemma KU:X 64356093691 ap 10:=O (I (I (F ph))) (E Du J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RA:T lw ap 14 oi:=N (G (G (I ph))) (E uH (E CS (E (Z (I (G (I pe))) uJ) (E (Z (I (F (I pe))) Di) (E KT (E (Z (I (G (I pe))) Dv) (E KU (E (Z (I (G (I pe))) uI) (E (Y 3063 wB) J))))))))) (by decide +kernel)
lemma KV:X 13958696960 ac 4:=U _ (H (G (I ph))) (Z (H (G (H o7))) xh)
lemma KW:X rW az 8:=O (F (G (I ph))) (E (Z (G (H (G o4))) wi) (E (Z (H (H (G o4))) y6) (E (Z (H (H (G o4))) KV) J))) (by decide +kernel)
lemma Dw:X 22554084693 ax 8:=U _ (I (G (I ph))) (Z (G (H (I ph))) KW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RB:T lw ax 14 og:=N (H (H (I ph))) (E (Z (F (F (G pf))) wJ) (E (Z (I (F (G pf))) Aj) (E (Z (F (F (G pf))) Ag) (E (Z (I (F (G pf))) Ak) (E (Z (F (F (G pf))) xF) (E (Z (F (F (G pf))) Dk) (E Dw J))))))) (by decide +kernel)
lemma K0:X tO al 8:=U _ (F (H (I ph))) (Z (G (I (G o9))) xr)
lemma K1:X s6 al 8:=U _ (I (H (I ph))) (Z (G (I (G o9))) xr)
lemma K2:X pU al 6:=U _ (G (F (I ph))) (Z (H (I (G o6))) yS)
lemma K3:X 53687296050 al 6:=U _ (H (F (I ph))) (Z (H (F (G o6))) u0)
lemma K4:X 24702091287 al 6:=U _ (F (F (I ph))) (Z (I (F (I ph))) BQ)
abbrev Al:List St:=(Rt qF 3223015443 jS al lB qJ 0x269a69249218a28a2 11).flatMap (kidsL qF lB qJ 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KZ:(Rt qF 3223015443 jS al lB qJ 0x269a69249218a28a2 11).all (fun s=>!isGoalW 3223015443 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KY:(Al.take 32).all (Fn qF 3223015443 55847428132 lB qJ 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KX:(Al.drop 32).all (Fn qF 3223015443 55847428132 lB qJ 10)=true:=by decide +kernel
abbrev wP:List St:=(Rq lw mT j0 ad nL lr 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14).flatMap (kidsL lw lr 0x820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:(Rq lw mT j0 ad nL lr 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:(wP.take 7).all (Fn lw mT mU lr 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:((wP.drop 7).take 2).all (Fn lw mT mU lr 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:(wP.drop 9).all (Fn lw mT mU lr 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pj:((((((((((chkTr (unpackSw 0x5543ce8600c22486da) 53687296000 vb al ff)&&(ff.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x546547d41587588d801530f60379b4a118912140f71588359b2890db3cf6e1855543249) sW tX al bN))&&(checkNodeS qF 3223015443 55847428132 lB qJ 0x269a69249218a28a2 11 jS))&&((((chkKill qF 11 14 aQ)&&(checkNodeS m7 sS sr lB 32 33 10 jT))&&(checkNodeS m7 sS sr lB 32 33 10 cp))&&(checkNodeS m7 sS sr lB 32 34 10 d1)))&&((((checkNodeS m7 sS sr lB 32 32 10 jU)&&(checkNodeS m7 sS sr lB nf 8804579 10 jV))&&(lN.all (fun r=>[lQ,lF,l5,lV].contains r)))&&(me.all (fun r=>sP.contains r))))&&((((checkNodeS oX Ez 25436196 mk nf 8534113 8 jW)&&(chkTr (unpackSw r5) rz ny INP_ALL fg))&&(checkNodeS oX Ez 25436196 mk qH 137378 8 jX))&&(chkTr (unpackSw vX) AU rz INP_ALL jY)))&&(((((((chkTr (unpackSw 0x41259871e28c1068a4) 664694784 qP INP_ALL ec)&&(checkNodeS oX Ez 25436196 mk oF 0x8618618a28a2 8 jZ))&&(chkTr (unpackSw rJ) p6 ow ad fh))&&(fh.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x20d1df2532c729918108e0600d415f11a02080f7cf8558cd89b78e39135b3d745941d31a5174d75d359c49c69975d) 20406153235 62415 INP_ALL eA)&&(checkNodeS lw mT mU lr 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14 j0))&&(chkTr (unpackSw 0x39b31d41a3dc45e35949759421b19a29925c2de1dd0051027a38a0) lU lU aE cR))&&(cR.all (fun a=>ar.contains a))))&&((((chkTr (unpackSw 0x34b40838730944c3ca4d75136457026816037466c47e381f) lU lU aV cS)&&(cS.all (fun a=>aE.contains a)))&&(chkKill lU 10 14 aV))&&(chkTr (unpackSw 0x64d60e7527116d068f1c77df0414ce48d5d259155050f34d) pC m4 cT bV)))&&((((chkKill pC 10 14 cT)&&(chkKill nF 10 14 az))&&(chkKill mo 12 14 aA))&&(chkTr (unpackSw 0x68f60e6d071174d6524945d420f1922502912ce1cd0021427a08e0) pE pE aB bB))))&&(((((((chkTr (unpackSw 0x5e3466527e44d81cc15944174d8df5d32c711d41d0dc3dc09b39b) ny ny aB aO)&&(checkNodeS mE rF sk lW nl 597321954 11 j1))&&(aB.all (fun a=>ag.contains a)))&&(chkKill mE 11 14 aB))&&((((chkKill qF 11 14 bo)&&(bo.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x40f38d4e05a151f4a35e456271b69928920706011f0a30211640e2) tO s6 ac cA))&&(chkTr (unpackSw s4) 224694 qA ac bW)))&&((((chkTr (unpackSw 0x6036465f7e34e21e116474d8d15d02cf01f79d49c19b1235842830e22550a1) ss tj ao fj)&&(fj.all (fun a=>al.contains a)))&&(checkNodeS lM n4 n5 lu 32 34 11 fk))&&(aM.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x35a1d431c6107a219600448a45e2d839b21541d297) 60129775160 rg ah cI)&&(chkTr (unpackSw 0x2d97478df1415d344d25c1da29d21b) sy sy ag b6))&&(checkNodeS nM tp tq lx nf 9312354 8 j2))&&(checkNodeS nM tp tq lx 32 32 8 j3))))&&(((((((checkNodeS EA 302059712 151037440 lw 32 32 6 j4)&&(chkTr (unpackSw 0x10671e28c5988a4412) 721599168 EA INP_ALL j5))&&(checkNodeS nM tp tq lx pp uD 8 j6))&&(chkTr (unpackSw 0x4443013c63823434055dc49955e51a4db59d2ca2088e2820) pY qA ak bW))&&((((chkTr (unpackSw wV) ui pY ak cU)&&(cU.all (fun a=>ak.contains a)))&&(checkNodeS nM tp tq lx 32 31 8 db))&&(chkTr (unpackSw vY) ux rx INP_ALL dx)))&&((((checkNodeS nM tp tq lx lG vF 8 j7)&&(oH.all (fun r=>[mi,nr,lF].contains r)))&&(chkTr (unpackSw mO) vZ nM INP_ALL j8))&&(chkTr (unpackSw px) 29444126400 vZ INP_ALL j9)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma K5:X 53687296000 al 4:=U _ (G (G (G pj))) (Z (H (G (G pj))) A5)
lemma K6:X sW al 4:=U _ (F (G (G pj))) (Z (G (I (G o7))) xg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:X qF al 11:=O (I (G (G pj))) (E K0 (E xm (E xr (E K1 (E Dq (E K2 (E K3 (E K4 (E K5 (E xg (E K6 J))))))))))) (expandR qF 3223015443 55847428132 lB qJ 8 (Rt qF 3223015443 jS al lB qJ 0x269a69249218a28a2 11) KZ (all_first Al (Fn qF 3223015443 55847428132 lB qJ 10) 32 KY KX))
lemma RC:T lw aQ 14 [63,rR,nr,mi,mq,lF,l5,lQ,lV,lG]:=killP (G (H (G pj))) (Z (G (F (H o8))) wO)
lemma Ld:T m7 ax 10 []:=N (H (H (G pj))) (E Dw J) (by decide +kernel)
lemma Lb:T m7 ap 10 ml:=N (F (H (G pj))) (E uY J) (by decide +kernel)
lemma K9:T m7 aF 10 l9:=N (I (H (G pj))) (E BS J) (by decide +kernel)
lemma K7:T m7 au 10 me:=N (G (F (G pj))) (E Dr J) (by decide +kernel)
lemma K8:T m7 ad 10 lN:=N (H (F (G pj))) (E uG (E wK (E Ds (E Af J)))) (by decide +kernel)
lemma La:T m7 ad 10 me:=B lQ (F (G (F o8))) K7 (rootFree_reqMono (F (F (G pj))) K8)
lemma Lc:T m7 ad 10 l9:=B l5 (G (H (F o8))) K9 (rootFree_reqMono (I (F (G pj))) La)
lemma Le:T m7 ad 10 ml:=B lV (F (H (F o8))) Lb (rootFree_reqMono (G (G (F ph))) Lc)
lemma Lf:T m7 ad 10 []:=B lF (G (I (H pf))) Ld Le
lemma Lq:X m7 ad 10:=subRefuteFrom_of_rootFree Lf
lemma Lj:T oX ad 8 []:=N (G (I (G pj))) (E (Y 4087 wv) (E (Y 4087 xy) (E z7 (E ww J)))) (by decide +kernel)
lemma u8:X rz INP_ALL 5:=U _ (H (I (G pj))) (Y 2261 wy)
lemma Lh:T oX ak 8 nN:=N (F (I (G pj))) (E (Y 4094 uo) (E (Y 4094 u8) (E w1 J))) (by decide +kernel)
lemma Dx:X AU INP_ALL 5:=U _ (I (I (G pj))) (Y 469 u8)
lemma Lg:X 664694784 INP_ALL 6:=U _ (G (G (H pj))) (Y 1500 BV)
lemma Li:T oX INP_ALL 8 [63,mR]:=N (H (G (H pj))) (E wy (E uo (E u8 (E Dx (E wv (E xv (E xy (E Lg J)))))))) (by decide +kernel)
lemma Lk:T oX INP_ALL 8 nN:=B 63 (F (G (F pa))) Lh Li
lemma Ll:T oX INP_ALL 8 []:=B mR (H (H (F pa))) Lj Lk
lemma Dy:X oX INP_ALL 8:=subRefuteFrom_of_rootFree Ll
lemma Lr:X p6 ad 8:=U _ (F (G (H pj))) (Z (I (G (H pj))) Af)
lemma Ls:X 20406153235 INP_ALL 6:=U _ (G (H (H pj))) (Y 967 xJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RD:T lw ad 14 nL:=N (H (H (H pj))) (E uJ (E Aj (E Lq (E (Y 4087 zZ) (E (Y 4087 xV) (E Ak (E wK (E xS (E uI (E (Y 4087 Dy) (E (Y 4087 wB) (E (Y 4087 wz) (E (Y 4087 xW) (E Df (E Lr (E Dm (E Ad (E (Y 4087 ur) (E (Y 4087 zY) (E (Y 4087 Ls) J)))))))))))))))))))) (expandR lw mT mU lr 0x820820820820820820820820820820 11 (Rq lw mT j0 ad nL lr 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14) Lp (all_first wP (Fn lw mT mU lr 0x820820820820820820820820820820 13) 7 Lo (all_next wP (Fn lw mT mU lr 0x820820820820820820820820820820 13) 7 2 Ln Lm)))
lemma Am:X lU aE 10:=U _ (F (H (H pj))) (Z (I (H (H pj))) zK)
lemma Dz:X lU aV 10:=U _ (G (F (H pj))) (Z (H (F (H pj))) Am)
lemma RE:T lw aV 14 [63,rR,mR,mi,mq,lF,mt,lQ,lV,lG]:=killP (F (F (H pj))) Dz
lemma Lt:X pC cT 10:=U _ (I (F (H pj))) (Z (F (I (F pe))) z3)
lemma RF:T lw cT 14 [63,rR,mR,mi,mq,lF,mt,l5,lQ,lV]:=killP (G (I (H pj))) Lt
lemma RG:T lw az 14 [63,rR,mR,mi,mq,lF,mt,l5,lV,lG]:=killP (H (I (H pj))) Bg
lemma RH:T lw aA 14 [63,rR,mR,mi,mq,lF,mt,l5,lQ,lG]:=killP (F (I (H pj))) (Z (G (F (F o5))) u6)
lemma Lu:X pE aB 7:=U _ (I (I (H pj))) (Z (I (H (G o2))) wg)
lemma Lv:X ny aB 7:=U _ (G (G (F pj))) (Z (I (G (F o3))) t6)
lemma Lw:X mE aB 11:=O (H (G (F pj))) (E (Z (G (F (I o7))) xQ) (E Lu (E (Z (F (G (F pj))) xM) (E (Z (F (G (F pj))) z5) (E Lv J))))) (by decide +kernel)
lemma RI:T lw aB 14 [63,rR,mR,mi,mq,mt,l5,lQ,lV,lG]:=killP (I (G (F pj))) Lw
lemma RJ:T lw bo 14 [63,rR,mR,mi,mq,lF,l5,lQ,lV,lG]:=killP (G (H (F pj))) (Z (H (H (F pj))) wO)
lemma Ml:X tO ac 8:=U _ (F (H (F pj))) (Z (H (G (F o9))) zo)
lemma DH:X 224694 ac 8:=U _ (I (H (F pj))) (Z (I (G (H pf))) xQ)
lemma An:X ss ao 8:=U _ (G (F (F pj))) (Z (H (F (F pj))) CW)
lemma LM:T lM aM 11 []:=N (F (F (F pj))) (E (Z (I (F (F pj))) An) J) (by decide +kernel)
lemma LJ:X 60129775160 ah 7:=U _ (G (I (F pj))) (Z (F (H (F pc))) xF)
lemma DA:X sy ag 4:=U _ (H (I (F pj))) (Z (F (F (H o3))) yl)
lemma LE:T nM ag 8 []:=N (F (I (F pj))) (E (Y 4031 CP) (E (Y 4031 wF) (E xL (E DA J)))) (by decide +kernel)
lemma LC:T nM ac 8 ml:=N (I (I (F pj))) (E yy J) (by decide +kernel)
lemma Lx:X EA INP_ALL 6:=O (G (G (I pj))) (E wx J) (by decide +kernel)
lemma wQ:X 721599168 INP_ALL 6:=U _ (H (G (I pj))) (Y 1750 Lx)
lemma LA:T nM ae 8 sM:=N (F (G (I pj))) (E wl (E (Y 4079 wQ) J)) (by decide +kernel)
lemma Ao:X pY ak 8:=U _ (I (G (I pj))) (Z (I (G (H pf))) xQ)
lemma xX:X ui ak 8:=U _ (G (H (I pj))) (Z (H (H (I pj))) Ao)
lemma Ly:T nM ak 8 oH:=N (F (H (I pj))) (E xX J) (by decide +kernel)
lemma xY:X ux INP_ALL 5:=U _ (I (H (I pj))) (Y 2701 w6)
lemma Lz:T nM INP_ALL 8 sT:=N (G (F (I pj))) (E wm (E xY (E wy (E xz (E wF (E wQ J)))))) (by decide +kernel)
lemma LB:T nM INP_ALL 8 oH:=B 63 (F (G (F pa))) Ly Lz
lemma LD:T nM INP_ALL 8 sM:=B mi (I (G (F pa))) LA (rootFree_reqMono (H (F (I pj))) LB)
lemma LF:T nM INP_ALL 8 ml:=B nr (G (G (F pa))) LC LD
lemma LG:T nM INP_ALL 8 []:=B lF (I (G (H pd))) LE LF
lemma uM:X nM INP_ALL 8:=subRefuteFrom_of_rootFree LG
lemma Ap:X vZ INP_ALL 8:=U _ (F (F (I pj))) (Y 2775 uM)
lemma xZ:X 29444126400 INP_ALL 8:=U _ (I (F (I pj))) (Y 2806 Ap)
abbrev Au:List St:=(Rq lM n4 ko INP_ALL mB lu 0x820820820820820820820820 0x9659659659249228a28a28a2 11).flatMap (kidsL lM lu 0x820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LW:(Rq lM n4 ko INP_ALL mB lu 0x820820820820820820820820 0x9659659659249228a28a28a2 11).all (fun s=>!isGoalW n4 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LV:(Au.take 18).all (Fn lM n4 n5 lu 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LU:(Au.drop 18).all (Fn lM n4 n5 lu 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk:((((((((((chkTr (unpackSw 0x49701d62318b30579159411a72028840288e04e64e36051609c6a220a3848105d61627502ca45c8c40d06d03e2) ou rj ah fl)&&(fl.all (fun a=>aq.contains a)))&&(checkNodeS v0 11039473792 17314129408 lw 0 0 6 []))&&(chkTr (unpackSw 0xc76cb5493cc8480411c76454c33467c110d28c71158f41288601918c61249b31e79e09b68f39881815e464) 241338 v0 INP_ALL ka))&&((((chkTr (unpackSw 0x5f0930c710d1591e22162902dc3193643983dc41245e49f4e05205625a45da61f6616a06e27217607e3824) 44711451200 241338 INP_ALL kb)&&(chkTr (unpackSw 0x2121cf24e2d129018d0a40610e016312201f8117d284f8d088e78d38e3503d14515184d85585d769e65e6de75d) 45097331328 oo INP_ALL dG))&&(checkNodeS lM n4 n5 lu pG 0x259219658a28e3 11 kc))&&(ah.all (fun a=>a==mq||aM.contains a))))&&((((chkTr (unpackSw rN) m4 nF ay cV)&&(cV.all (fun a=>aC.contains a)))&&(checkNodeS lM n4 n5 lu 32 33 11 fm))&&(chkTr (unpackSw vA) ss rZ ai bf)))&&((((chkTr (unpackSw oq) ui ss ai bf)&&(bf.all (fun a=>ai.contains a)))&&(checkNodeS lM n4 n5 lu pp 2210 11 kd))&&(chkTr (unpackSw 0x7928587de80c88660e6d468870249050a58401108b387) pA pA al da)))&&(((((((da.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x3dc4d33597df0411c764d41d45e39b) pA pA ag cW))&&(cW.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x25355f0c18476d93cd2975a319f49f1d44e02d85e4215521) oV pw ag a5))&&((((checkNodeS lM n4 n5 lu oF 0x9a49249228a1 11 ke)&&(chkTr (unpackSw 0x7c884a88b08680c22439269e518787) mD q1 af fn))&&(fn.all (fun a=>af.contains a)))&&(checkNodeS EB 839385299 29625376 lx pp pp 7 kf)))&&((((chkTr (unpackSw 0x3104c858b50948a5cc54761c1e02a32211a22e425f0047a2) v2 EB INP_ALL kg)&&(chkTr (unpackSw 0x7a018849400275268f6d060e71164d) 61203521145 v2 INP_ALL kh))&&(checkNodeS lM n4 n5 lu lG 38177229089 11 kk))&&(chkTr (unpackSw 0x68271474860e6e008611814c0120e40482182972d71912631d451748f5613924123df8248a4) mD om al bj)))&&((((checkNodeS lM n4 n5 lu pp uD 11 kl)&&(checkNodeS lM n4 n5 lu 32 34 11 db))&&(chkTr (unpackSw 0x5d7de1db35c4d90d185224f54d88628358108682422439269e51f00678c1a431261e4a48d8) ou mH ac bY))&&(checkNodeS lM n4 n5 lu 32 33 11 km))))&&(((((((chkTr (unpackSw 0x51820c08639269e824) ou mH INP_ALL eI)&&(chkTr (unpackSw 0x8e15004f0110d210d81a8dc7db79d85e8995085ca4c948b54c587) v3 pH INP_ALL c6))&&(chkTr (unpackSw qW) v4 v3 INP_ALL kn))&&(chkTr (unpackSw 0x2e419f2622211e02a316401f0e20a1060123) q3 pE INP_ALL cD))&&((((chkTr (unpackSw 0x1631240e206001f0a175d4515d72cb) q4 ny INP_ALL fg)&&(checkNodeS lM n4 n5 lu 0x820820820820820820820820 0x9659659659249228a28a28a2 11 ko))&&(mB.all (fun r=>[nr,63,mi,mq,lF,mt,lQ,lV,lG].contains r)))&&(l8.all (fun r=>[mi,63,mq,lF,mt,lQ,lV,lG].contains r))))&&((((mJ.all (fun r=>[mt,lF,lQ,lV,lG].contains r))&&(chkTr (unpackSw 0x45f3223e43a03614235d949c55e51a4db59d74760a6cc68864970b2e21a425f2211e02a31620240df0a0061123) r3 ol ao a2))&&(chkTr (unpackSw 0x8d280e78f7cd89085108200210420818828a75268d60e64f7116d0410514494596) v5 r3 ac fo))&&(fo.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x4123d28a48641d42151932982572d60540950131160d815771e6de) pU v5 ac fp)&&(fp.all (fun a=>ac.contains a)))&&(checkNodeS lw mT mU lr mn 2859954489701 14 kp))&&(chkTr (unpackSw 0x51459325c21a2991db2de19d0d008e10d04f15201182089f) lU lU aR cR))))&&(((((((chkKill lU 10 14 aR)&&(checkNodeS si 1410420753 21496070148 tm 32 32 9 cP))&&(chkTr (unpackSw 0x35340738d3014593df4d858c5194865de5646597096816037416e11cc2071852c52630410860e07e481f7a4) sR si ay fq))&&(fq.all (fun a=>ap.contains a)))&&((((chkTr (unpackSw vY) pC nF ay cV)&&(chkTr (unpackSw l3) sn so ay fr))&&(fr.all (fun a=>ap.contains a)))&&(chkTr (unpackSw l3) qq qq ai dc)))&&((((dc.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x21d2d71d118526375564f6036e14543023e04865640df) 224694 qn ai a3))&&(chkTr (unpackSw 0x58c70940810788b28a51e39a09980921c4541538cc2d604d7c81d00df84a787) om qR aj bT))&&(chkTr (unpackSw 0x8495470c86ca24c3cb79b49901a60c19e31d8d55cc1544578a159b1207092954217c34da64834380f509689) 50163878784 v4 INP_ALL kq)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma LK:X ou ah 9:=U _ (G (G (G pk))) (Z (H (G (G pk))) CH)
lemma LH:X v0 INP_ALL 6:=O (F (G (G pk))) J (by decide +kernel)
lemma LI:X 241338 INP_ALL 6:=U _ (I (G (G pk))) (Y 1718 LH)
lemma DB:X 44711451200 INP_ALL 6:=U _ (G (H (G pk))) (Y 3719 LI)
lemma LL:X 45097331328 INP_ALL 5:=U _ (H (H (G pk))) (Y 1827 yN)
lemma LN:T lM ah 11 [mq]:=N (F (H (G pk))) (E Cn (E LJ (E (Y 3583 uM) (E (Y 3583 xZ) (E (Y 3583 wm) (E (Y 3583 xY) (E LK (E (Y 3583 DB) (E (Y 3583 LL) J))))))))) (by decide +kernel)
lemma Mg:T lM ah 11 []:=B mq (I (H (G pk))) LM LN
lemma DC:X m4 ay 9:=U _ (G (F (G pk))) (Z (H (F (G pk))) xU)
lemma LO:T lM ay 11 mj:=N (F (F (G pk))) (E DC J) (by decide +kernel)
lemma Aq:X ss ai 8:=U _ (I (F (G pk))) (Z (H (H (H o6))) yV)
lemma Ar:X ui ai 8:=U _ (G (I (G pk))) (Z (H (I (G pk))) Aq)
lemma LP:T lM ai 11 AV:=N (F (I (G pk))) (E Aq (E Ar J)) (by decide +kernel)
lemma Me:T lM ai 11 mj:=B rR (I (G (G pg))) LO LP
lemma As:X pA al 9:=U _ (I (I (G pk))) (Z (G (G (H pk))) CR)
lemma DD:X pA ag 9:=U _ (H (G (H pk))) (Z (F (G (H pk))) As)
lemma LQ:X oV ag 6:=U _ (I (G (H pk))) (Z (I (F (G o6))) wq)
lemma Mc:T lM ag 11 lO:=N (G (H (H pk))) (E DD (E (Y 4031 Ap) (E (Y 4031 xZ) (E xK (E xL (E (Y 4031 CF) (E LQ (E DA J)))))))) (by decide +kernel)
lemma DF:X mD af 8:=U _ (H (H (H pk))) (Z (F (H (H pk))) zJ)
lemma DE:X EB INP_ALL 7:=O (I (H (H pk))) (E zt (E CZ J)) (by decide +kernel)
lemma At:X v2 INP_ALL 7:=U _ (G (F (H pk))) (Y 3291 DE)
lemma LR:X 61203521145 INP_ALL 7:=U _ (H (F (H pk))) (Y 3763 At)
lemma Ma:T lM af 11 lE:=N (F (F (H pk))) (E yZ (E u3 (E uU (E DF (E (Y 3071 LR) (E (Y 3071 At) J)))))) (by decide +kernel)
lemma LS:X mD al 9:=U _ (I (F (H pk))) (Z (F (I (G pf))) uL)
lemma L8:T lM al 11 lL:=N (G (I (H pk))) (E As (E LS J)) (by decide +kernel)
lemma L6:T lM ao 11 mJ:=N (F (F (F pj))) (E An J) (by decide +kernel)
lemma L4:T lM ak 11 mY:=N (H (I (H pk))) (E xX J) (by decide +kernel)
lemma L2:T lM ae 11 mW:=N (F (F (G pk))) (E CQ J) (by decide +kernel)
lemma LT:X ou ac 9:=U _ (F (I (H pk))) (Z (F (G (G o9))) zi)
lemma L0:T lM ac 11 l8:=N (I (I (H pk))) (E LT J) (by decide +kernel)
lemma LX:X ou INP_ALL 8:=U _ (G (G (F pk))) (Y 1973 zF)
lemma DG:X v3 INP_ALL 6:=U _ (H (G (F pk))) (Y 2397 xv)
lemma x8:X v4 INP_ALL 6:=U _ (F (G (F pk))) (Y 1703 DG)
lemma LY:X q3 INP_ALL 5:=U _ (I (G (F pk))) (Y 2262 xz)
lemma LZ:X q4 INP_ALL 5:=U _ (G (H (F pk))) (Y 2261 wy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L1:T lM INP_ALL 11 mB:=N (H (H (F pk))) (E wN (E LX (E xN (E wM (E uM (E Ap (E xZ (E DB (E DG (E x8 (E Ab (E yz (E LY (E LZ (E wx (E yG J)))))))))))))))) (expandR lM n4 n5 lu 0x820820820820820820820820 8 (Rq lM n4 ko INP_ALL mB lu 0x820820820820820820820820 0x9659659659249228a28a28a2 11) LW (all_first Au (Fn lM n4 n5 lu 0x820820820820820820820820 10) 18 LV LU))
lemma L3:T lM INP_ALL 11 l8:=B nr (G (G (F pa))) L0 (rootFree_reqMono (F (H (F pk))) L1)
lemma L5:T lM INP_ALL 11 mW:=B mi (I (G (F pa))) L2 (rootFree_reqMono (I (H (F pk))) L3)
lemma L7:T lM INP_ALL 11 mY:=B 63 (F (G (F pa))) L4 L5
lemma L9:T lM INP_ALL 11 mJ:=B mq (H (G (G pb))) L6 L7
lemma Mb:T lM INP_ALL 11 lL:=B mt (G (F (G pb))) L8 (rootFree_reqMono (G (F (F pk))) L9)
lemma Md:T lM INP_ALL 11 lE:=B lV (I (H (G pb))) Ma (rootFree_reqMono (H (I (H pg))) Mb)
lemma Mf:T lM INP_ALL 11 lO:=B lF (I (G (H pd))) Mc Md
lemma Mh:T lM INP_ALL 11 mj:=B lG (F (F (F pd))) Me (rootFree_reqMono (H (F (F pe))) Mf)
lemma Mi:T lM INP_ALL 11 []:=B lQ (H (H (G pb))) Mg Mh
lemma wR:X lM INP_ALL 11:=subRefuteFrom_of_rootFree Mi
lemma Mj:X r3 ao 6:=U _ (H (F (F pk))) (Z (H (F (F o3))) we)
lemma Mk:X v5 ac 6:=U _ (F (F (F pk))) (Z (I (F (F pk))) Mj)
lemma Mm:X pU ac 6:=U _ (G (I (F pk))) (Z (H (I (F pk))) Mk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RK:T lw ac 14 nJ:=N (F (I (F pk))) (E Ml (E DH (E Cl (E wu (E (Y 4091 wR) (E Mm (E uF J))))))) (by decide +kernel)
lemma Mn:X lU aR 10:=U _ (I (I (F pk))) (Z (I (H (H pj))) zK)
lemma RL:T lw aR 14 [63,nr,mR,mi,mq,lF,mt,lQ,lV,lG]:=killP (G (G (I pk))) Mn
lemma Mo:X si ap 9:=O (H (G (I pk))) (E uH J) (by decide +kernel)
lemma DI:X sR ay 9:=U _ (F (G (I pk))) (Z (I (G (I pk))) Mo)
lemma MH:X pC ay 9:=U _ (G (H (I pk))) (Z (H (F (G pk))) xU)
lemma MI:X sn ay 9:=U _ (H (H (I pk))) (Z (F (H (I pk))) Du)
lemma MJ:X qq ai 11:=U _ (I (H (I pk))) (Z (G (F (I pk))) Dv)
lemma Aw:X 224694 ai 7:=U _ (H (F (I pk))) (Z (G (H (I o5))) uI)
lemma DJ:X om aj 8:=U _ (F (F (I pk))) (Z (I (H (H pb))) wC)
lemma MK:X 50163878784 INP_ALL 6:=U _ (I (F (I pk))) (Y 1651 x8)
abbrev uN:List St:=(Rq lw mT kr ay n9 lr sj 0x9e79659a68a4924924 14).flatMap (kidsL lw lr sj 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MG:(Rq lw mT kr ay n9 lr sj 0x9e79659a68a4924924 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
abbrev uO:List St:=(uN.take 1).flatMap (kidsL lw lr sj 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:(uN.take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:(uO.take 2).all (Fn lw mT mU lr sj 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:((uO.drop 2).take 3).all (Fn lw mT mU lr sj 12)=true:=by decide +kernel
abbrev wS:List St:=((uO.drop 5).take 1).flatMap (kidsL lw lr sj 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mt:((uO.drop 5).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mr:(wS.take 2).all (Fn lw mT mU lr sj 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mq:((wS.drop 2).take 5).all (Fn lw mT mU lr sj 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:(wS.drop 7).all (Fn lw mT mU lr sj 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mv:((uO.drop 5).take 1).all (Fn lw mT mU lr sj 12)=true:=(expandR lw mT mU lr sj 9 ((uO.drop 5).take 1) Mt (all_first wS (Fn lw mT mU lr sj 11) 2 Mr (all_next wS (Fn lw mT mU lr sj 11) 2 5 Mq Mp)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mu:(uO.drop 6).all (Fn lw mT mU lr sj 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MF:(uN.take 1).all (Fn lw mT mU lr sj 13)=true:=(expandR lw mT mU lr sj 10 (uN.take 1) My (all_first uO (Fn lw mT mU lr sj 12) 2 Mx (all_next uO (Fn lw mT mU lr sj 12) 2 3 Mw (all_next uO (Fn lw mT mU lr sj 12) 5 1 Mv Mu))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ME:((uN.drop 1).take 3).all (Fn lw mT mU lr sj 13)=true:=by decide +kernel
abbrev Av:List St:=((uN.drop 4).take 1).flatMap (kidsL lw lr sj 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MB:((uN.drop 4).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MA:(Av.take 2).all (Fn lw mT mU lr sj 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:(Av.drop 2).all (Fn lw mT mU lr sj 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MD:((uN.drop 4).take 1).all (Fn lw mT mU lr sj 13)=true:=(expandR lw mT mU lr sj 10 ((uN.drop 4).take 1) MB (all_first Av (Fn lw mT mU lr sj 12) 2 MA Mz))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MC:(uN.drop 5).all (Fn lw mT mU lr sj 13)=true:=by decide +kernel
abbrev Ax:List St:=(Rq mh rH kv aj lz lX mn 2513186461793 10).flatMap (kidsL mh lX mn 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MU:(Rq mh rH kv aj lz lX mn 2513186461793 10).all (fun s=>!isGoalW rH s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MT:(Ax.take 29).all (Fn mh rH rI lX mn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MS:(Ax.drop 29).all (Fn mh rH rI lX mn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pl:((((((((((chkTr (unpackSw 0x29121d2d11d718526370f74f6556036e140e3954573543023e05d44865641200a11630640040e28a48e07a2) 771754926 pH INP_ALL c6)&&(checkNodeS lw mT mU lr sj 0x9e79659a68a4924924 14 kr))&&(ay.all (fun a=>ai.contains a)))&&(ay.all (fun a=>aj.contains a)))&&((((chkTr (unpackSw 0x600e212488628c41271e5980a10067a418c31261e498164) qT oK au cn)&&(chkTr (unpackSw rK) rC qT aN bk))&&(bk.all (fun a=>au.contains a)))&&(checkNodeS mh rH rI lX 32 33 10 cX)))&&((((chkTr (unpackSw 0x89c12241059628a70481909f38d51320768185e0e43d255824c6c67810197da05a) rC qw aR bK)&&(checkNodeS mr qp p4 lx 32 32 9 cX))&&(checkNodeS mh rH rI lX 32 32 10 eQ))&&(chkTr (unpackSw rK) sH qm INP_ALL c7)))&&((((chkTr (unpackSw 0x48800960b30c78a59a11b41e89c0553587d63868048d0) qg rA aj bP)&&(chkTr (unpackSw 0x28c2071c771268d75164f60e6d038e34d5985134d31060810418a481f7df) 145600 qg aj cY))&&(cY.all (fun a=>aj.contains a)))&&(checkNodeS oc yg tZ lR 32 35 8 ks)))&&(((((((aE.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x544da66011841228c59e72488615e5e401349961f0d655c6e209551b6a1) ux oJ ai ce))&&(checkNodeS oc yg tZ lR 32 33 8 kt))&&(checkNodeS oc yg tZ lR nf 8796323 8 ku))&&((((aj.all (fun a=>a==lG||ay.contains a))&&(aj.all (fun a=>a==lF||aE.contains a)))&&(chkTr (unpackSw oI) qc oc aj cZ))&&(cZ.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x28c71e4125981068a4) ue qg aj cY)&&(chkTr (unpackSw 0x54a50958b4c75c848c1cc2c704114134d44d6597597df8df) 845 q0 aj aL))&&(checkNodeS mh rH rI lX mn 2513186461793 10 kv))&&(aj.all (fun a=>a==l5||aR.contains a))))&&((((aj.all (fun a=>a==lQ||aN.contains a))&&(chkTr (unpackSw mO) 49085340480 mh aj cN))&&(cN.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x2031c22442c52861810a10600e216312401f8157d48568d789879345175d) qy qT aN bk))))&&(((((((chkTr (unpackSw 0x2211e02622e42a319f8157d48568d8897793) uB qT aN bk)&&(checkNodeS lw mT mU lr lG 40325490916 14 kw))&&(aN.all (fun a=>aj.contains a)))&&(chkKill mo 12 14 aJ))&&((((chkKill lU 10 14 aE)&&(chkTr (unpackSw 0x68f64d6d075271160e0411c74d37df) lU lU aT cS))&&(chkKill lU 10 14 aT))&&(chkTr (unpackSw 0xe02636e15643df05a1dd65b4de3597e111d70958c40701b18960348631b7a168f51215e752) 66572251070 qE aj fs)))&&((((fs.all (fun a=>af.contains a))&&(checkNodeS ly mM mN lt pp uD 10 kx))&&(checkNodeS ly mM mN lt 32 32 10 ky))&&(checkNodeS ly mM mN lt 32 33 10 cX)))&&((((chkTr (unpackSw 0x68860e6d472074250a4905a25c418f2a12c301212441f) om om al bj)&&(checkNodeS ly mM mN lt 32 32 10 aZ))&&(aT.all (fun a=>al.contains a)))&&(chkTr (unpackSw vH) EC qm INP_ALL c7))))&&(((((((checkNodeS ly mM mN lt oF 0x965861861862 10 kz)&&(ns.all (fun r=>[lQ,63,lF,mt,l5,lG].contains r)))&&(mX.all (fun r=>[lF,63,mt,l5,lG].contains r)))&&(aj.all (fun a=>a==mt||aT.contains a)))&&((((nI.all (fun r=>[mt,63,l5,lG].contains r))&&(oZ.all (fun r=>[l5,63,lG].contains r)))&&(rL.all (fun r=>[lG,63].contains r)))&&(aD.all (fun a=>ae.contains a))))&&((((checkNodeS ly mM mN lt 32 33 10 dd)&&(chkTr (unpackSw 0x15a1140e000808e7186e460c69289678a8104153095cc59354a4c8487509287) uE pW ah cr))&&(chkTr (unpackSw 0x4994da51b55c59d5de) pY uE ah ft))&&(ft.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ML:X 771754926 INP_ALL 6:=U _ (G (G (G pl))) (Y 2397 xv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RM:T lw ay 14 n9:=N (H (G (G pl))) (E DI (E DC (E (Z (F (G (G pl))) Bw) (E MH (E MI (E (Z (F (G (G pl))) MJ) (E (Z (F (G (G pl))) z9) (E (Z (F (G (G pl))) Aw) (E (Y 2045 C6) (E (Z (I (G (G pl))) DJ) (E (Y 2045 MK) (E (Y 2045 ML) J)))))))))))) (expandR lw mT mU lr sj 11 (Rq lw mT kr ay n9 lr sj 0x9e79659a68a4924924 14) MG (all_first uN (Fn lw mT mU lr sj 13) 1 MF (all_next uN (Fn lw mT mU lr sj 13) 1 3 ME (all_next uN (Fn lw mT mU lr sj 13) 4 1 MD MC))))
lemma x9:X qT au 8:=U _ (G (H (G pl))) (Z (G (I (G o5))) yK)
lemma DK:X rC aN 8:=U _ (H (H (G pl))) (Z (F (H (G pl))) x9)
lemma M1:T mh aN 10 []:=N (I (H (G pl))) (E DK J) (by decide +kernel)
lemma MZ:T mh ay 10 mj:=rootFree_of_subRefuteFrom _ (Z (F (G (G pl))) Dj)
lemma MX:T mh aE 10 lO:=rootFree_of_subRefuteFrom _ (Z (I (F (F o6))) Ag)
lemma DL:X rC aR 8:=U _ (G (F (G pl))) (Z (H (I (F o6))) yY)
lemma MM:X mr aR 9:=O (H (F (G pl))) (E DL J) (by decide +kernel)
lemma MV:T mh aR 10 lE:=N (F (F (G pl))) (E MM J) (by decide +kernel)
lemma Ay:X sH INP_ALL 8:=U _ (I (F (G pl))) (Y 2973 zw)
lemma DM:X qg aj 4:=U _ (G (I (G pl))) (Z (I (G (F o7))) y3)
lemma DN:X 145600 aj 4:=U _ (H (I (G pl))) (Z (F (I (G pl))) DM)
lemma MP:T oc aE 8 []:=N (I (I (G pl))) (E (Z (G (G (H pl))) DN) J) (by decide +kernel)
lemma DO:X ux ai 6:=U _ (H (G (H pl))) (Z (H (F (H o4))) uU)
lemma MN:T oc ay 8 ml:=N (F (G (H pl))) (E (Z (F (G (G pl))) DO) J) (by decide +kernel)
lemma MO:T oc aj 8 m0:=N (I (G (H pl))) (E DN (E (Y 4093 xY) (E (Y 4093 zO) (E (Y 4093 De) J)))) (by decide +kernel)
lemma MQ:T oc aj 8 ml:=B lG (G (H (H pl))) MN (rootFree_reqMono (I (F (F pd))) MO)
lemma MR:T oc aj 8 []:=B lF (H (H (H pl))) MP MQ
lemma DP:X oc aj 8:=subRefuteFrom_of_rootFree MR
lemma Az:X qc aj 8:=U _ (F (H (H pl))) (Z (I (H (H pl))) DP)
lemma DQ:X ue aj 4:=U _ (G (F (H pl))) (Z (F (I (G pl))) DM)
lemma DR:X 845 aj 4:=U _ (H (F (H pl))) (Z (G (F (G o3))) t5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MW:T mh aj 10 lz:=N (F (F (H pl))) (E (Y 4093 Ay) (E Az (E (Y 4093 wE) (E DQ (E DR (E (Y 4093 yA) (E (Y 4093 wm) J))))))) (expandR mh rH rI lX mn 7 (Rq mh rH kv aj lz lX mn 2513186461793 10) MU (all_first Ax (Fn mh rH rI lX mn 9) 29 MT MS))
lemma MY:T mh aj 10 lE:=B l5 (I (F (H pl))) MV (rootFree_reqMono (G (F (F pe))) MW)
lemma M0:T mh aj 10 lO:=B lF (H (H (H pl))) MX MY
lemma M3:T mh aj 10 mj:=B lG (G (H (H pl))) MZ (rootFree_reqMono (H (F (F pe))) M0)
lemma M4:T mh aj 10 []:=B lQ (G (I (H pl))) M1 M3
lemma AA:X mh aj 10:=subRefuteFrom_of_rootFree M4
lemma DS:X 49085340480 aj 10:=U _ (H (I (H pl))) (Z (F (I (H pl))) AA)
lemma M5:X qy aN 8:=U _ (I (I (H pl))) (Z (F (H (G pl))) x9)
lemma M6:X uB aN 8:=U _ (G (G (F pl))) (Z (F (H (G pl))) x9)
lemma RN:T lw aN 14 n8:=N (H (G (F pl))) (E (Z (F (G (F pl))) Aa) (E (Z (F (G (F pl))) DS) (E (Y 3581 wR) (E M5 (E (Z (F (G (F pl))) AA) (E M6 J)))))) (by decide +kernel)
lemma RO:T lw aJ 14 [63,nr,mR,mi,mq,lF,mt,l5,lQ,lG]:=killP (I (G (F pl))) (Z (H (H (F o7))) u6)
lemma RP:T lw aE 14 [63,nr,mR,mi,mq,mt,l5,lQ,lV,lG]:=killP (G (H (F pl))) Am
lemma M7:X lU aT 10:=U _ (H (H (F pl))) (Z (H (F (H pj))) Am)
lemma RQ:T lw aT 14 [63,nr,mR,mi,mq,lF,l5,lQ,lV,lG]:=killP (F (H (F pl))) M7
lemma N9:X 66572251070 aj 10:=U _ (I (H (F pl))) (Z (G (F (F pl))) C7)
lemma NS:T ly ak 10 []:=N (H (F (F pl))) (E xX (E Ao J)) (by decide +kernel)
lemma Nh:T ly ay 10 [63]:=N (F (F (F pl))) (E DI J) (by decide +kernel)
lemma Nf:T ly aR 10 rL:=N (I (F (F pl))) (E DL J) (by decide +kernel)
lemma AB:X om al 9:=U _ (G (I (F pl))) (Z (F (I (G pf))) uL)
lemma Nc:T ly aT 10 oZ:=N (H (I (F pl))) (E (Z (F (I (F pl))) AB) J) (by decide +kernel)
lemma Na:T ly aE 10 nI:=N (H (I (F pl))) (E (Z (I (F (F o6))) wL) J) (by decide +kernel)
lemma M8:T ly aN 10 mX:=N (I (F (F pl))) (E DK J) (by decide +kernel)
lemma ya:X EC INP_ALL 8:=U _ (I (I (F pl))) (Y 2973 zw)
lemma M9:T ly aj 10 ns:=N (G (G (I pl))) (E (Y 4093 t7) (E (Y 4093 Cw) (E (Y 4093 uM) (E (Y 4093 ya) (E (Y 4093 zC) (E DJ (E DR (E DQ J)))))))) (by decide +kernel)
lemma Nb:T ly aj 10 mX:=B lQ (G (I (H pl))) M8 (rootFree_reqMono (H (G (I pl))) M9)
lemma Nd:T ly aj 10 nI:=B lF (H (H (H pl))) Na (rootFree_reqMono (F (G (I pl))) Nb)
lemma Ng:T ly aj 10 oZ:=B mt (I (G (I pl))) Nc (rootFree_reqMono (G (H (I pl))) Nd)
lemma Ni:T ly aj 10 rL:=B l5 (I (F (H pl))) Nf (rootFree_reqMono (H (H (I pl))) Ng)
lemma NQ:T ly aj 10 [63]:=B lG (G (H (H pl))) Nh (rootFree_reqMono (F (H (I pl))) Ni)
lemma Nq:T ly aD 10 tr:=N (H (I (F pl))) (E (Z (I (H (I pl))) uL) J) (by decide +kernel)
lemma No:T ly ar 10 qG:=N (H (I (F pl))) (E (Z (I (I (F pb))) uL) J) (by decide +kernel)
lemma Nm:T ly aS 10 oD:=N (G (F (I pl))) (E (Z (H (H (I pb))) u2) J) (by decide +kernel)
lemma Nj:X uE ah 7:=U _ (H (F (I pl))) (Z (F (H (I o5))) yQ)
lemma yb:X pY ah 7:=U _ (F (F (I pl))) (Z (I (F (I pl))) Nj)
abbrev tQ:List St:=(Rq lw mT kE aj nE lr 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N8:(Rq lw mT kE aj nE lr 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
abbrev AC:List St:=(tQ.take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NX:(tQ.take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NW:(AC.take 7).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NV:(AC.drop 7).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N7:(tQ.take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820 10 (tQ.take 1) NX (all_first AC (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12) 7 NW NV))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N6:((tQ.drop 1).take 2).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AD:List St:=((tQ.drop 3).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N0:((tQ.drop 3).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NZ:(AD.take 10).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NY:(AD.drop 10).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N5:((tQ.drop 3).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820 10 ((tQ.drop 3).take 1) N0 (all_first AD (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 12) 10 NZ NY))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N4:((tQ.drop 4).take 7).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N3:((tQ.drop 11).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N2:((tQ.drop 12).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N1:(tQ.drop 13).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pm:((((((((((checkNodeS ly mM mN lt nf 9058403 10 kA)&&(nU.all (fun r=>[lQ,63,rR,lF,mt,l5].contains r)))&&(ni.all (fun r=>[l5,63,rR,lF,mt].contains r)))&&(oD.all (fun r=>[mt,63,rR,lF].contains r)))&&((((qG.all (fun r=>[lF,63,rR].contains r))&&(checkNodeS ly mM mN lt nf 9058403 10 kB))&&(chkTr (unpackSw 0x4f64d7d24d11d014344f7418c35c52c401b79b49d19c10941071c88458b28a0e13cf6db843561243095809) om pA ac cW))&&(nc.all (fun r=>[lQ,63,rR,mi,lF,mt,l5].contains r))))&&((((mP.all (fun r=>[l5,63,rR,mi,lF,mt].contains r))&&(nj.all (fun r=>[lF,63,rR,mi,mt].contains r)))&&(ac.all (fun a=>a==mt||bo.contains a)))&&(oE.all (fun r=>[mt,63,rR,mi].contains r))))&&((((checkNodeS ly mM mN lt 32 33 10 db)&&(checkNodeS ly mM mN lt nf 9054306 10 kC))&&(checkNodeS ly mM mN lt oY 0x8619249228618a3 10 kD))&&(mK.all (fun r=>[lQ,63,rR,nr,mi,lF,mt,l5,lG].contains r))))&&(((((((mm.all (fun r=>[lF,63,rR,nr,mi,mt,l5,lG].contains r))&&(mC.all (fun r=>[mt,63,rR,nr,mi,l5,lG].contains r)))&&(mV.all (fun r=>[l5,63,rR,nr,mi,lG].contains r)))&&(nB.all (fun r=>[lG,63,rR,nr,mi].contains r)))&&((((o0.all (fun r=>[nr,63,rR,mi].contains r))&&(nH.all (fun r=>[mi,63,rR].contains r)))&&(tr.all (fun r=>[rR,63].contains r)))&&(chkTr (unpackSw 0x4515d775d2cb16301f0e20a1060124) 33806219200 ly INP_ALL fu)))&&((((chkTr (unpackSw ta) ow qc aj fv)&&(fv.all (fun a=>aj.contains a)))&&(chkTr (unpackSw mO) v6 oc aj cZ))&&(chkTr (unpackSw px) p6 v6 aj fw)))&&((((fw.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x4483073ca38934c40b5cc48754a5094c858b75a2c81428e0) 570566784 qh aj bF))&&(chkTr (unpackSw 0x54b50958a4c75c848c1cc2c70c50411413d134d44d6dd6597598637df8df) 1365 q0 aj aL))&&(chkTr (unpackSw 0x54b50958a4c85cc4870c53d16dd863) 1430 q0 aj aL))))&&(((((((checkNodeS lw mT mU lr 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14 kE)&&(chkTr (unpackSw 0x38d4504e05a351f4a15e25646427056816037446c62072ca) ED tF c0 fx))&&(fx.all (fun a=>aD.contains a)))&&(chkKill ED 10 14 c0))&&((((chkKill mu 10 14 aH)&&(chkTr (unpackSw 0x8dc81d85e79b8997da2d62172581952931d45134971500910d200f10d04e69961d38d311) oO m4 aM bV))&&(chkTr (unpackSw 0x8c68037c2885781844) mu oO aX fy))&&(fy.all (fun a=>aM.contains a))))&&((((chkKill mu 10 14 aX)&&(chkKill mo 12 14 aI))&&(chkTr (unpackSw 0xdc6d011d71118849401a7a060e3021c94d505b7e164f34315e752) lU lU c1 fz))&&(fz.all (fun a=>aV.contains a))))&&((((chkKill lU 10 14 c1)&&(chkKill qF 11 14 bg))&&(bg.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x6816036c670574464251355820724c38d3d281f864) uj qQ ak bi))))&&(((((((chkTr (unpackSw vX) uE pY ak cU)&&(chkTr (unpackSw 0x64860b74c7076ca6897a3005497311) qs tn ak fA))&&(fA.all (fun a=>ak.contains a)))&&(checkNodeS lw mT mU lr qJ 0x299e7924925965965 14 kF))&&((((chkTr (unpackSw 0x34d41938130745f3d34d959d50548b5e355d64b71c68460a7621c72022e00411041617df8a2) ov mu aU bA)&&(chkKill ov 10 14 aU))&&(chkKill oO 10 14 aY))&&(chkKill oO 10 14 aM)))&&((((chkKill mo 12 14 aw)&&(chkTr (unpackSw 0x40839431a4603c24e058c51849e5e454670769e75f6c120c2e32450601230a401f1610e48e2) su mD a6 ca))&&(chkKill su 10 14 a6))&&(chkKill qF 11 14 aW)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Nk:T ly aG 10 ni:=N (G (G (G pm))) (E (Z (F (F (I pb))) wl) (E (Y 3567 ya) (E (Y 3567 wQ) (E (Z (I (F (I pb))) yb) J)))) (by decide +kernel)
lemma Nl:T ly ae 10 nU:=N (H (I (F pl))) (E uL J) (by decide +kernel)
lemma Nn:T ly ae 10 ni:=B lQ (G (H (G pc))) Nk (rootFree_reqMono (H (G (G pm))) Nl)
lemma Np:T ly ae 10 oD:=B l5 (F (H (G pc))) Nm (rootFree_reqMono (F (G (G pm))) Nn)
lemma Nr:T ly ae 10 qG:=B mt (G (F (H pc))) No (rootFree_reqMono (I (G (G pm))) Np)
lemma NO:T ly ae 10 tr:=B lF (I (G (G pc))) Nq (rootFree_reqMono (G (H (G pm))) Nr)
lemma Nz:T ly bo 10 nH:=N (H (I (F pl))) (E (Z (H (H (F pj))) AB) J) (by decide +kernel)
lemma Nx:T ly aB 10 oE:=N (H (I (F pl))) (E (Z (F (G (F pj))) wL) J) (by decide +kernel)
lemma Nv:T ly aV 10 nj:=N (G (F (I pl))) (E (Z (I (F (F o7))) u2) J) (by decide +kernel)
lemma Nt:T ly az 10 mP:=N (H (H (G pm))) (E (Z (H (H (G o4))) Bm) (E (Y 3579 Ay) (E (Y 3579 wQ) (E (Z (G (H (G o4))) yb) J)))) (by decide +kernel)
lemma Ns:X om ac 9:=U _ (F (H (G pm))) (Z (F (G (H pk))) As)
lemma Nu:T ly ac 10 nc:=N (H (I (F pl))) (E Ns J) (by decide +kernel)
lemma Nw:T ly ac 10 mP:=B lQ (H (H (G o8))) Nt (rootFree_reqMono (I (H (G pm))) Nu)
lemma Ny:T ly ac 10 nj:=B l5 (I (H (G o8))) Nv (rootFree_reqMono (G (F (G pm))) Nw)
lemma NA:T ly ac 10 oE:=B lF (G (H (G o8))) Nx (rootFree_reqMono (H (F (G pm))) Ny)
lemma NL:T ly ac 10 nH:=B mt (F (F (G pm))) Nz (rootFree_reqMono (I (F (G pm))) NA)
lemma NJ:T ly ai 10 o0:=N (G (I (G pm))) (E Ar J) (by decide +kernel)
lemma NH:T ly aq 10 nB:=N (G (F (I pl))) (E u2 J) (by decide +kernel)
lemma NF:T ly al 10 mV:=N (H (I (F pl))) (E AB J) (by decide +kernel)
lemma ND:T ly ag 10 mC:=N (H (I (F pl))) (E wL J) (by decide +kernel)
lemma NB:T ly ah 10 mm:=N (H (I (G pm))) (E (Y 3583 wt) (E (Y 3583 uM) (E (Y 3583 t7) (E yb J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NC:T ly INP_ALL 10 mK:=N (F (I (G pm))) (E wQ (E wt (E uM (E zC (E t7 (E xz (E u8 (E Da (E ya (E Ay J)))))))))) (by decide +kernel)
lemma NE:T ly INP_ALL 10 mm:=B lQ (H (H (G pb))) NB (rootFree_reqMono (I (I (G pm))) NC)
lemma NG:T ly INP_ALL 10 mC:=B lF (I (G (H pd))) ND (rootFree_reqMono (G (G (H pm))) NE)
lemma NI:T ly INP_ALL 10 mV:=B mt (G (F (G pb))) NF (rootFree_reqMono (H (G (H pm))) NG)
lemma NK:T ly INP_ALL 10 nB:=B l5 (F (H (G pb))) NH (rootFree_reqMono (F (G (H pm))) NI)
lemma NN:T ly INP_ALL 10 o0:=B lG (F (F (F pd))) NJ (rootFree_reqMono (I (G (H pm))) NK)
lemma NP:T ly INP_ALL 10 nH:=B nr (G (G (F pa))) NL (rootFree_reqMono (G (H (H pm))) NN)
lemma NR:T ly INP_ALL 10 tr:=B mi (I (G (F pa))) NO (rootFree_reqMono (H (H (H pm))) NP)
lemma NT:T ly INP_ALL 10 [63]:=B rR (I (F (H pg))) NQ (rootFree_reqMono (F (H (H pm))) NR)
lemma NU:T ly INP_ALL 10 []:=B 63 (F (G (F pa))) NS NT
lemma wT:X ly INP_ALL 10:=subRefuteFrom_of_rootFree NU
lemma DU:X 33806219200 INP_ALL 10:=U _ (I (H (H pm))) (Y 3031 wT)
lemma Oa:X ow aj 8:=U _ (G (F (H pm))) (Z (H (F (H pm))) Az)
lemma DT:X v6 aj 8:=U _ (F (F (H pm))) (Z (I (H (H pl))) DP)
lemma Ob:X p6 aj 8:=U _ (I (F (H pm))) (Z (G (I (H pm))) DT)
lemma Oc:X 570566784 aj 4:=U _ (H (I (H pm))) (Z (F (F (I o2))) yJ)
lemma Od:X 1365 aj 4:=U _ (F (I (H pm))) (Z (G (F (G o3))) t5)
lemma Oe:X 1430 aj 4:=U _ (I (I (H pm))) (Z (G (F (G o3))) t5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RR:T lw aj 14 nE:=N (G (G (F pm))) (E xi (E Aa (E N9 (E (Y 4093 wT) (E (Y 4093 DU) (E DS (E (Y 4093 wR) (E uV (E (Y 4093 zf) (E (Y 4093 B5) (E (Y 4093 wN) (E (Y 4093 wM) (E Az (E (Y 4093 xB) (E Oa (E Ob (E DT (E AA (E (Y 4093 At) (E (Y 4093 zT) (E (Y 4093 wF) (E (Y 4093 x8) (E Oc (E xj (E Od (E Oe (E (Y 4093 xc) (E (Y 4093 yA) (E (Y 4093 xY) J))))))))))))))))))))))))))))) (expandR lw mT mU lr 0x20820820820820820820820820820820820820820820 11 (Rq lw mT kE aj nE lr 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14) N8 (all_first tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 1 N7 (all_next tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 1 2 N6 (all_next tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 3 1 N5 (all_next tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 4 7 N4 (all_next tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 11 1 N3 (all_next tQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820 13) 12 1 N2 N1)))))))
lemma Of:X ED c0 10:=U _ (H (G (F pm))) (Z (F (G (F pm))) Cg)
lemma RS:T lw c0 14 [rR,nr,mR,mi,mq,lF,mt,lQ,lV,lG]:=killP (I (G (F pm))) Of
lemma RT:T lw aH 14 [rR,nr,mR,mi,mq,lF,mt,l5,lQ,lV]:=killP (G (H (F pm))) w3
lemma DV:X oO aM 10:=U _ (H (H (F pm))) (Z (F (I (F pe))) z3)
lemma Og:X mu aX 10:=U _ (F (H (F pm))) (Z (I (H (F pm))) DV)
lemma RU:T lw aX 14 [rR,nr,mR,mi,mq,lF,mt,l5,lV,lG]:=killP (G (F (F pm))) Og
lemma RV:T lw aI 14 [rR,nr,mR,mi,mq,lF,mt,l5,lQ,lG]:=killP (H (F (F pm))) (Z (F (G (I o6))) u6)
lemma Oh:X lU c1 10:=U _ (F (F (F pm))) (Z (I (F (F pm))) Dz)
lemma RW:T lw c1 14 [rR,nr,mR,mi,mq,mt,l5,lQ,lV,lG]:=killP (G (I (F pm))) Oh
lemma RX:T lw bg 14 [rR,nr,mR,mi,mq,lF,l5,lQ,lV,lG]:=killP (H (I (F pm))) (Z (F (I (F pm))) wO)
lemma Oi:X uj ak 8:=U _ (I (I (F pm))) (Z (H (G (H o8))) xl)
lemma Oj:X uE ak 8:=U _ (G (G (I pm))) (Z (H (H (I pj))) Ao)
lemma Ok:X qs ak 9:=U _ (H (G (I pm))) (Z (F (G (I pm))) zW)
lemma RY:T lw ak 14 nC:=N (I (G (I pm))) (E xX (E Oi (E Oj (E zp (E xp (E xG (E Ok (E zW (E w2 (E AZ (E B2 J))))))))))) (by decide +kernel)
lemma Ol:X ov aU 10:=U _ (G (H (I pm))) (Z (I (F (I o4))) w3)
lemma RZ:T lw aU 14 [63,rR,nr,mR,mi,lF,mt,lQ,lV,lG]:=killP (H (H (I pm))) Ol
lemma R0:T lw aY 14 [63,rR,nr,mR,mi,lF,mt,l5,lQ,lV]:=killP (F (H (I pm))) Cq
lemma R1:T lw aM 14 [63,rR,nr,mR,mi,lF,mt,l5,lV,lG]:=killP (I (H (I pm))) DV
lemma R2:T lw aw 14 [63,rR,nr,mR,mi,lF,mt,l5,lQ,lG]:=killP (G (F (I pm))) (Z (F (G (G o6))) u6)
lemma Om:X su a6 10:=U _ (H (F (I pm))) (Z (G (F (I o3))) yq)
lemma R3:T lw a6 14 [63,rR,nr,mR,mi,mt,l5,lQ,lV,lG]:=killP (F (F (I pm))) Om
lemma R4:T lw aW 14 [63,rR,nr,mR,mi,lF,l5,lQ,lV,lG]:=killP (I (F (I pm))) (Z (H (G (H o9))) wO)
abbrev AF:List St:=(Rq lS oR k5 INP_ALL my lJ pG 0x259658e28a2861 11).flatMap (kidsL lS lJ pG 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O4:(Rq lS oR k5 INP_ALL my lJ pG 0x259658e28a2861 11).all (fun s=>!isGoalW oR s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O3:(AF.take 24).all (Fn lS oR ox lJ pG 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O2:(AF.drop 24).all (Fn lS oR ox lJ pG 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pn:((((((((((chkTr (unpackSw 0x4c858b5094875cc54a0601230a101f1640e2) q6 qm ao cm)&&(chkTr (unpackSw 0x64d60e7527116d068f1c77df0414d3) tP q6 ao fB))&&(fB.all (fun a=>ao.contains a)))&&(checkNodeS v7 1785882 14721060 0xffffffffffffff nl 596789408 9 kG))&&((((chkTr (unpackSw 0x4c858b5094875cc54a64870b68960774c6ca) 257982 v7 ac c2)&&(c2.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x38d4123d25014835865455c44c220728c24c1040c681f8a486469971e6de) 162279 sZ ac fC))&&(fC.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x5264d7d14d01cf7418c55c42c379d49c19b5a22a1255) tX pP ac bq)&&(chkTr (unpackSw 0x38d5014835855445c64c22031812852442c61c208181f699) 28679 s3 ac bI))&&(chkTr (unpackSw 0x38d4c858b5074895cc54a64870b68960774c6ca20708181f) 79040 sU ac a1))&&(checkNodeS 228855 217555 11300 0x3ffffffffffff mn 2513169422432 9 kH)))&&((((checkNodeS tS 217563 44580 0x1fffffffffffffffffff pp pp 10 kI)&&(chkTr (unpackSw 0x35940738145f3d34da5885024995e055a65e70c68661f7646e01cc2052e32630461610e18e2) 22906492245 tS ag fD))&&(fD.all (fun a=>ac.contains a)))&&(checkNodeS lS oR ox lJ 32 32 11 kJ)))&&(((((((checkNodeS mQ rQ rn lW 32 34 10 kK)&&(chkTr (unpackSw 0x2081cb2870a00630e216411f02180e7d18508d288d78f3943573d645841331569a65d719) AW sQ aA bM))&&(checkNodeS mQ rQ rn lW 32 34 10 fE))&&(checkNodeS mQ rQ rn lW 32 33 10 cP))&&((((chkTr (unpackSw 0x21a1c22602d428218e0990410df15310e00d81c7df8d689f79039b3593dc45541a31b51d4d955c5d759b49a69e719) pt qT aw bk)&&(chkTr (unpackSw 0x1cb2870a10630e216411f0207df89f3953573d64584133144d359365d719) AW sQ aI bM))&&(checkNodeS mQ rQ rn lW nf 8792162 10 kL))&&(nv.all (fun r=>[mq,nr,mR,mi].contains r))))&&((((oU.all (fun r=>[mR,nr,mi].contains r))&&(checkNodeS lS oR ox lJ pp 2081 11 kM))&&(chkTr (unpackSw 0x34340939b31b4553e14c558b51d4895cb5636427086826037456e01c628c2051862640411060df7df8a481f) 22906406229 v7 aq c2))&&(chkTr (unpackSw 0x38930941b3e145534350a4a159c5625e24c420729925f2e11c109901b11d0e315c05d89e8647dc71a) 357913941 228855 aq fF)))&&((((fF.all (fun a=>ac.contains a))&&(checkNodeS lS oR ox lJ pp uD 11 kN))&&(checkNodeS lS oR ox lJ pp 2146 11 kO))&&(chkTr (unpackSw 0x56251f5a44e05e34a120728c0e20a112306016401f38d4126e269f724660763621) 24702186967 mE ao bX))))&&(((((((checkNodeS lS oR ox lJ 32 32 11 kP)&&(checkNodeS lS oR ox lJ 32 34 11 eU))&&(checkNodeS ts 370758099 21242884 m8 32 32 10 fG))&&(checkNodeS lS oR ox lJ 32 32 11 kQ))&&((((checkNodeS lS oR ox lJ 32 34 11 kR)&&(chkTr (unpackSw 0x2cb5d78e314545175d) 25088062912 vT ad fH))&&(fH.all (fun a=>ad.contains a)))&&(checkNodeS lS oR ox lJ 32 32 11 kS)))&&((((checkNodeS lS oR ox lJ 32 34 11 c5)&&(checkNodeS uk 604131649 16779300 qS 32 32 7 kT))&&(checkNodeS m9 sL tb m8 pp uD 9 kU))&&(checkNodeS m9 sL tb m8 32 31 9 fG)))&&((((checkNodeS m9 sL tb m8 32 32 9 kV)&&(checkNodeS m9 sL tb m8 32 31 9 kW))&&(checkNodeS m9 sL tb m8 32 33 9 kX))&&(chkTr (unpackSw 0x38d5136427056816037466c420781f) ub pF INP_ALL a3))))&&(((((((chkTr (unpackSw 0x6d054a64d0414c73591d37df7525cc68f50971158b) uk Ei INP_ALL kY)&&(checkNodeS m9 sL tb m8 oF 0x8a28a38e38e3 9 kZ))&&(oj.all (fun r=>[lG,rR,nr,mi,lV].contains r)))&&(nV.all (fun r=>[nr,rR,mi,lV].contains r)))&&((((oP.all (fun r=>[lV,rR,mi].contains r))&&(chkTr (unpackSw 0x88a10740858c70981c09939a51e0df3e0564302486454) ts m9 INP_ALL dc))&&(chkTr (unpackSw 0x38d4e05a351f4a15e45626427056816037466c4207) 25082033623 ts INP_ALL k0))&&(chkTr (unpackSw mO) v8 oX INP_ALL de)))&&((((chkTr (unpackSw 0x5d74518e314575d2cb) rl v8 INP_ALL k3)&&(chkTr (unpackSw 0x30f7951894a160301b8977057d46428566c48d8746) 24702185495 rl INP_ALL k4))&&(checkNodeS lS oR ox lJ pG 0x259658e28a2861 11 k5))&&(my.all (fun r=>[nr,63,rR,mR,mi,mq,lF,mt,l5,lV].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma DW:X q6 ao 9:=U _ (G (G (G pn))) (Z (G (H (G o5))) Bu)
lemma Pr:X tP ao 9:=U _ (H (G (G pn))) (Z (F (G (G pn))) DW)
lemma DX:X v7 ac 9:=O (I (G (G pn))) (E zo (E w5 (E A6 (E y7 (E (Y 4091 yI) J))))) (by decide +kernel)
lemma Os:X 257982 ac 9:=U _ (G (H (G pn))) (Z (H (H (G pn))) DX)
lemma On:X 162279 ac 7:=U _ (F (H (G pn))) (Z (I (H (G pn))) BE)
lemma Oo:X tX ac 4:=U _ (G (F (G pn))) (Z (H (H (H o3))) yj)
lemma Op:X 28679 ac 4:=U _ (H (F (G pn))) (Z (H (I (H o6))) xe)
lemma Oq:X 79040 ac 4:=U _ (F (F (G pn))) (Z (F (G (G o3))) uF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AE:X 228855 ac 9:=O (I (F (G pn))) (E DH (E On (E CK (E Oo (E Op (E Bn (E Oq J))))))) (by decide +kernel)
lemma Ot:X tS ac 10:=O (G (I (G pn))) (E Os (E AE J)) (by decide +kernel)
lemma Ou:X 22906492245 ag 10:=U _ (H (I (G pn))) (Z (F (I (G pn))) Ot)
lemma Po:T lS ag 11 []:=N (I (I (G pn))) (E Ou J) (by decide +kernel)
lemma OG:T mQ aK 10 []:=N (G (G (H pn))) (E Cb J) (by decide +kernel)
lemma Ov:X AW aA 7:=U _ (H (G (H pn))) (Z (I (G (G o7))) y0)
lemma OE:T mQ aA 10 qL:=N (F (G (H pn))) (E Ov J) (by decide +kernel)
lemma OC:T mQ ap 10 nS:=N (I (G (H pn))) (E uH J) (by decide +kernel)
lemma Ow:X pt aw 8:=U _ (G (H (H pn))) (Z (F (H (G pl))) x9)
lemma OA:T mQ aw 10 oU:=N (I (G (H pn))) (E Ow J) (by decide +kernel)
lemma Ox:X AW aI 7:=U _ (H (H (H pn))) (Z (I (G (G o7))) y0)
lemma Oy:T mQ aI 10 nv:=N (F (G (H pn))) (E Ox J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:T mQ af 10 rO:=N (F (H (H pn))) (E (Y 3071 uK) (E zJ (E xP (E wC J)))) (by decide +kernel)
lemma OB:T mQ af 10 nv:=B 63 (F (I (H pb))) Oy Oz
lemma OD:T mQ af 10 oU:=B mq (I (I (H pb))) OA (rootFree_reqMono (I (H (H pn))) OB)
lemma OF:T mQ af 10 nS:=B mR (G (F (G pg))) OC (rootFree_reqMono (G (F (H pn))) OD)
lemma OH:T mQ af 10 qL:=B nr (H (G (F pb))) OE OF
lemma OI:T mQ af 10 []:=B mi (F (F (H pb))) OG OH
lemma OJ:X mQ af 10:=subRefuteFrom_of_rootFree OI
lemma Pm:T lS af 11 ml:=N (H (F (H pn))) (E Ce (E OJ J)) (by decide +kernel)
lemma DY:X 22906406229 aq 9:=U _ (F (F (H pn))) (Z (H (H (G pn))) DX)
lemma OK:X 357913941 aq 9:=U _ (I (F (H pn))) (Z (G (I (H pn))) AE)
lemma Pk:T lS aq 11 l9:=N (H (I (H pn))) (E DY (E OK J)) (by decide +kernel)
lemma Ph:T lS al 11 me:=N (F (I (H pn))) (E xm (E y2 J)) (by decide +kernel)
lemma OL:X 24702186967 ao 10:=U _ (I (I (H pn))) (Z (F (I (H pf))) xR)
lemma Pf:T lS ao 11 m2:=N (G (G (F pn))) (E OL J) (by decide +kernel)
lemma Pd:T lS ak 11 nz:=N (H (G (F pn))) (E xp J) (by decide +kernel)
lemma OM:X ts aj 10:=O (F (G (F pn))) (E xi J) (by decide +kernel)
lemma Pb:T lS aj 11 nm:=N (I (G (F pn))) (E OM J) (by decide +kernel)
lemma O9:T lS ae 11 mw:=N (G (H (F pn))) (E xq J) (by decide +kernel)
lemma ON:X 25088062912 ad 10:=U _ (H (H (F pn))) (Z (F (H (F pn))) Ad)
lemma O7:T lS ad 11 mf:=N (I (H (F pn))) (E ON J) (by decide +kernel)
lemma O5:T lS ac 11 l7:=N (G (F (F pn))) (E B6 J) (by decide +kernel)
lemma OO:X uk ae 7:=O (H (F (F pn))) (E uT J) (by decide +kernel)
lemma OY:T m9 ae 9 []:=N (F (F (F pn))) (E OO (E xu J)) (by decide +kernel)
lemma OW:T m9 aj 9 qL:=N (I (F (F pn))) (E xi J) (by decide +kernel)
lemma OU:T m9 af 9 ot:=N (G (I (F pn))) (E DF J) (by decide +kernel)
lemma OS:T m9 ac 9 oP:=N (H (I (F pn))) (E AE J) (by decide +kernel)
lemma OQ:T m9 ai 9 nV:=N (F (I (F pn))) (E Aw J) (by decide +kernel)
lemma DZ:X ub INP_ALL 5:=U _ (I (I (F pn))) (Y 1238 wx)
lemma OP:X uk INP_ALL 6:=U _ (G (G (I pn))) (Y 2461 xy)
lemma OR:T m9 INP_ALL 9 oj:=N (H (G (I pn))) (E u8 (E wx (E Ab (E yG (E DZ (E OP (E BW (E zU J)))))))) (by decide +kernel)
lemma OT:T m9 INP_ALL 9 nV:=B lG (F (F (F pd))) OQ (rootFree_reqMono (F (G (I pn))) OR)
lemma OV:T m9 INP_ALL 9 oP:=B nr (G (G (F pa))) OS (rootFree_reqMono (I (G (I pn))) OT)
lemma OX:T m9 INP_ALL 9 ot:=B lV (I (H (G pb))) OU (rootFree_reqMono (G (H (I pn))) OV)
lemma OZ:T m9 INP_ALL 9 qL:=B rR (I (F (H pg))) OW OX
lemma O0:T m9 INP_ALL 9 []:=B mi (I (G (F pa))) OY OZ
lemma O1:X m9 INP_ALL 9:=subRefuteFrom_of_rootFree O0
lemma D0:X ts INP_ALL 9:=U _ (H (H (I pn))) (Y 3543 O1)
lemma D3:X 25082033623 INP_ALL 9:=U _ (F (H (I pn))) (Y 1503 D0)
lemma D1:X v8 INP_ALL 8:=U _ (I (H (I pn))) (Y 2525 Dy)
lemma D2:X rl INP_ALL 8:=U _ (G (F (I pn))) (Y 2556 D1)
lemma yc:X 24702185495 INP_ALL 8:=U _ (H (F (I pn))) (Y 1532 D2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O6:T lS INP_ALL 11 my:=N (F (F (I pn))) (E D0 (E D3 (E D2 (E yc (E CG (E uK (E wn (E u8 (E zE J))))))))) (expandR lS oR ox lJ pG 8 (Rq lS oR k5 INP_ALL my lJ pG 0x259658e28a2861 11) O4 (all_first AF (Fn lS oR ox lJ pG 10) 24 O3 O2))
lemma O8:T lS INP_ALL 11 l7:=B nr (G (G (F pa))) O5 (rootFree_reqMono (I (F (I pn))) O6)
abbrev uQ:List St:=(Rq lw mT le ai nX lr 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PU:(Rq lw mT le ai nX lr 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PT:(uQ.take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev uR:List St:=((uQ.drop 3).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PP:((uQ.drop 3).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PO:(uR.take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PN:((uR.drop 1).take 7).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
abbrev AG:List St:=((uR.drop 8).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PK:((uR.drop 8).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PJ:(AG.take 10).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PI:(AG.drop 10).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PM:((uR.drop 8).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820 9 ((uR.drop 8).take 1) PK (all_first AG (Fn lw mT mU lr 0x20820820820820820820820820820820820820 11) 10 PJ PI))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PL:(uR.drop 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PS:((uQ.drop 3).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820 10 ((uQ.drop 3).take 1) PP (all_first uR (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12) 1 PO (all_next uR (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12) 1 7 PN (all_next uR (Fn lw mT mU lr 0x20820820820820820820820820820820820820 12) 8 1 PM PL))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PR:((uQ.drop 4).take 5).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PQ:(uQ.drop 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AH:List St:=(Rq lw mT lg ah nQ lr qJ 0x269e79e78a38e4924 14).flatMap (kidsL lw lr qJ 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P6:(Rq lw mT lg ah nQ lr qJ 0x269e79e78a38e4924 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P5:(AH.take 11).all (Fn lw mT mU lr qJ 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P4:(AH.drop 11).all (Fn lw mT mU lr qJ 13)=true:=by decide +kernel
abbrev AI:List St:=(Rq lT oy lj ag mj lu ul 0x8a49268628a28a28a2924 11).flatMap (kidsL lT lu ul 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(Rq lT oy lj ag mj lu ul 0x8a49268628a28a28a2924 11).all (fun s=>!isGoalW oy s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(AI.take 45).all (Fn lT oy oz lu ul 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(AI.drop 45).all (Fn lT oy oz lu ul 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma po:((((((((((l7.all (fun r=>[mR,63,rR,mi,mq,lF,mt,l5,lV].contains r))&&(mf.all (fun r=>[mi,63,rR,mq,lF,mt,l5,lV].contains r)))&&(mw.all (fun r=>[rR,63,mq,lF,mt,l5,lV].contains r)))&&(m2.all (fun r=>[mt,lF,l5,lV].contains r)))&&((((chkTr (unpackSw vv) sl rU ao a7)&&(chkTr (unpackSw 0x5614e049f5225e45a30db05a01909c15e11d2493cf) 30541873152 ps ao aP))&&(checkNodeS lw mT mU lr qJ 0x279e78a3924924925 14 k6))&&(chkTr (unpackSw 0x59b71540f1038a12895de4da55c499) 16110120960 rZ aq bf)))&&((((chkTr (unpackSw 0x38965d04534b1d17e34d73073ca44c) uj pY aq cu)&&(chkTr (unpackSw 0x40839a3024543e058c51e4865647096036e11852630601230a10041640e27a2) pB mr aq bn))&&(chkTr (unpackSw 0x30f7951894a160301b41089628a5a270411c3507e21ca4d665c0448566c48d8746) qr pv aq cs))&&(checkNodeS lw mT mU lr oF 0x9a7924925965 14 k7)))&&((((chkTr (unpackSw l3) 937390135 mE ai bX)&&(checkNodeS mZ sv sw lB 32 33 10 k8))&&(checkNodeS mZ sv sw lB qH 141539 10 k9))&&(checkNodeS mZ sv sw lB 32 34 10 la)))&&(((((((checkNodeS mZ sv sw lB 32 33 10 d2)&&(chkTr (unpackSw 0x31893154a160f79b0431c93614db6557cf39b51b6a10c524b3d75636d185d42359d4585e4764) 22554084672 2929344 INP_ALL lc))&&(checkNodeS mZ sv sw lB mn 2581905942691 10 ld))&&(pO.all (fun r=>[mR,rR,nr,mq].contains r)))&&((((pJ.all (fun r=>[nr,rR,mq].contains r))&&(qY.all (fun r=>[mq,rR].contains r)))&&(chkTr (unpackSw 0x4127c28037818868448c528c59871e) 12516335 mZ ai c8))&&(c8.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x85255824c3e46de0c678d80e5142083a069a0828a459828c41271e1068d2) 45108338688 on ai cd)&&(chkTr (unpackSw 0x71e10641228c8a4598) 47982840576 q5 INP_ALL dF))&&(chkTr (unpackSw 0x5e3466527e44d81cc15c4447508e25d62ca00431061c7a249618a11c4047108a259628a0d03dc09b39b) 704643114 tX ai bN))&&(checkNodeS lw mT mU lr 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14 le)))&&((((checkNodeS rM 639258635 161783844 lB 32 32 10 e6)&&(checkNodeS rM 639258635 161783844 lB mn 2305936468131 10 lf))&&(ah.all (fun a=>a==mR||au.contains a)))&&(chkTr (unpackSw mO) 51266908160 rM ah de))))&&(((((((de.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x1605c09012214a1981de2122a431535b4214d959f720) uw uw ah cf))&&(checkNodeS lw mT mU lr qJ 0x269e79e78a38e4924 14 lg))&&(chkKill mo 12 14 af))&&((((checkNodeS lT oy oz lu pp uD 11 fI)&&(chkTr (unpackSw rE) v9 tH ag bD))&&(chkTr (unpackSw 0x8495552613c36cf0db78730160139b68388b4057057c83426428cc446746) 31138514781 v9 ag fJ))&&(fJ.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x4f3501d14d064d7d210940a58a70788c1614625e275f01b31c49c0d53d6395) lP EC INP_ALL lh)&&(chkTr (unpackSw 0x71e59828c0a101f0e2124163060412) ow qc ag fK))&&(fK.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x25c1da10129970759340d89f21b2de) 6125015 qR ag bT)))&&((((chkTr (unpackSw rJ) p6 ow ag fL)&&(fL.all (fun a=>ag.contains a)))&&(checkNodeS tN 11811754203 17186465280 lt qH 149538 9 li))&&(checkNodeS lT oy oz lu ul 0x8a49268628a28a28a2924 11 lj))))&&(((((((checkNodeS lT oy oz lu pp 2210 11 lk)&&(checkNodeS lT oy oz lu 32 33 11 cE))&&(checkNodeS lT oy oz lu 32 34 11 eb))&&(checkNodeS lT oy oz lu 32 33 11 ll))&&((((checkNodeS lT oy oz lu 32 33 11 cL)&&(checkNodeS lT oy oz lu 32 34 11 lm))&&(checkNodeS lT oy oz lu sj 0x8a28a59659658a28e3 11 ln))&&(lY.all (fun r=>[l5,63,rR,nr,mR,mq,lF,mt,lQ,lV].contains r))))&&((((ma.all (fun r=>[nr,63,rR,mR,mq,lF,mt,lQ,lV].contains r))&&(mg.all (fun r=>[mR,63,rR,mq,lF,mt,lQ,lV].contains r)))&&(mx.all (fun r=>[rR,63,mq,lF,mt,lQ,lV].contains r)))&&(m3.all (fun r=>[mt,lF,lQ,lV].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Pa:T lS INP_ALL 11 mf:=B mR (H (H (F pa))) O7 (rootFree_reqMono (G (G (G po))) O8)
lemma Pc:T lS INP_ALL 11 mw:=B mi (I (G (F pa))) O9 (rootFree_reqMono (H (G (G po))) Pa)
lemma Pe:T lS INP_ALL 11 nm:=B rR (I (F (H pg))) Pb (rootFree_reqMono (F (G (G po))) Pc)
lemma Pg:T lS INP_ALL 11 nz:=B 63 (F (G (F pa))) Pd Pe
lemma Pj:T lS INP_ALL 11 m2:=B mq (H (G (G pb))) Pf Pg
lemma Pl:T lS INP_ALL 11 me:=B mt (G (F (G pb))) Ph (rootFree_reqMono (I (G (G po))) Pj)
lemma Pn:T lS INP_ALL 11 l9:=B l5 (F (H (G pb))) Pk (rootFree_reqMono (I (F (G pj))) Pl)
lemma Pp:T lS INP_ALL 11 ml:=B lV (I (H (G pb))) Pm (rootFree_reqMono (G (G (F ph))) Pn)
lemma Pq:T lS INP_ALL 11 []:=B lF (I (G (H pd))) Po Pp
lemma D4:X lS INP_ALL 11:=subRefuteFrom_of_rootFree Pq
lemma Ps:X sl ao 6:=U _ (G (H (G po))) (Z (G (G (H o4))) wZ)
lemma Pt:X 30541873152 ao 6:=U _ (H (H (G po))) (Z (H (H (H o5))) uG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R5:T lw ao 14 nW:=N (F (H (G po))) (E An (E Pr (E DW (E yP (E C8 (E xt (E (Y 4063 xC) (E (Y 4063 D4) (E Ps (E Pt (E wZ J))))))))))) (by decide +kernel)
lemma D5:X 16110120960 aq 8:=U _ (I (H (G po))) (Z (H (H (H o6))) yV)
lemma Pu:X uj aq 8:=U _ (G (F (G po))) (Z (I (H (H o6))) u2)
lemma Pv:X pB aq 9:=U _ (H (F (G po))) (Z (H (F (G pc))) zL)
lemma Pw:X qr aq 6:=U _ (F (F (G po))) (Z (I (H (G o6))) yR)
lemma R6:T lw aq 14 nP:=N (I (F (G po))) (E D5 (E Pu (E u2 (E DY (E Pv (E w8 (E Pw (E (Y 3839 u4) J)))))))) (by decide +kernel)
lemma PV:X 937390135 ai 10:=U _ (G (I (G po))) (Z (F (I (H pf))) xR)
lemma PE:T mZ aJ 10 []:=N (H (I (G po))) (E BM J) (by decide +kernel)
lemma PC:T mZ aw 10 uA:=N (F (I (G po))) (E (Z (H (G (G o6))) yO) (E (Z (F (G (G o6))) uU) (E (Z (F (G (G o6))) xP) J))) (by decide +kernel)
lemma PA:T mZ aA 10 qY:=N (I (I (G po))) (E By J) (by decide +kernel)
lemma Py:T mZ ap 10 pJ:=N (G (G (H po))) (E yL J) (by decide +kernel)
lemma Px:X 22554084672 INP_ALL 4:=U _ (H (G (H po))) (Y 718 zO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:T mZ af 10 pO:=N (F (G (H po))) (E A9 (E (Y 3071 zg) (E xP (E yT (E yU (E (Y 3071 wn) (E (Y 3071 Px) J))))))) (by decide +kernel)
lemma PB:T mZ af 10 pJ:=B mR (G (F (G pg))) Py (rootFree_reqMono (I (G (H po))) Pz)
lemma PD:T mZ af 10 qY:=B nr (H (G (F pb))) PA (rootFree_reqMono (G (H (H po))) PB)
lemma PF:T mZ af 10 uA:=B mq (I (I (H pb))) PC (rootFree_reqMono (H (H (H po))) PD)
lemma PG:T mZ af 10 []:=B rR (G (I (H pb))) PE PF
lemma PH:X mZ af 10:=subRefuteFrom_of_rootFree PG
lemma PW:X 12516335 ai 10:=U _ (F (H (H po))) (Z (I (H (H po))) PH)
lemma PX:X 45108338688 ai 6:=U _ (G (F (H po))) (Z (H (H (H o4))) wi)
lemma PY:X 47982840576 INP_ALL 5:=U _ (H (F (H po))) (Y 1842 xc)
lemma PZ:X 704643114 ai 4:=U _ (F (F (H po))) (Z (G (I (G o7))) xg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R7:T lw ai 14 nX:=N (I (F (H po))) (E (Y 2047 xV) (E PV (E PW (E xo (E (Y 2047 wH) (E (Y 2047 xI) (E (Y 2047 zR) (E Aq (E Ar (E z9 (E Aw (E (Y 2047 C1) (E (Y 2047 zT) (E (Y 2047 CE) (E (Y 2047 BX) (E z8 (E DO (E PX (E (Y 2047 PY) (E (Y 2047 un) (E (Y 2047 uX) (E (Y 2047 zj) (E yx (E PZ (E Bf J))))))))))))))))))))))))) (expandR lw mT mU lr 0x20820820820820820820820820820820820820 11 (Rq lw mT le ai nX lr 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14) PU (all_first uQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13) 3 PT (all_next uQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13) 3 1 PS (all_next uQ (Fn lw mT mU lr 0x20820820820820820820820820820820820820 13) 4 5 PR PQ))))
lemma P0:T rM au 10 []:=N (G (I (H po))) (E xO J) (by decide +kernel)
lemma P1:T rM ah 10 nN:=N (H (I (H po))) (E u7 (E yb (E (Y 3583 wo) (E (Y 3583 ut) (E (Y 3583 zq) (E (Y 3583 zV) (E Dn J))))))) (by decide +kernel)
lemma P2:T rM ah 10 []:=B mR (F (I (H po))) P0 P1
lemma P3:X rM ah 10:=subRefuteFrom_of_rootFree P2
lemma P7:X 51266908160 ah 10:=U _ (I (I (H po))) (Z (G (G (F po))) P3)
lemma P8:X uw ah 6:=U _ (H (G (F po))) (Z (I (I (H o4))) Ba)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma R8:T lw ah 14 nQ:=N (F (G (F po))) (E CY (E zm (E zn (E P7 (E (Y 3583 wT) (E (Y 3583 wR) (E CU (E A8 (E P8 (E u7 (E (Y 3583 u4) J))))))))))) (expandR lw mT mU lr qJ 11 (Rq lw mT lg ah nQ lr qJ 0x269e79e78a38e4924 14) P6 (all_first AH (Fn lw mT mU lr qJ 13) 11 P5 P4))
lemma R9:T lw af 14 [63,rR,nr,mR,mi,mq,lF,mt,l5,lQ,lG]:=killP (I (G (F po))) u6
lemma Qz:T lT ah 11 []:=N (G (H (F po))) (E zm (E zn J)) (by decide +kernel)
lemma D6:X v9 ag 6:=U _ (H (H (F po))) (Z (G (G (H pd))) xK)
lemma Qd:X 31138514781 ag 6:=U _ (F (H (F po))) (Z (I (H (F po))) D6)
lemma Qe:X lP INP_ALL 8:=U _ (G (F (F po))) (Y 2967 ya)
lemma D7:X ow ag 8:=U _ (H (F (F po))) (Z (F (F (F po))) Dl)
lemma Qf:X 6125015 ag 8:=U _ (I (F (F po))) (Z (I (H (H pb))) wC)
lemma P9:X p6 ag 8:=U _ (G (I (F po))) (Z (H (I (F po))) D7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:X tN ag 9:=O (F (I (F po))) (E xK (E P9 (E wI J))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qx:T lT ag 11 mj:=N (I (I (F po))) (E Qd (E D6 (E (Y 4031 xT) (E (Y 4031 Qe) (E D7 (E (Y 4031 zB) (E (Y 4031 xB) (E CI (E Qf (E Qg (E wI (E (Y 4031 zS) (E (Y 4031 xJ) (E (Y 4031 wz) J)))))))))))))) (expandR lT oy oz lu ul 8 (Rq lT oy lj ag mj lu ul 0x8a49268628a28a28a2924 11) Qc (all_first AI (Fn lT oy oz lu ul 10) 45 Qb Qa))
lemma Qv:T lT af 11 oG:=N (G (H (F po))) (E zG (E xn J)) (by decide +kernel)
lemma Qt:T lT al 11 n6:=N (G (G (I po))) (E BR (E xm J)) (by decide +kernel)
lemma Qr:T lT ao 11 m3:=N (H (G (I po))) (E xt J) (by decide +kernel)
lemma Qp:T lT ak 11 nA:=N (F (G (I po))) (E zp J) (by decide +kernel)
lemma Qn:T lT aj 11 nn:=N (I (G (I po))) (E C9 J) (by decide +kernel)
lemma Ql:T lT ad 11 mx:=N (H (G (I po))) (E uJ J) (by decide +kernel)
lemma Qj:T lT ac 11 mg:=N (G (H (I po))) (E wu J) (by decide +kernel)
lemma Qh:T lT aq 11 ma:=N (H (H (I po))) (E D5 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:T lT INP_ALL 11 lY:=N (F (H (I po))) (E zg (E u5 (E xT (E yc (E wn (E DZ (E z4 (E Dx (E yE (E zB (E wz (E xB J)))))))))))) (by decide +kernel)
lemma Qk:T lT INP_ALL 11 ma:=B l5 (F (H (G pb))) Qh (rootFree_reqMono (I (H (I po))) Qi)
lemma Qm:T lT INP_ALL 11 mg:=B nr (G (G (F pa))) Qj (rootFree_reqMono (G (F (I po))) Qk)
lemma Qo:T lT INP_ALL 11 mx:=B mR (H (H (F pa))) Ql (rootFree_reqMono (H (F (I po))) Qm)
lemma Qq:T lT INP_ALL 11 nn:=B rR (I (F (H pg))) Qn (rootFree_reqMono (F (F (I po))) Qo)
lemma Qs:T lT INP_ALL 11 nA:=B 63 (F (G (F pa))) Qp Qq
lemma Qu:T lT INP_ALL 11 m3:=B mq (H (G (G pb))) Qr Qs
lemma Qw:T lT INP_ALL 11 n6:=B mt (G (F (G pb))) Qt (rootFree_reqMono (I (F (I po))) Qu)
abbrev AJ:List St:=(Rq lw mT lp ag nR lr ul 0x9e79e79e5964924924922 14).flatMap (kidsL lw lr ul 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QE:(Rq lw mT lp ag nR lr ul 0x9e79e79e5964924924922 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QD:(AJ.take 8).all (Fn lw mT mU lr ul 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QC:(AJ.drop 8).all (Fn lw mT mU lr ul 13)=true:=by decide +kernel
abbrev qZ:List St:=(Rq lw mT lq INP_ALL nx lr 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:(Rq lw mT lq INP_ALL nx lr 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
abbrev AK:List St:=(qZ.take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QK:(qZ.take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJ:(AK.take 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QI:(AK.drop 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:(qZ.take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 (qZ.take 1) QK (all_first AK (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QJ QI))
abbrev AL:List St:=((qZ.drop 1).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QN:((qZ.drop 1).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QM:(AL.take 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QL:(AL.drop 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:((qZ.drop 1).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 1).take 1) QN (all_first AL (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QM QL))
abbrev AM:List St:=((qZ.drop 2).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QQ:((qZ.drop 2).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QP:(AM.take 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QO:(AM.drop 9).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:((qZ.drop 2).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 2).take 1) QQ (all_first AM (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QP QO))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:((qZ.drop 3).take 4).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:((qZ.drop 7).take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:((qZ.drop 10).take 2).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AN:List St:=((qZ.drop 12).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QT:((qZ.drop 12).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QS:(AN.take 14).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QR:(AN.drop 14).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:((qZ.drop 12).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 12).take 1) QT (all_first AN (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 14 QS QR))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:((qZ.drop 13).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:((qZ.drop 14).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:((qZ.drop 15).take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:((qZ.drop 18).take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:((qZ.drop 21).take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev uS:List St:=((qZ.drop 24).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QY:((qZ.drop 24).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QX:(uS.take 3).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QW:((uS.drop 3).take 5).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QV:((uS.drop 8).take 4).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QU:(uS.drop 12).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q9:((qZ.drop 24).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 24).take 1) QY (all_first uS (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 3 QX (all_next uS (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 3 5 QW (all_next uS (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 8 4 QV QU))))
abbrev AO:List St:=((qZ.drop 25).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q1:((qZ.drop 25).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q0:(AO.take 19).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QZ:(AO.drop 19).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q8:((qZ.drop 25).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 25).take 1) Q1 (all_first AO (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 19 Q0 QZ))
abbrev AP:List St:=((qZ.drop 26).take 1).flatMap (kidsL lw lr 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q4:((qZ.drop 26).take 1).all (fun s=>!isGoalW mT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q3:(AP.take 14).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q2:(AP.drop 14).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q7:((qZ.drop 26).take 1).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 10 ((qZ.drop 26).take 1) Q4 (all_first AP (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 12) 14 Q3 Q2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q6:((qZ.drop 27).take 5).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q5:(qZ.drop 32).all (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev Sd:List ℕ:=[3823,2031,3567,3055,4015,3951,4079,3831,2039,3575,3063,4023,3959,4087,3835,2043,3579,3067,4027,3963,4091,3837,2045,3581,3069,4029,3965,4093,3838,2046,3582,3070,4030,3966,4094,3807,2015,3551,3039,3999,3935,4063,3839,2047,3583,3071,4031,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uu:(((((((n6.all (fun r=>[lV,lF,lQ].contains r))&&(chkTr (unpackSw 0xe212301f0601640a1) tP sH ag cy))&&(chkTr (unpackSw 0x68770175f6d364d08b1630d70512e12551cf5215a35e449f5644d24603e08e2) su om ag bj))&&(chkTr (unpackSw 0x2475530c185f6d93cd) rf pw ag a5))&&((((checkNodeS lw mT mU lr ul 0x9e79e79e5964924924922 14 lp)&&(chkKill qF 11 14 al))&&(chkTr (unpackSw 0xe20a112306016401f) 51254590400 ly INP_ALL fu))&&(checkNodeS lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14 lq)))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))=true:=by decide +kernel
lemma Qy:T lT INP_ALL 11 oG:=B lV (I (H (G pb))) Qv (rootFree_reqMono (G (G uu)) Qw)
lemma QA:T lT INP_ALL 11 mj:=B lF (I (G (H pd))) Qx Qy
lemma QB:T lT INP_ALL 11 []:=B lQ (H (H (G pb))) Qz QA
lemma D8:X lT INP_ALL 11:=subRefuteFrom_of_rootFree QB
lemma QF:X tP ag 9:=U _ (H (G uu)) (Z (G (I (G o8))) xk)
lemma QG:X su ag 9:=U _ (F (G uu)) (Z (F (I (G pf))) uL)
lemma QH:X rf ag 6:=U _ (I (G uu)) (Z (I (F (G o6))) wq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sa:T lw ag 14 nR:=N (G (H uu)) (E (Y 4031 D8) (E QF (E wJ (E DD (E QG (E xk (E wL (E (Y 4031 yc) (E zd (E (Y 4031 wF) (E (Y 4031 C0) (E (Y 4031 zU) (E (Y 4031 x8) (E QH J)))))))))))))) (expandR lw mT mU lr ul 11 (Rq lw mT lp ag nR lr ul 0x9e79e79e5964924924922 14) QE (all_first AJ (Fn lw mT mU lr ul 13) 8 QD QC))
lemma Sb:T lw al 14 [63,rR,nr,mR,mi,mq,lF,l5,lQ,lV,lG]:=killP (H (H uu)) wO
lemma Rn:X 51254590400 INP_ALL 10:=U _ (F (H uu)) (Y 3031 wT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:T lw INP_ALL 14 nx:=N (I (H uu)) (E D8 (E wR (E zZ (E xV (E D4 (E DU (E Ca (E wT (E xC (E Rn (E Do (E D3 (E Cy (E xZ (E yc (E zA (E wB (E xW (E wM (E uM (E D1 (E xN (E wN (E xA (E xT (E wz (E zR (E CO (E DE (E zh (E wo (E zf (E Db (E uK (E up (E zI (E t7 (E u4 (E zV J))))))))))))))))))))))))))))))))))))))) (expandR lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 11 (Rq lw mT lq INP_ALL nx lr 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14) Rm (all_first qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 1 Rl (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 1 1 Rk (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 2 1 Rj (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 3 4 Ri (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 7 3 Rh (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 10 2 Rg (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 12 1 Rf (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 13 1 Re (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 14 1 Rd (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 15 3 Rc (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 18 3 Rb (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 21 3 Ra (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 24 1 Q9 (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 25 1 Q8 (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 26 1 Q7 (all_next qZ (Fn lw mT mU lr 0x20820820820820820820820820820820820820820820820820820820820 13) 27 5 Q6 Q5)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:X 68719476735 INP_ALL 14:=coverTop (masks:=Sd) (by decide +kernel) (E Ro (E Rp (E Rr (E Rs (E Ru (E Rv (E Rw (E Rx (E Ry (E Rz (E RA (E RB (E RC (E RD (E RE (E RF (E RG (E RH (E RI (E RJ (E RK (E RL (E RM (E RN (E RO (E RP (E RQ (E RR (E RS (E RT (E RU (E RV (E RW (E RX (E RY (E RZ (E R0 (E R1 (E R2 (E R3 (E R4 (E R5 (E R6 (E R7 (E R8 (E R9 (E Sa (E Sb (E Sc J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all Se

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12718920155 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (12718920155 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125416__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [5, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125416__k15_aux

open PEqualNP.Outside.V_meta_125416__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125416__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
