import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125343__k15_aux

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

def bTail (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb baseZ pz0 tt : ℕ) (w : W) (r : List W) : Bool :=
  orB
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (w :: r))
        (Nat.beq baseZ m60))
      (Nat.ble (Nat.sub sz 1) maxNext))
  (orB
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 a.c) fun pza =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (w :: a :: r))
            (Nat.beq (Nat.lor baseZ sa) m60))
          (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble sz maxNext))
  (orB
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 b.c) fun pzb =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (w :: b :: r))
            (Nat.beq (Nat.lor baseZ sb) m60))
          (Nat.beq (Nat.land pzb guard) guard))
      (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
        Bool.rec (motive := fun _ => Bool) false
          (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (w :: a :: b :: r))
          (Nat.beq (Nat.land pzab guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))))

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      bTail m60 guard d maxNext sz next a b sa sb baseZ pz0 tt (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩) r)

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

def uTail (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (baseZ pz0 tt : ℕ) (w : W) (r : List W) : Bool :=
  orB
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (w :: r))
        (Nat.beq baseZ m60))
      (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 a.c) fun pza =>
        Bool.rec (motive := fun _ => Bool) false
          (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (w :: a :: r))
          (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      uTail m60 guard d maxNext sz next a baseZ pz0 tt (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩) r)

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
  unfold bOne bOneL bOneG bTail kidsBOne rOfW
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
  unfold uOne uOneL uOneG uTail kidsUOne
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
def TARGET_FULL : ℕ := 7036029572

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
lemma hGOAL_eq : enc (allCells.map (fun p => (7036029572 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

/-! h3: fast root enumeration (rootsF_eq: same list as sublists.filter okRoot) -/

def cu2 (ws : List W) : ℕ := Nat.lor (ncuts false ws) (ncuts true ws)

def annW (rv : List W) : List (W × ℕ) :=
  List.rec (motive := fun _ => List (W × ℕ)) [] (fun a t ih => (a, cu2 (a :: t)) :: ih) rv

def rTest (M m60 guard binit k : ℕ) (q : List ℕ) (acc : List W) (len sum c0 c1 : ℕ) : Bool :=
  (!Nat.beq len 0 && Nat.ble len (k + 1) &&
   Nat.beq (Nat.land (Nat.sub binit sum) guard) guard &&
   Nat.beq (Bool.rec (motive := fun _ => ℕ) c0 c1 (!Nat.beq len (k + 1))) m60 &&
   (if Nat.beq len k then disjPair m60 acc else true)) && reqIn M q acc

def rGo (M m60 guard binit k : ℕ) (q : List ℕ) (xs : List (W × ℕ)) :
    List W → ℕ → ℕ → ℕ → ℕ → List St → List St :=
  List.rec (motive := fun _ => List W → ℕ → ℕ → ℕ → ℕ → List St → List St)
    (fun acc len sum c0 c1 out =>
      Bool.rec (motive := fun _ => List St) out (⟨0, Nat.sub binit sum, acc⟩ :: out)
        (rTest M m60 guard binit k q acc len sum c0 c1))
    (fun ac _ ih acc len sum c0 c1 out =>
      Bool.rec (motive := fun _ => List St) out
        (ih acc len sum c0 c1
          (Bool.rec (motive := fun _ => List St) out
            (ih (ac.1 :: acc) (Nat.succ len) (Nat.add ac.1.c sum) (Nat.lor ac.1.s0 c0) (Nat.lor ac.1.s1 c1) out)
            (Nat.ble (Nat.succ len) (k + 1))))
        (Nat.beq (Nat.land (Nat.lor (Nat.lor c0 c1) ac.2) m60) m60))
    xs

def rootsF (M : ℕ) (q : List ℕ) (m60 guard binit k : ℕ) (inpw : List W) : List St :=
  rGo M m60 guard binit k q (annW inpw.reverse) [] 0 0 0 0 []

theorem okRoot_len {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    l.length ≤ k + 1 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1.1.2

theorem okRoot_cuts {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    ncuts (!Nat.beq l.length (k + 1)) l = m60 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.2

theorem cuts_bound {dd : Bool} {x acc rv : List W} (hx : ∀ w ∈ x, w ∈ rv) (r : ℕ)
    (h : (ncuts dd (x ++ acc)).testBit r = true) :
    (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 rv)).testBit r = true := by
  unfold cu2
  rw [testBit_ncuts, List.any_append, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  simp only [lor_eq, Nat.testBit_lor, testBit_ncuts, Bool.or_eq_true, List.any_eq_true]
  rcases h with ⟨w, hw, hb⟩ | ⟨w, hw, hb⟩
  · right; cases dd
    · left; exact ⟨w, hx w hw, hb⟩
    · right; exact ⟨w, hx w hw, hb⟩
  · left; cases dd
    · left; exact ⟨w, hw, hb⟩
    · right; exact ⟨w, hw, hb⟩

theorem rGo_eq (M m60 guard binit k : ℕ) (q : List ℕ) :
    ∀ (rv acc : List W) (len sum c0 c1 : ℕ) (out : List St),
      len = acc.length → sum = sumC acc → c0 = ncuts false acc → c1 = ncuts true acc →
      rGo M m60 guard binit k q (annW rv) acc len sum c0 c1 out =
        ((rv.reverse.sublists.filter (fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc))).map
          (fun x => (⟨0, Nat.sub binit (sumC (x ++ acc)), x ++ acc⟩ : St))) ++ out := by
  intro rv
  induction rv with
  | nil =>
    intro acc len sum c0 c1 out hl hs h0 h1
    subst hl hs h0 h1
    have ht : rTest M m60 guard binit k q acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc) =
        (reqIn M q acc && okRoot m60 guard binit k acc) := by
      unfold rTest okRoot
      have he : (!acc.isEmpty) = !Nat.beq acc.length 0 := by cases acc <;> rfl
      have hc : Bool.rec (motive := fun _ => ℕ) (ncuts false acc) (ncuts true acc) (!Nat.beq acc.length (k + 1)) =
          ncuts (!Nat.beq acc.length (k + 1)) acc := by cases (!Nat.beq acc.length (k + 1)) <;> rfl
      rw [he, hc]
      exact Bool.and_comm _ _
    show Bool.rec (motive := fun _ => List St) out (⟨0, Nat.sub binit (sumC acc), acc⟩ :: out)
        (rTest M m60 guard binit k q acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc)) = _
    rw [ht]
    cases hp : (reqIn M q acc && okRoot m60 guard binit k acc) <;>
      simp only [List.reverse_nil, List.sublists_nil, List.filter_cons, List.filter_nil, List.nil_append, hp,
        Bool.false_eq_true, ↓reduceIte, List.map_nil, List.map_cons] <;> rfl
  | cons a rv ih =>
    intro acc len sum c0 c1 out hl hs h0 h1
    subst hl hs h0 h1
    show Bool.rec (motive := fun _ => List St) out
        (rGo M m60 guard binit k q (annW rv) acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc)
          (Bool.rec (motive := fun _ => List St) out
            (rGo M m60 guard binit k q (annW rv) (a :: acc) (Nat.succ acc.length) (Nat.add a.c (sumC acc))
              (Nat.lor a.s0 (ncuts false acc)) (Nat.lor a.s1 (ncuts true acc)) out)
            (Nat.ble (Nat.succ acc.length) (k + 1))))
        (Nat.beq (Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60) m60) = _
    cases hc : Nat.beq (Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60) m60
    · have hnil : (a :: rv).reverse.sublists.filter
          (fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hp
        simp only [Bool.and_eq_true] at hp
        have hcut := okRoot_cuts hp.2
        have hxs : ∀ w ∈ x, w ∈ a :: rv := fun w hw =>
          List.mem_reverse.mp ((List.mem_sublists.mp hx).subset hw)
        have he : Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60 = m60 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [land_eq, Nat.testBit_land]
          cases hm : m60.testBit r
          · simp
          · rw [cuts_bound hxs r (by rw [hcut]; exact hm)]; rfl
        rw [he] at hc
        simp [Nat.beq_refl] at hc
      rw [hnil]; rfl
    · dsimp only
      have e : ∀ x : List W, (x ++ [a]) ++ acc = x ++ a :: acc := fun x => by rw [List.append_assoc]; rfl
      rw [List.reverse_cons, List.sublists_concat, List.filter_append, List.map_append, List.append_assoc,
        ih acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc) _ rfl rfl rfl rfl,
        List.filter_map, List.map_map]
      congr 1
      cases hb : Nat.ble (Nat.succ acc.length) (k + 1)
      · dsimp only
        have hnil : rv.reverse.sublists.filter
            ((fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc)) ∘ fun x => x ++ [a]) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x _ hp
          simp only [Function.comp, e, Bool.and_eq_true] at hp
          have hlen := okRoot_len hp.2
          simp only [List.length_append, List.length_cons] at hlen
          rw [Nat.ble_eq_true_of_le (by omega : Nat.succ acc.length ≤ k + 1)] at hb
          exact Bool.noConfusion hb
        rw [hnil]; rfl
      · dsimp only
        rw [ih (a :: acc) (Nat.succ acc.length) (Nat.add a.c (sumC acc)) (Nat.lor a.s0 (ncuts false acc))
          (Nat.lor a.s1 (ncuts true acc)) out rfl rfl rfl rfl]
        simp only [Function.comp_def, e]

theorem rootsF_eq (M : ℕ) (q : List ℕ) (m60 guard binit k : ℕ) (inpw : List W) :
    rootsF M q m60 guard binit k inpw =
      (inpw.sublists.filter (fun l => reqIn M q l && okRoot m60 guard binit k l)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St)) := by
  unfold rootsF
  rw [rGo_eq M m60 guard binit k q inpw.reverse [] 0 0 0 0 [] rfl rfl rfl rfl]
  simp only [List.reverse_reverse, List.append_nil]

def loF (w pw : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ ih => Nat.add (Bool.rec (motive := fun _ => ℕ) 0 (Nat.sub pw 1) (w.testBit p)) (Nat.mul pw ih)) P

def hiF (h pw : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul pw ih)) P

def encF (w : ℕ) (Q : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (w.testBit q).toNat (Nat.mul 2 ih)) Q

def mkWF (P Q : List ℕ) (pw : ℕ) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loF w pw P
  let hi := hiF (encF w Q) pw P
  let s1 := Nat.xor lo hi
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, Nat.land lo s1⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩

def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let P := (List.range NM).filter fun b => M.testBit b && target.testBit b
  let Q := (List.range NM).filter fun b => M.testBit b && !target.testBit b
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWF P Q (2 ^ Q.length) lanes)

theorem enc_append (l1 l2 : List Bool) : enc (l1 ++ l2) = enc l1 + 2 ^ l1.length * enc l2 := by
  induction l1 with
  | nil => simp [enc]
  | cons b l ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring

theorem enc_replicate (n : ℕ) (b : Bool) : enc (List.replicate n b) = (Bool.rec 0 (2 ^ n - 1) b : ℕ) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, enc, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases b <;> simp <;> omega

theorem encF_eq (w : ℕ) (Q : List ℕ) : encF w Q = enc (Q.map w.testBit) := by
  induction Q with
  | nil => rfl
  | cons q Q ih => simp only [List.map_cons, enc]; rw [← ih]; rfl

theorem loF_eq (w : ℕ) (P Q : List ℕ) :
    loF w (2 ^ Q.length) P = loOf (P.flatMap fun p => Q.map fun q => (p, q)) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : ((p :: P).flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.1) =
        List.replicate Q.length (w.testBit p) ++
          (P.flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.1) := by
      simp [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, List.map_const']
    unfold loOf; rw [e, enc_append, List.length_replicate, enc_replicate]
    unfold loOf at ih; rw [← ih]; rfl

theorem hiF_eq (w : ℕ) (P Q : List ℕ) :
    hiF (encF w Q) (2 ^ Q.length) P = hiOf (P.flatMap fun p => Q.map fun q => (p, q)) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : ((p :: P).flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) =
        Q.map w.testBit ++ (P.flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) := by
      simp [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def]
    unfold hiOf; rw [e, enc_append, List.length_map, ← encF_eq]
    unfold hiOf at ih; rw [← ih]; rfl

theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA
  simp only
  congr 1
  funext y
  unfold mkWF mkW mkPairs
  rw [loF_eq, hiF_eq]

theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (rootsF M req m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeS hchk hL (by rw [← rootsF_eq, ← mkInpwF_eq]; exact hRoots)

theorem prove_submatAF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatAS hchk hL (by rw [← filter_reqIn_nil M (okRoot m60 guard binit K), ← rootsF_eq, ← mkInpwF_eq]; exact hRoots)

theorem N {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (rootsF M req m60 guard binit K (mkInpwF M target lanes A)).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFree M A K req:=prove_rootFreeF hchk hL hRoots
theorem O {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefuteFrom M A K:=prove_submatAF hchk hL hRoots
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
abbrev Rt (M t:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ) (m g b K:ℕ):List St:=rootsF M [] m g b K (mkInpwF M t L A)
abbrev Rq (M t:ℕ) (L:List (ℕ×ℕ)) (A q:List ℕ) (m g b K:ℕ):List St:=rootsF M q m g b K (mkInpwF M t L A)
abbrev Fn (M t n m g K:ℕ) (s:St):Bool:=!noptF M t n m g K s.ls s.pz s.ws
abbrev g2:=528349120
abbrev g6:=0xfffffffffffffff
abbrev g7:=32723560320
abbrev g8:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gP:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gQ:=0xffffffffffffffffffffffff
abbrev gR:=68719476735
abbrev gS:=33814218688
abbrev gT:=0x7fffffffffffffff
abbrev gU:=0x7ffffffffffffffffffffffff
abbrev gV:=59978776055
abbrev gW:=64356335296
abbrev gY:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev h5:=8726282760
abbrev h6:=2181570690
abbrev hE:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev hG:=63265549952
abbrev hH:=68719476672
abbrev hU:=1039404925
abbrev hV:=0xffffffffffffffff
abbrev hX:=34905131040
abbrev hY:=17452565520
abbrev i0:=47982840576
abbrev i1:=49073359680
abbrev i2:=0x74c64870b6896ca607
abbrev i3:=57811406144
abbrev i5:=41439723520
abbrev i6:=32723437440
abbrev i7:=16361717760
abbrev i9:=32220243870
abbrev iC:=6499074688
abbrev iE:=34359738367
abbrev iG:=419432000
abbrev iH:=8521760
abbrev iI:=4363141380
abbrev iN:=30064887552
abbrev iQ:=52949038451
abbrev iS:=0x68e39a20208851482070d41928110759389f6d02447522c6
abbrev iX:=494262109
abbrev iY:=954433536
abbrev iZ:=503441310
abbrev ib:=58888249344
abbrev ic:=50163878830
abbrev ie:=1056964608
abbrev ij:=45812809728
abbrev ik:=50175934510
abbrev il:=67645734912
abbrev im:=67628691328
abbrev io:=16357786575
abbrev ir:=460175040
abbrev iu:=27315144000
abbrev iw:=1090785345
abbrev ix:=63265546240
abbrev iy:=16361718720
abbrev iz:=0x7ffffffffffffffffffffff
abbrev j2:=31625172800
abbrev j3:=23628087318
abbrev j4:=698616384
abbrev j5:=471643456
abbrev j6:=41439723558
abbrev j7:=385971671
abbrev j8:=66588503936
abbrev j9:=64340868800
abbrev jF:=13086229248
abbrev jG:=41439879168
abbrev jH:=0x820820820820820820
abbrev jI:=58902405120
abbrev jJ:=27924209664
abbrev jN:=51266718656
abbrev jP:=0x9e0dd15b01c05911a8248637a37e36da61d2122512cf1901cd28e3ce3115185574974d7
abbrev jQ:=289670208
abbrev jR:=0x20820820820820820820820
abbrev jV:=0x3dc54a04535d4cb6511d77e31454515d775d2cb8e341d58b00331b48960f1957a1
abbrev jW:=16515072
abbrev jZ:=0x51359638d4101da21919b29c25d2de66069f6217226e376406009f0211220e3164
abbrev ja:=46903593664
abbrev jb:=61615289408
abbrev je:=7029737604
abbrev jg:=7989150
abbrev jh:=738200364
abbrev ji:=45108166656
abbrev jj:=54526156800
abbrev jk:=2741045888
abbrev jl:=749912064
abbrev jm:=545392672
abbrev jn:=872628276
abbrev jo:=494143325
abbrev jp:=369188886
abbrev k0:=6923904
abbrev k3:=3670926
abbrev k5:=2724268672
abbrev k7:=7036029568
abbrev k9:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev kA:=65446874880
abbrev kB:=15270936576
abbrev kC:=10740040320
abbrev kD:=15270936590
abbrev kE:=29451202560
abbrev kF:=60541281280
abbrev kG:=58888249398
abbrev kH:=62292471424
abbrev kI:=53687299200
abbrev kJ:=65447116800
abbrev kK:=30072227584
abbrev kL:=32723558400
abbrev kM:=61683447104
abbrev kN:=2233928386592
abbrev kO:=258048
abbrev kT:=369098774
abbrev kU:=187433664
abbrev kW:=0x4ce51048d59154f5d21e022219f2a32612e469c084
abbrev kX:=0x55a6d40c22483ce86059971310128740d89f51b5de
abbrev kZ:=1048575
abbrev kb:=0x820820820820820
abbrev kd:=0x20820820820820820820820820820
abbrev kf:=0x7fffffffffffff
abbrev kg:=2080
abbrev kk:=954207744
abbrev kl:=971247168
abbrev km:=392000960
abbrev ko:=14176748352
abbrev kp:=38664145152
abbrev kq:=0x8638e36896cb74a70c6076482152572d62981931d40c51453d1451
abbrev kr:=15036056448
abbrev ks:=50163878784
abbrev kt:=56705664
abbrev ku:=25087967232
abbrev kv:=0x20820820820820820820820820
abbrev kw:=0x20820820820820820
abbrev kx:=323749056
abbrev ky:=528222175
abbrev kz:=443025024
abbrev l3:=559942148
abbrev l5:=479462777
abbrev l6:=603982116
abbrev l7:=9150170671482912
abbrev l8:=681576960
abbrev l9:=133152
abbrev lA:=443131520
abbrev lB:=170394240
abbrev lC:=453097152
abbrev lD:=7989120
abbrev lE:=460064448
abbrev lF:=255652800
abbrev lG:=766958400
abbrev lH:=0xa10e216401f060123
abbrev lK:=4294967295
abbrev lM:=7014973444
abbrev lN:=7012878980
abbrev lO:=6482379392
abbrev lP:=0x20820820820820820820820820820820
abbrev lQ:=6492783236
abbrev lR:=9865003339
abbrev lT:=0x85f0c13cd74c64870b6896c760a553
abbrev lU:=0xc185f6896c774c60a64870b3cd553
abbrev lV:=0x259649249249248e38e38e28a2861
abbrev lW:=0xc53d15576cb25d86364874c607689
abbrev lY:=352321557
abbrev lZ:=903089525
abbrev ld:=47256177408
abbrev le:=0x34d6590417df1c74d344d7591418df2c75d3
abbrev lf:=0x8c67c2885803844781
abbrev lg:=39258687744
abbrev lh:=47994374912
abbrev li:=64440241920
abbrev lj:=0x8c68037818448857c2
abbrev lk:=39258685476
abbrev ll:=25087967255
abbrev lm:=43160961066
abbrev ln:=24696157632
abbrev lp:=43150999850
abbrev lq:=63265312384
abbrev lr:=59978776000
abbrev lt:=26241180928
abbrev lu:=44711283264
abbrev lv:=23628088726
abbrev lw:=55616683200
abbrev lx:=42530245095
abbrev ly:=29451093696
abbrev lz:=251720640
abbrev m0:=25082033600
abbrev m1:=59978550775
abbrev m2:=10740040330
abbrev m4:=4032
abbrev m5:=0x209249249249249249218628a2
abbrev m8:=1573254
abbrev m9:=5858688
abbrev mA:=19332072576
abbrev mB:=57996438912
abbrev mC:=23628177408
abbrev mD:=53687296000
abbrev mE:=0x820820820820820820820820820
abbrev mF:=50163875886
abbrev mG:=27924211328
abbrev mH:=65431392000
abbrev mI:=45108169344
abbrev mJ:=60144455168
abbrev mK:=54539059200
abbrev mL:=53700201600
abbrev mM:=10740080640
abbrev mN:=15270993920
abbrev mO:=58902183990
abbrev mP:=23628178816
abbrev mQ:=15036113792
abbrev mR:=58902183936
abbrev mS:=20719939584
abbrev mT:=57996217728
abbrev mU:=44166807616
abbrev mV:=41875933671
abbrev mW:=61683447163
abbrev mX:=57797729600
abbrev mY:=57982283190
abbrev mZ:=57982062006
abbrev ma:=187433675
abbrev mb:=184550080
abbrev md:=511305600
abbrev mh:=40349206848
abbrev mi:=19629416448
abbrev mj:=22900985856
abbrev mk:=19327426578
abbrev ml:=39268122624
abbrev mm:=91542
abbrev mn:=49404182574
abbrev mo:=13089374208
abbrev mq:=21815623680
abbrev mr:=31625054016
abbrev ms:=23991508992
abbrev mt:=56707203072
abbrev mu:=32212379520
abbrev mv:=32220120960
abbrev mw:=30072112896
abbrev mx:=23997186048
abbrev my:=15032386432
abbrev mz:=21480161280
abbrev n0:=426086400
abbrev n1:=971476992
abbrev n2:=425985600
abbrev n3:=443025050
abbrev n4:=494262080
abbrev n5:=318846144
abbrev n6:=436315776
abbrev n7:=469804314
abbrev n8:=443131546
abbrev n9:=306709632
abbrev nS:=201327372
abbrev nT:=754977645
abbrev nU:=620759397
abbrev nV:=805503024
abbrev nW:=340787220
abbrev nX:=187432960
abbrev nY:=494260224
abbrev nZ:=238551950
abbrev nh:=0x820820820820
abbrev ni:=2736786048
abbrev nj:=7036029572
abbrev oB:=7456540
abbrev oC:=116508
abbrev oD:=5591061
abbrev oa:=822287424
abbrev oc:=117440967
abbrev od:=889412981
abbrev oe:=956538432
abbrev og:=971480640
abbrev p0:=13847808
abbrev p3:=16361779200
abbrev p4:=49085156160
abbrev p5:=24702092736
abbrev p6:=24702092759
abbrev p7:=25088062912
abbrev pA:=66537656128
abbrev pB:=30541874944
abbrev pC:=29451091968
abbrev pD:=10907811840
abbrev pE:=0x6e266076472361f6a1
abbrev pF:=45812812416
abbrev pG:=0x823923924924921862
abbrev pH:=25088061440
abbrev pI:=58888028214
abbrev pJ:=33636996
abbrev pK:=40802191782
abbrev pL:=45801799722
abbrev pM:=61083749888
abbrev pN:=61069069824
abbrev pO:=44722031168
abbrev pP:=15036056462
abbrev pQ:=0x15204e11108f0d000d
abbrev pR:=11995710144
abbrev pS:=0x44d7591418df2c75d3
abbrev pT:=25087968704
abbrev pU:=11995710155
abbrev pV:=46892321515
abbrev pW:=61606114368
abbrev pX:=44234965312
abbrev pY:=16110060480
abbrev pZ:=0x7591418df44d2c75d3
abbrev ps:=47994372096
abbrev pt:=40349204480
abbrev pu:=56720621568
abbrev pv:=52958594368
abbrev px:=49085153280
abbrev py:=51875291136
abbrev qU:=0x463524d865e1cc7e4
abbrev qW:=0xc53d15576dd24b863
abbrev r3:=4852811776
abbrev r4:=5453905920
abbrev r5:=7012958208
abbrev r6:=6543114246
abbrev r7:=2734754432
abbrev r8:=7031753344
abbrev r9:=6494880384
abbrev rY:=262143
abbrev rZ:=1022365500
abbrev sc:=9866838336
abbrev sd:=7516193223
abbrev se:=1039404864
abbrev tP:=3146508
abbrev tQ:=6374020
abbrev tR:=1615130
abbrev tS:=6923930
abbrev vR:=637534246
abbrev vS:=100687878
abbrev vT:=403485760
abbrev vU:=436209306
abbrev vV:=443129856
abbrev vW:=0x3fffffffffffff
abbrev vX:=906190902
abbrev vY:=954437120
abbrev vZ:=352407573
abbrev a1:=inpA 3063
abbrev a2:=inpA 2314
abbrev a3:=inpA 504
abbrev a4:=inpA 1428
abbrev a5:=inpA 394
abbrev a6:=inpA 2322
abbrev a7:=inpA 1234
abbrev a8:=inpA 2744
abbrev a9:=inpA 154
abbrev aA:=inpA 3959
abbrev aB:=inpA 2043
abbrev aC:=inpA 3575
abbrev aD:=inpA 3807
abbrev aE:=inpA 3551
abbrev aF:=inpA 4029
abbrev aG:=inpA 3581
abbrev aH:=inpA 2039
abbrev aI:=inpA 792
abbrev aJ:=inpA 786
abbrev aK:=inpA 2898
abbrev aL:=inpA 3070
abbrev aM:=inpA 2834
abbrev aN:=inpA 906
abbrev aO:=inpA 3579
abbrev aP:=inpA 3831
abbrev aQ:=inpA 3963
abbrev aR:=inpA 4030
abbrev aS:=inpA 3069
abbrev aT:=inpA 3951
abbrev aU:=inpA 3965
abbrev aV:=inpA 3837
abbrev aW:=inpA 1318
abbrev aX:=inpA 2216
abbrev aY:=inpA 2448
abbrev aZ:=inpA 1285
abbrev ad:=inpA 4063
abbrev ae:=inpA 3583
abbrev af:=inpA 3967
abbrev ag:=inpA 2047
abbrev ah:=inpA 4087
abbrev ai:=inpA 4079
abbrev aj:=inpA 4094
abbrev ak:=inpA 4093
abbrev al:=inpA 3839
abbrev an:=inpA 2015
abbrev ao:=inpA 3071
abbrev ap:=inpA 3935
abbrev aq:=inpA 4091
abbrev ar:=inpA 4031
abbrev au:=inpA 1106
abbrev aw:=inpA 2031
abbrev ax:=inpA 2045
abbrev ay:=inpA 3567
abbrev az:=inpA 3039
abbrev b2:=inpA 3930
abbrev b3:=inpA 3612
abbrev b4:=inpA 1292
abbrev b5:=inpA 1246
abbrev b6:=inpA 1422
abbrev b7:=inpA 1420
abbrev b8:=inpA 1423
abbrev b9:=inpA 990
abbrev bA:=inpA 3850
abbrev bB:=inpA 1676
abbrev bC:=inpA 219
abbrev bD:=inpA 218
abbrev bE:=inpA 3348
abbrev bF:=inpA 1679
abbrev bG:=inpA 1494
abbrev bH:=inpA 1624
abbrev bI:=inpA 1948
abbrev bJ:=inpA 3333
abbrev bK:=inpA 1844
abbrev bL:=inpA 3077
abbrev bM:=inpA 1157
abbrev bN:=inpA 1818
abbrev bO:=inpA 216
abbrev bP:=inpA 1415
abbrev bQ:=inpA 1429
abbrev bR:=inpA 2953
abbrev bS:=inpA 922
abbrev bT:=inpA 726
abbrev bU:=inpA 1874
abbrev bV:=inpA 1882
abbrev bW:=inpA 778
abbrev bX:=inpA 3508
abbrev bY:=inpA 1694
abbrev bZ:=inpA 1871
abbrev bd:=inpA 3484
abbrev bf:=inpA 1239
abbrev bg:=inpA 1780
abbrev bh:=inpA 2232
abbrev bi:=inpA 921
abbrev bj:=inpA 1548
abbrev bk:=inpA 1974
abbrev bl:=inpA 1419
abbrev bn:=inpA 2046
abbrev bo:=inpA 3582
abbrev bp:=inpA 2835
abbrev bq:=inpA 1169
abbrev br:=inpA 2826
abbrev bs:=inpA 1105
abbrev bt:=inpA 1304
abbrev bu:=inpA 3252
abbrev bv:=inpA 1449
abbrev bw:=inpA 2842
abbrev bx:=inpA 3418
abbrev bz:=inpA 3838
abbrev c2:=[(lC,9)]
abbrev c3:=inpA 3674
abbrev c4:=inpA 2993
abbrev c5:=inpA 1724
abbrev c6:=inpA 3262
abbrev c7:=inpA 3542
abbrev c8:=inpA 3513
abbrev c9:=inpA 2074
abbrev cA:=inpA 3067
abbrev cB:=inpA 1357
abbrev cC:=inpA 2674
abbrev cD:=inpA 3966
abbrev cE:=inpA 1204
abbrev cF:=[(jo,11)]
abbrev cG:=inpA 1370
abbrev cH:=inpA 2904
abbrev cI:=inpA 2484
abbrev cJ:=inpA 3349
abbrev cK:=inpA 2010
abbrev cL:=inpA 1958
abbrev cM:=inpA 3676
abbrev cN:=inpA 3610
abbrev cO:=inpA 2464
abbrev cP:=inpA 432
abbrev cQ:=[(mv,8),(pB,8),(32723435520,7),(mw,7),(kr,7),(kz,6),(23628088704,6),(mx,6),(27924104832,6),(kB,6),(jF,5),(mo,5),(21480080640,5),(mq,5),(my,5),(kC,5),(12888048384,5),(pD,4),(mA,4)]
abbrev cR:=inpA 2234
abbrev cS:=inpA 210
abbrev cT:=inpA 1691
abbrev cU:=inpA 1690
abbrev cV:=[(md,10),(ir,10)]
abbrev cW:=[(ku,9)]
abbrev cX:=inpA 1521
abbrev cY:=inpA 1933
abbrev cZ:=inpA 1276
abbrev ca:=inpA 1564
abbrev cb:=inpA 1941
abbrev cc:=inpA 2014
abbrev cd:=inpA 1183
abbrev ce:=inpA 1846
abbrev cf:=inpA 3509
abbrev cg:=inpA 2728
abbrev ch:=inpA 2734
abbrev ci:=inpA 1170
abbrev cj:=inpA 3900
abbrev ck:=inpA 3384
abbrev cl:=inpA 651
abbrev cm:=inpA 2650
abbrev cn:=inpA 4023
abbrev co:=inpA 4015
abbrev cp:=inpA 4027
abbrev cq:=inpA 3999
abbrev cr:=inpA 2353
abbrev cs:=inpA 1510
abbrev ct:=inpA 2481
abbrev cu:=inpA 2995
abbrev cv:=inpA 1807
abbrev cw:=inpA 2866
abbrev cx:=inpA 3823
abbrev cy:=inpA 3835
abbrev cz:=inpA 3055
abbrev d0:=[(mo,5),(r4,5),(ml,5),(pt,4)]
abbrev d1:=[(mh,7),(r4,5),(21480080640,5),(mq,5),(kp,5),(ml,5),(5452595520,5),(lg,5),(56922213696,7),(57811402752,7),(55848209664,8)]
abbrev d2:=[(56922213696,7),(57811402752,7),(mh,7),(5452595520,5),(kp,5),(ml,5),(lg,5),(r4,5),(21480080640,5),(mq,5),(pt,4)]
abbrev d3:=[(ms,6),(mt,6),(jG,6),(jj,6)]
abbrev d4:=[(426088000,9),(nY,9),(357912597,9),(jo,10),(486659933,10),(n0,7),(357912576,7),(153391104,5),(151032384,5),(jQ,5),(289669137,5),(85196805,5),(85217280,5),(285283392,5),(285282321,5),(83906565,5),(oB,8)]
abbrev d5:=[(15732540,9),(nT,9),(lZ,10),(jo,10),(11537196,7),(jh,7),(9439524,5),(nS,5),(nW,5),(613416996,5)]
abbrev d6:=[(mw,7)]
abbrev d7:=[(n0,6),(iY,6)]
abbrev d8:=inpA 1784
abbrev d9:=inpA 2416
abbrev dA:=inpA 1482
abbrev dB:=inpA 1483
abbrev dC:=[(l8,5),(ij,6),(pO,7),(lu,5),(j4,7)]
abbrev dD:=inpA 1470
abbrev dE:=[(ir,10)]
abbrev dF:=inpA 1880
abbrev dG:=[(lE,9)]
abbrev dH:=inpA 850
abbrev dI:=inpA 1398
abbrev dJ:=inpA 1672
abbrev dK:=inpA 1946
abbrev dL:=inpA 986
abbrev dM:=inpA 970
abbrev dN:=[(738377728,5)]
abbrev dO:=inpA 2449
abbrev dP:=[(i0,7),(mh,7),(jF,5),(5452595520,5),(pt,4)]
abbrev dQ:=[(419534400,8),(218157888,8),(ko,8),(iN,7),(mj,7)]
abbrev dR:=[(13634868,8),(357826581,8),(886046772,8),(nT,9),(nU,7),(834931776,7),(lZ,11)]
abbrev dS:=[(55834578176,5),(47982837760,5)]
abbrev dT:=[(55848209664,8),(ps,8),(65431146240,8),(55834578176,5),(56706990080,5)]
abbrev dU:=[(rZ,11)]
abbrev dV:=[(15036055566,6)]
abbrev dW:=[(55848209664,8),(pu,8),(mh,7),(ml,5),(55834578176,5),(lg,5),(56706990080,5),(53448281152,7),(kp,5)]
abbrev dX:=[(ld,7),(i0,7),(mo,5),(kp,5),(ml,5),(jF,5)]
abbrev dY:=[(5452595520,5),(jF,5)]
abbrev dZ:=[(ko,6)]
abbrev da:=inpA 1558
abbrev db:=inpA 1554
abbrev dc:=inpA 3388
abbrev de:=inpA 3998
abbrev df:=inpA 1959
abbrev dg:=inpA 626
abbrev dh:=inpA 1402
abbrev di:=inpA 2675
abbrev dj:=inpA 627
abbrev dk:=inpA 1520
abbrev dl:=inpA 2531
abbrev dm:=inpA 344
abbrev dn:=inpA 1750
abbrev dp:=inpA 3314
abbrev dq:=inpA 3260
abbrev dr:=inpA 1526
abbrev ds:=[(lr,11)]
abbrev dt:=inpA 2714
abbrev du:=inpA 3742
abbrev dv:=inpA 2465
abbrev dw:=inpA 2324
abbrev dx:=inpA 600
abbrev dy:=inpA 860
abbrev dz:=inpA 2906
abbrev e0:=inpA 2737
abbrev e1:=[(pN,4)]
abbrev e2:=[(ix,9),(kH,9),(lq,9),(61083979264,9),(lA,8),(pF,8),(mG,8),(mJ,7),(pM,7),(ij,7),(jj,6),(kk,6),(kz,6),(k0,6),(iY,6),(27924104832,6),(jJ,6),(vV,6),(n6,6),(27917395584,6),(mK,6),(mL,6),(kI,6),(939757056,6),(63250108032,5),(ji,5),(kC,5),(lB,5),(l8,5),(6391296,5),(715653120,5),(pN,4),(mi,4),(pD,4),(mA,4)]
abbrev e3:=[(jJ,7),(iY,7),(mK,6),(jj,6),(ij,6)]
abbrev e4:=[(ix,10)]
abbrev e5:=[(mL,7),(kI,7),(k0,7),(mJ,8),(mG,8),(mD,5)]
abbrev e6:=[(kH,10)]
abbrev e7:=[(jJ,8)]
abbrev e8:=[(kH,9),(lq,9),(lA,8),(mG,8),(mJ,7),(pM,7),(jJ,7),(jj,6),(kk,6),(kz,6),(k0,6),(ij,6),(iY,6),(27924104832,6),(vV,6),(n6,6),(27917395584,6),(mK,6),(mL,6),(kI,6),(939757056,6),(63250108032,5),(kC,5),(mM,5),(pN,4),(mi,4),(pD,4),(mA,4)]
abbrev e9:=inpA 3642
abbrev eA:=inpA 3505
abbrev eB:=[(ij,6),(15036055566,6),(kB,6),(mF,7),(41449685030,7)]
abbrev eC:=inpA 3001
abbrev eD:=inpA 1692
abbrev eE:=[(oC,7),(n6,7),(mm,7)]
abbrev eF:=[(kT,5)]
abbrev eG:=[(oC,8)]
abbrev eH:=[(mm,8)]
abbrev eI:=[(mm,7),(234881934,6),(234939264,6),(n6,6),(oC,7),(49932,5)]
abbrev eJ:=[(lD,8),(lE,8),(lA,8),(n4,9),(lF,9),(234939264,6),(m9,6),(3728256,6),(374956032,6),(kx,6),(n2,6),(n5,6),(n0,6),(kz,6),(n6,6),(k0,6),(km,10)]
abbrev eK:=[(lD,8),(lE,8),(lA,8),(n4,9),(lF,9),(234939264,6),(m9,6),(3728256,6),(374956032,6),(kx,6),(n2,6),(n5,6),(n0,6),(kz,6),(n6,6),(k0,6),(ir,10)]
abbrev eL:=[(lD,8),(lE,8),(lA,8),(n4,9),(lF,9),(m9,6),(3728256,6),(374956032,6),(kx,6),(n2,6),(n5,6),(n0,6),(kz,6),(n6,6),(k0,6)]
abbrev eM:=[(lA,8),(tS,7),(n3,7)]
abbrev eN:=[(jQ,5)]
abbrev eO:=[(kx,7),(374956032,6),(m9,6),(357913920,7)]
abbrev eP:=[(mG,8),(lA,8),(pF,8),(61083979264,9),(ix,9),(kC,5),(lB,5),(715653120,5),(l8,5),(27917395584,6),(n6,6),(jJ,6),(iY,6),(ix,10)]
abbrev eQ:=[(ib,8),(jp,6),(jn,6),(j6,6),(pI,7),(vR,4),(vX,7)]
abbrev eR:=[(i0,6)]
abbrev eS:=inpA 3477
abbrev eT:=[(pK,6),(234881934,6),(15032386446,6),(i0,6),(jh,6),(j6,6),(ks,7),(mF,7),(2860,4),(lg,4),(38654708004,4),(vR,4),(pL,4),(47982840620,7),(ks,8)]
abbrev eU:=[(234881934,6),(jh,6),(ks,7),(j6,7)]
abbrev eV:=[(lg,4)]
abbrev eW:=[(15267267456,5),(41439725952,5)]
abbrev eX:=[(234881934,6),(15032386446,6),(j6,6),(ks,7)]
abbrev eY:=[(pK,6),(234881934,6),(15032386446,6),(i0,6),(jh,6),(j6,6),(ks,7),(mF,7),(2860,4),(lg,4),(38654708004,4),(vR,4),(pL,4),(47982840620,7),(jh,7)]
abbrev eZ:=[(pK,6),(234881934,6),(15032386446,6),(i0,6),(jh,6),(j6,6),(mF,7),(2860,4),(lg,4),(pL,4)]
abbrev ea:=inpA 696
abbrev eb:=inpA 405
abbrev ec:=[(ij,7),(l8,5),(kC,5)]
abbrev ed:=[(lh,9),(kr,7),(ks,8),(kC,5),(i5,5),(ij,6),(kB,6)]
abbrev ee:=[(kU,7)]
abbrev ef:=[(kU,7),(187478720,8),(lA,8),(iG,5),(mb,5),(104000,5),(6391296,5),(lB,5),(n0,6),(nX,5),(n2,6),(lC,9)]
abbrev eg:=[(kU,7),(187478720,8),(lA,8),(iG,5),(mb,5),(104000,5),(6391296,5),(lB,5),(n0,6),(nX,5),(n2,6),(426088000,9)]
abbrev eh:=[(kU,7),(lA,8),(iG,5),(mb,5),(104000,5),(6391296,5),(lB,5),(n0,6),(nX,5),(n2,6)]
abbrev ei:=[(1820,5),(3670030,5)]
abbrev ej:=[(oC,7),(7866270,8),(3728256,6),(k0,7)]
abbrev ek:=[(kz,6),(vU,4)]
abbrev el:=inpA 1678
abbrev em:=[(ms,7),(jG,7),(mD,5)]
abbrev en:=[(oC,7),(7456512,7),(7866270,8),(7454720,5),(3727360,5),(3670030,5),(6391296,5),(3728256,6),(7341852,6),(tS,7),(7454748,6),(lD,9)]
abbrev eo:=[(oB,8),(7866270,8),(lD,8),(tS,7),(oC,7),(7456512,7),(mm,6),(k0,6),(m9,6),(3728256,6),(7341852,6),(7454748,6),(k3,6),(6391296,5),(1820,5),(3670030,5),(7454720,5),(3727360,5)]
abbrev ep:=[(k0,7),(k3,6),(3728256,6),(7341852,6),(6817408,5),(49932,5),(oC,7),(5858710,9)]
abbrev er:=[(n4,10),(ir,10)]
abbrev es:=[(lz,9),(lC,9)]
abbrev et:=[(nY,9)]
abbrev eu:=[(lz,9)]
abbrev ev:=[(ij,6),(kB,6),(j6,7)]
abbrev ew:=[(mF,7),(ij,7),(3670030,5)]
abbrev ex:=[(15036055566,6),(mF,7),(613416996,5),(r6,5)]
abbrev ey:=[(mo,5),(pD,4)]
abbrev ez:=[(ij,6),(mF,7),(ml,5),(mn,7),(kD,8)]
abbrev f0:=[(m1,10),(kG,9),(mY,9),(m0,9),(25082032151,9),(lx,9),(42530404800,9),(ib,8),(57982283136,8),(25082032128,8),(ln,7),(pI,7),(vX,7),(mV,7),(mZ,7),(41876093376,7),(nU,7),(oc,7),(mh,6),(jn,6),(mj,6),(jj,6),(mm,6),(jp,6),(jG,6),(ms,6),(mt,6),(j6,6),(n5,6),(kI,6),(pK,6),(mS,6),(oa,6),(vZ,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(sd,5),(l6,5),(r6,5),(mi,4),(vR,4),(pt,4),(lg,4),(vS,4),(lk,4),(38654708004,4)]
abbrev f1:=[(25082032128,8),(lx,9),(mS,6),(jn,7),(83906565,5),(jG,7)]
abbrev f2:=[(mY,10)]
abbrev f3:=[(lw,10)]
abbrev f4:=[(kG,9),(mY,9),(m0,9),(25082032151,9),(lx,9),(42530404800,9),(ib,8),(57982283136,8),(25082032128,8),(ln,7),(pI,7),(vX,7),(mV,7),(mZ,7),(41876093376,7),(mh,6),(nU,6),(jn,6),(mj,6),(jj,6),(mm,6),(jp,6),(jG,6),(ms,6),(mt,6),(j6,6),(n5,6),(kI,6),(pK,6),(mS,6),(oa,6),(oc,6),(vZ,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(sd,5),(mi,4),(vR,4),(pt,4),(lg,4),(vS,4),(lk,4),(38654708004,4)]
abbrev f5:=[(511303680,9),(ir,10),(j7,10),(jI,10),(32220120990,10),(j9,11),(59992968640,11),(jN,11),(67612438462,12)]
abbrev f6:=[(jl,8),(mT,9),(56720834560,9),(ix,10)]
abbrev f7:=[(7633661952,7),(mN,8),(mM,5),(11814043648,5),(7633633280,5),(kB,6)]
abbrev f8:=[(kk,7)]
abbrev f9:=[(p0,8),(55834791168,8),(kl,9),(lG,10),(1022365440,8),(oe,8)]
abbrev fA:=[(46892321472,7),(kC,5),(kU,6),(11998593024,6)]
abbrev fB:=[(i7,8),(16357786560,8),(46892321472,7),(50175934464,8),(ks,7),(ja,9),(42540468672,8),(238551040,5),(ji,5),(kU,6),(kr,6),(i7,9)]
abbrev fC:=[(kr,7),(pY,8),(my,5),(kC,5),(5452595520,5),(jF,5),(7633633280,5),(r4,5),(mo,5),(11998593024,6),(kB,6),(12888048384,5),(i7,9)]
abbrev fD:=[(kr,7),(my,5),(kC,5),(7633633280,5),(i7,8),(16357786560,8)]
abbrev fE:=[(kr,7),(pY,8),(my,5),(5452595520,5),(jF,5),(7633633280,5),(r4,5),(mo,5),(11998593024,6),(kB,6),(12888048384,5)]
abbrev fF:=[(i7,8),(16357786560,8),(46892321472,7),(50175934464,8),(ks,7),(ja,9),(42540468672,8),(238551040,5),(ji,5),(kU,6),(kr,6),(iy,10)]
abbrev fG:=[(16106128335,7),(16357785615,7),(ko,6),(my,5),(7633633280,5)]
abbrev fH:=[(oc,6),(16106128335,7),(16357785615,7),(218104640,5)]
abbrev fI:=[(oc,6),(234881934,6),(16106128335,7),(16357785615,7),(pU,6),(16357786560,8)]
abbrev fJ:=[(234881934,6),(16106128335,7),(16357785615,7),(mb,5)]
abbrev fK:=[(15032386446,6),(7633633287,6),(oc,6),(234881934,6),(184550091,5)]
abbrev fL:=inpA 1011
abbrev fM:=inpA 483
abbrev fN:=[(ja,9),(iy,9),(42540468672,8),(i7,8),(16357786560,8),(50175934464,8),(ks,7),(pO,7),(46892321472,7),(42530245056,7),(7635468736,6),(i0,6),(mh,6),(j4,6),(kr,6),(ij,6),(kB,6),(kU,6),(11998593024,6),(15267267456,5),(41439725952,5),(pR,5),(7633633728,5),(lu,5),(40812153216,5),(7635468288,5),(11814044352,5),(ji,5),(kC,5),(238551040,5),(11814043648,5),(119275968,4),(7518028224,4),(pt,4),(lg,4),(pD,4)]
abbrev fO:=[(511303680,9),(j9,11),(59992968640,11),(jN,11)]
abbrev fP:=[(mX,10),(od,10)]
abbrev fQ:=[(jj,7),(oa,7),(n5,7),(mS,7),(kI,7)]
abbrev fR:=[(lw,10),(mY,9),(od,9),(jp,6),(pI,7),(mZ,7),(kG,9),(j7,9)]
abbrev fS:=[(mX,10),(j7,10)]
abbrev fT:=inpA 2547
abbrev fU:=inpA 1365
abbrev fV:=[(j7,10),(kG,9),(mY,9),(m0,9),(25082032151,9),(lx,9),(42530404800,9),(ib,8),(57982283136,8),(25082032128,8),(ln,7),(pI,7),(vX,7),(42530245056,7),(mV,7),(mZ,7),(41876093376,7),(ms,7),(mh,6),(nU,6),(jn,6),(mj,6),(jj,6),(mm,6),(jp,6),(jG,6),(mt,6),(j6,6),(n5,6),(kI,6),(pK,6),(mS,6),(oa,6),(oc,6),(vZ,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(7633633728,5),(sd,5),(kT,5),(mD,5),(79040,5),(mi,4),(vR,4),(pt,4),(lg,4),(vS,4),(lk,4),(38654708004,4)]
abbrev fW:=[(mL,7),(mK,7),(pM,7),(pN,4),(27924104832,6)]
abbrev fX:=[(lx,10)]
abbrev fY:=[(m1,11)]
abbrev fZ:=[(nU,7),(oc,7),(pI,7),(mZ,7)]
abbrev fa:=inpA 2682
abbrev fb:=[(mx,8),(lD,9),(kK,9),(mG,8)]
abbrev fc:=[(kB,8),(lD,9),(mG,9),(kK,8)]
abbrev fd:=[(mt,7),(56706990080,5),(i5,5),(jj,6)]
abbrev fe:=[(817892352,5),(l8,5)]
abbrev ff:=[(kk,8)]
abbrev fg:=[(lD,9),(kK,9),(mP,9),(kL,10),(kB,7),(mv,8),(kz,7)]
abbrev fh:=[(kz,8),(mQ,9),(kL,10),(23997276160,8)]
abbrev fj:=inpA 939
abbrev fk:=inpA 2467
abbrev fl:=[(lD,8),(mG,8),(mu,8),(kK,8),(mP,8),(mv,8),(mQ,8),(32220241920,8),(iN,6),(mw,6),(k0,6),(kr,6),(23628088704,6),(27924104832,6),(m9,6),(3728256,6),(jJ,6),(27917395584,6),(15036112896,6),(30072225792,6),(mA,4)]
abbrev fm:=[(mN,9),(md,10),(32220243840,10),(i6,10),(kz,7),(kB,7),(kK,8),(mG,8),(23997276160,8),(mA,5),(mM,5),(mq,5),(19634061312,5),(mo,5),(vV,6),(jJ,6)]
abbrev fn:=[(li,9),(i6,10),(50175937408,10),(mB,10),(67628687360,11),(67612438400,11),(hG,11),(ld,7),(mN,8),(mu,8),(lq,9),(kJ,9),(i5,5),(jF,5),(ml,5),(mM,5),(kp,5),(my,5),(27917395584,6),(15036112896,6),(30072225792,6),(23628088704,6),(64440483840,7),(j8,12)]
abbrev fo:=[(67628687360,11),(67612438400,11),(hG,11),(i6,10),(50175937408,10),(mB,10),(jI,10),(kL,10),(32220243840,10),(lq,9),(kJ,9),(kA,9),(kH,9),(49404373888,9),(50164067200,9),(50176122880,9),(li,9),(lh,9),(mN,8),(mu,8),(ib,8),(lA,8),(ks,8),(lD,8),(mG,8),(kK,8),(mP,8),(mv,8),(mQ,8),(23997276160,8),(32220241920,8),(57982283136,8),(pB,8),(64440483840,7),(32723435520,7),(mJ,7),(pM,7),(ld,7),(i0,7),(mw,7),(kr,7),(mC,7),(jJ,7),(27917395584,6),(15036112896,6),(30072225792,6),(23628088704,6),(iN,6),(jj,6),(jG,6),(ms,6),(mt,6),(kk,6),(kz,6),(k0,6),(mx,6),(ij,6),(i5,5),(jF,5),(ml,5),(mM,5),(kp,5),(my,5)]
abbrev fp:=[(pR,5)]
abbrev fq:=[(ku,8),(5768576,5),(kx,6),(7633633728,5)]
abbrev fr:=[(pR,5),(184550091,5)]
abbrev fs:=[(46892321472,7),(pU,6),(184550091,5)]
abbrev ft:=[(lC,8),(46892321472,7),(29444126400,9),(46892497600,8),(79040,5),(mD,5),(436314112,5),(kI,6),(27917395584,6),(n5,6),(n6,6),(pR,5),(mS,6),(jj,6),(lC,9)]
abbrev fu:=[(29444126400,9),(46892497600,8),(lC,8),(46892321472,7),(jj,6),(n5,6),(n6,6),(27917395584,6),(kI,6),(mS,6),(oa,6),(939757056,6),(63250108032,5),(pR,5),(lu,5),(688036416,5),(mD,5),(79040,5),(436314112,5),(pN,4),(mi,4)]
abbrev fv:=[(42530245056,7),(7635468736,6),(40812153216,5),(7635468288,5)]
abbrev fw:=inpA 1683
abbrev fx:=inpA 3634
abbrev fy:=[(pT,9),(42540468672,8),(ku,8),(mR,8),(mT,8),(42530245056,7),(7635468736,6),(mh,6),(kx,6),(23628088704,6),(mx,6),(mK,6),(mL,6),(20724842496,6),(41439725952,5),(7633633728,5),(40812153216,5),(7635468288,5),(5768576,5),(4981952,5),(119275968,4),(7518028224,4),(pt,4),(lg,4),(mA,4)]
abbrev fz:=[(pR,5),(7633633728,5),(15267267456,5)]
abbrev g0:=[iI,hY,iw,h6,hX,ie,m4,63,il]
abbrev g1:=[iI,hY,iw,h6,hX,ie,63,il]
abbrev g3:=[hY,iw,h6,hX,ie,jW,il]
abbrev g4:=[iI,hY,iw,h6,ie,kO,m4,jW]
abbrev g5:=[iI,hY,h6,hX,il]
abbrev g9:=[iI,hY,iw,h6,hX,63,il]
abbrev gA:=[(mv,8),(31146116928,8),(528222144,9),(iy,9),(16106128320,6),(32212256640,6),(ko,6),(22906406208,7),(31632656192,10)]
abbrev gB:=[(lE,8),(mv,8),(iy,9),(6817408,5),(mb,5),(my,5),(n2,6),(mw,6)]
abbrev gC:=[(ly,10),(iy,10)]
abbrev gD:=[(iy,10),(i6,10)]
abbrev gE:=[(i7,9)]
abbrev gF:=inpA 1786
abbrev gG:=[(i6,9),(iy,9),(ly,9),(lE,8),(mv,8),(pC,7),(32723435520,7),(n2,7),(kx,6),(kz,6),(mw,6),(kr,6),(23628088704,6),(mx,6),(27924104832,6),(kB,6),(kU,6),(20724842496,6),(11998593024,6),(7635468288,5),(11814044352,5),(iG,5),(218104640,5),(119275968,4),(7518028224,4),(pD,4),(mA,4)]
abbrev gH:=[(lE,8),(mv,8),(ly,9),(i6,9),(iy,9),(kz,6),(kx,6),(20724842496,6),(mx,6),(kU,6),(kB,6),(n2,6),(27924104832,6),(23628088704,6),(kr,6),(mw,6),(7635468288,5),(119275968,4),(7518028224,4),(31632656192,10)]
abbrev gI:=[(lE,8),(mv,8),(ku,8),(16357786560,8)]
abbrev gJ:=[(lE,8),(mv,8),(ly,9),(i6,9),(iy,9),(kz,6),(kx,6),(20724842496,6),(mx,6),(kU,6),(kB,6),(n2,6),(27924104832,6),(23628088704,6),(kr,6),(mw,6),(7635468288,5),(119275968,4),(7518028224,4)]
abbrev gK:=inpA 2042
abbrev gL:=[(gW,12),(g2,11),(67628687360,11),(1039654720,11),(gS,11),(33806219200,11),(33814343680,11),(903306560,10),(mH,10),(32220243840,10),(mX,10),(og,10),(49404373888,9),(ja,9),(42530404800,9),(50164067200,9),(50176122880,9),(lG,9),(kA,9),(i6,9),(n4,9),(lF,9),(ix,9),(kH,9),(lq,9),(kJ,9),(iy,9),(m0,9),(62159822400,9),(ly,9),(51254397888,9),(55848422656,9),(56720834560,9),(1022607360,9),(i1,8),(oe,8),(ib,8),(lA,8),(lD,8),(kl,8),(lE,8),(mG,8),(mu,8),(kK,8),(mP,8),(mv,8),(mQ,8),(23997276160,8),(32220241920,8),(57982283136,8),(kk,7),(mL,6),(kI,6),(jG,6),(11717376,6),(620910912,6),(55834578176,5),(886046720,5),(738377728,5),(47982837760,5),(203840,5),(939753472,5),(l8,5)]
abbrev gM:=[(p0,8)]
abbrev gN:=[(15978240,9),(se,10),(lG,10),(gW,12),(67612438462,12),(gV,12),(kk,7),(oe,8),(mZ,8),(hH,14)]
abbrev gO:=[(67612438462,12),(gW,12),(gV,12),(67628687360,11),(511305630,11),(1039654720,11),(gS,11),(33806219200,11),(33814343680,11),(g2,11),(32220243840,10),(lx,9),(ik,9),(766774125,9),(kA,9),(494260253,9),(lF,9),(ic,9),(50176122880,9),(ll,9),(57996217782,9),(lG,9),(i6,9),(n4,9),(kH,9),(lq,9),(kG,9),(mO,9),(kJ,9),(iy,9),(mY,9),(m0,9),(25082032151,9),(42530404800,9),(49404373888,9),(50164067200,9),(io,9),(ly,9),(ib,8),(mG,8),(mP,8),(mQ,8),(oB,8),(pP,8),(lE,8),(lA,8),(lD,8),(kl,8),(41876093376,7),(620910912,6),(mw,6),(vZ,6),(jh,6),(11998593024,6),(216372,6),(kx,6),(mL,6),(20724842496,6),(mh,6),(7633633287,6),(oa,6),(iN,6),(184550091,5)]
abbrev gX:=[hY,iw,h6,h5,hX,ie,kO,jW,il]
abbrev gZ:=[hY,iw,h6,h5,hX,ie,jW,il]
abbrev ga:=[(i1,9)]
abbrev gb:=[(1022607360,9),(oe,9),(mB,10),(lG,10),(mH,10),(p0,7)]
abbrev gc:=[(im,13)]
abbrev ge:=[(939753472,5),(jj,6)]
abbrev gf:=[(oe,8),(63250345600,9),(939753472,5),(687868480,5),(jj,6),(oa,6)]
abbrev gg:=[(i1,8)]
abbrev gh:=[(886259712,8),(j9,11),(jG,7),(j4,7),(51254397888,9),(kA,9),(ml,5),(i5,5),(886046720,5),(613564416,5)]
abbrev gi:=[(lv,8),(p5,7),(24702091287,7),(sd,5)]
abbrev gj:=[(l8,5),(ij,6),(pO,7),(lu,5)]
abbrev gk:=[(og,10),(iY,7),(kH,9),(ix,9),(62159822400,9),(ja,9),(lq,9),(jj,6),(mL,6),(53448281152,7),(mJ,7)]
abbrev gl:=[(lC,9),(kH,10)]
abbrev gm:=[(ix,10),(ir,10)]
abbrev gn:=[(22906490880,9),(m0,9),(km,9),(kx,6),(n5,6),(117469632,6),(ln,7)]
abbrev gp:=[(29451204288,11)]
abbrev gq:=[(hG,11)]
abbrev gr:=[(426088000,9)]
abbrev gt:=[(og,10)]
abbrev gu:=[(kl,8),(lE,8),(mG,8),(lA,8),(lq,9),(kI,6),(jj,6),(ij,6),(oa,6),(939757056,6),(mS,6),(20724842496,6),(kU,6),(27917395584,6),(vV,6),(lu,5),(688036416,5),(11814044352,5)]
abbrev gv:=[(ku,9),(i7,9)]
abbrev gw:=[(kl,9)]
abbrev gx:=[(33294124992,10)]
abbrev gy:=[(mv,9)]
abbrev gz:=[(kC,5)]
abbrev h7:=[hY,iw,ie,kO,m4,jW]
abbrev h8:=[iI,hY,iw,h5,ie,m4,jW,il]
abbrev h9:=[hY,iw,h6,h5,jW]
abbrev hB:=[hY,iw,h6,hX,ie,il]
abbrev hC:=[hY,iw,h6,h5,hX,ie,kO,m4,jW,il]
abbrev hI:=[iI,hY,iw,h6,hX,ie,kO,m4,63,il]
abbrev hJ:=[iI,hY,iw,h6,h5,ie,m4,jW,il]
abbrev hO:=[iI,hY,h6,hX,63,il]
abbrev hQ:=[hY,h5,ie,m4,jW,il]
abbrev hW:=[iI,hY,iw,h6,h5,ie,kO,m4,jW]
abbrev hZ:=[hY,iw,h6,hX,il]
abbrev hk:=[hY,iw,h5,ie,m4,jW,il]
abbrev i4:=[hY,iw,h5,hX]
abbrev i8:=[hY,h6,h5,hX]
abbrev iA:=[hY,hX]
abbrev iB:=[63,m4,kO,jW,ie,il,iw,h6,iI,h5,hY,hX]
abbrev iD:=[hY]
abbrev iF:=[ie,m4,jW,il]
abbrev iJ:=[m4,jW]
abbrev iK:=[63,m4,kO,jW,ie,il,iw,iI,h5,hY,hX]
abbrev iL:=[hY,iw,hX]
abbrev iM:=[hY,h6,hX]
abbrev iO:=[hX]
abbrev iP:=[iw,h6,il]
abbrev iR:=[63,kO,jW,ie,il,iw,h6,iI,h5,hY]
abbrev iT:=[kO,m4,jW,il]
abbrev iU:=[hY,ie,m4,jW,il]
abbrev iV:=[ie,kO,m4,jW]
abbrev iW:=[63,m4,kO,jW,il,iw,iI,h5,hY,hX]
abbrev ia:=[hY,h5]
abbrev ig:=[ie,m4,jW]
abbrev ii:=[iI,hY,iw,h6,hX,il]
abbrev ip:=[iI,hY,h6,hX]
abbrev iq:=[hY,iw,h6,hX]
abbrev it:=[iI,hY,iw,ie,kO,m4,jW]
abbrev iv:=[hY,iw,h6,jW]
abbrev j0:=[iI,hY,h5]
abbrev j1:=[iI,hY,iw,h6,h5,jW]
abbrev jK:=[h5,ie,63]
abbrev jL:=[h5,ie,63,il]
abbrev jM:=[h6,ie,63,il]
abbrev jO:=[jW]
abbrev jS:=[hY,h5,hX]
abbrev jT:=[iI,hY,hX]
abbrev jU:=[hY,iw]
abbrev jX:=[hY,h6,h5]
abbrev jY:=[h6,ie,il]
abbrev jc:=[iI,hY,h6,h5]
abbrev jd:=[iw,h6,h5,il]
abbrev jf:=[hY,ie,kO,m4,jW]
abbrev k4:=[ie]
abbrev k6:=[jW,il]
abbrev k8:=[kO,m4,jW]
abbrev kP:=[ie,il]
abbrev kQ:=[h5,hX]
abbrev kR:=[iw,il]
abbrev kS:=[ie,kO,m4,jW,il]
abbrev kV:=[h5,ie]
abbrev ka:=[hY,h6,jW]
abbrev kc:=[ie,m4]
abbrev kh:=[iI,hY,iw,h5,hX]
abbrev kn:=[il]
abbrev lL:=[m4]
abbrev la:=[h6,jW]
abbrev ng:=[kO]
abbrev nx:=[h5,hY]
abbrev oE:=[h5]
abbrev ob:=[h6,h5]
abbrev qV:=[ie,kO]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jt:((((((((((checkNodeS kT 33554436 335544338 255 0 0 4 [])&&(chkTr (unpackSw 0x38669209e82420c51835e6460527e41cc4d840471011c8a228a59631c6040107a218a496) 738377728 kT ag bq))&&(bq.all (fun a=>al.contains a)))&&(checkNodeS jl 538984448 210927616 rY 32 34 7 dN))&&((((aB.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x6956d87576566147130950d71530580161148648e37e37a33953d34543573184162152542d61d3197298) 13634868 jl aL aI))&&(aI.all (fun a=>aB.contains a)))&&(chkTr (unpackSw 0x69538320371440228e10859a8a061630419000a49c7a26583461d204c4de7e43ca244758) 357826581 jl aL aI)))&&((((chkTr (unpackSw 0x3a10a136006046416442312331f01f3e20e2) ps jl an aI)&&(chkTr (unpackSw 0x8038468c58847817c26956d87577166136542032452c42861811c25575d73d2451) 886046772 ps aL aI))&&(aI.all (fun a=>an.contains a)))&&(checkNodeS ld 4297067008 42959110400 kZ 0 0 6 [])))&&((((chkTr (unpackSw 0x8e21442ca5dc51b49955e59d4da45e39b3193dc41d35a75c) i0 ld ad br)&&(br.all (fun a=>ad.contains a)))&&(chkTr (unpackSw lT) mh i0 ad aM))&&(aM.all (fun a=>ad.contains a))))&&(((((((chkTr (unpackSw le) lY kT al bq)&&(chkTr (unpackSw 0x68238520150480671441729310459689860831348a78c3544dc7de3d6852458) m8 lY aj bs))&&(bs.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x441ca3504994dc51b55a59d5de7e2) nS m8 aj a5))&&((((a5.all (fun a=>aj.contains a))&&(chkTr (unpackSw lH) jF nS ad aJ))&&(aJ.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x85f8df89f6896c774a70c60b64824b2c75535d35930c11411013cd44d40d) 5452595520 jF ad aJ)))&&((((aJ.all (fun a=>ad.contains a))&&(checkNodeS mi 2181103616 17448312832 511 0 0 3 []))&&(chkTr (unpackSw 0x7de88681284c79805d0910cb01735b3c93156c8614196) vR mi INP_ALL cE))&&(chkTr (unpackSw 0x6590a10e216405f02012334d1c74d3) pt vR INP_ALL dO)))&&((((checkNodeS i1 4848617984 44224741696 iE jm 613300321 8 dP)&&(chkTr (unpackSw lf) nT i1 aj aK))&&(aK.all (fun a=>ad.contains a)))&&(chkTr (unpackSw lf) jh i0 aj aM))))&&(((((((chkTr (unpackSw lU) nU jh aj aM)&&(aM.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x81784b8dd7857d16936c775970560164d21824c2c12851861d25585d34834cf0c10503d244d) 834931776 i0 ao aM))&&(chkTr (unpackSw 0x69c6dd75965d0840c51410458228638df7e338a3cb44734930c4082162572d31d51982945145545d34d7) 419534400 jl aF aI))&&((((chkTr (unpackSw 0x69c7596590841410418228df7df38a3c944734c30840b2162552d31d8194297516) 218157888 jl aF aI)&&(chkTr (unpackSw 0x69c75965908414104181084f8cd7d278e89138a3c944734c30840b2162552d31d81942975d34d3) ko jl aF aI))&&(chkTr (unpackSw jP) jn jh ai aM))&&(chkTr (unpackSw 0x69074a6446167220910e214b04501712381284a8cc7cb79888c4493513154092c81945d44d7) iN jn ae bJ)))&&((((bJ.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x6cc84b3c95470c88dd45b5d915a79731501442112008e) iN iN ak aW))&&(aW.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6d385f3cd5472590c17478df44d5d92d314171758b6955096544c8) mj iN ar aW)))&&((((checkNodeS j2 4311826944 27313345856 kf jm 596519074 10 dQ)&&(aF.all (fun a=>ak.contains a)))&&(aF.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x8c87ca88780c84978b14a04910b0880cc00745a35c41939e3db31d7546567136986d56172c91c928720a5d54d5593516) lZ j2 aL bK))))&&(((((((bK.all (fun a=>aF.contains a))&&(checkNodeS hU l3 l5 iz kN 2238290999523 11 dR))&&(aL.all (fun a=>aj.contains a)))&&(aL.all (fun a=>ao.contains a)))&&((((chkTr (unpackSw 0x8cc7c888b80a84978714c04810b0890ca0074583544173963d531369c20a) jo j2 aR bK)&&(checkNodeS hU l3 l5 iz 32 32 11 cF))&&(chkTr (unpackSw 0x6dd65d61d0c504500580f8518d27d078e88d3cd35124b1cb18b5574d7497) pu jl an aI))&&(chkTr (unpackSw i2) 55848209664 pu an bt)))&&((((bt.all (fun a=>an.contains a))&&(chkTr (unpackSw jP) nV nS ai aJ))&&(chkTr (unpackSw 0x6846c67436426017050860c68228643963d84553543134172182552d61d4193297) nW nV aj bL))&&(bL.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sf:X kT al 4:=O (G (G (G jt))) J (by decide +kernel)
lemma tT:X 738377728 ag 4:=U _ (H (G (G jt))) (Z (F (G (G jt))) sf)
lemma oh:X jl aB 7:=O (I (G (G jt))) (E (Z (G (H (G jt))) tT) J) (by decide +kernel)
lemma v6:X 13634868 aL 7:=U _ (H (H (G jt))) (Z (F (H (G jt))) oh)
lemma v7:X 357826581 aL 7:=U _ (I (H (G jt))) (Z (F (H (G jt))) oh)
lemma tU:X ps an 7:=U _ (G (F (G jt))) (Z (F (H (G jt))) oh)
lemma v8:X 886046772 aL 7:=U _ (H (F (G jt))) (Z (F (F (G jt))) tU)
lemma o0:X ld ad 6:=O (I (F (G jt))) J (by decide +kernel)
lemma ny:X i0 ad 6:=U _ (G (I (G jt))) (Z (H (I (G jt))) o0)
lemma qY:X mh ad 6:=U _ (F (I (G jt))) (Z (I (I (G jt))) ny)
lemma sg:X lY al 4:=U _ (G (G (H jt))) (Z (F (G (G jt))) sf)
lemma qX:X m8 aj 4:=U _ (H (G (H jt))) (Z (F (G (H jt))) sg)
lemma sh:X nS aj 4:=U _ (I (G (H jt))) (Z (G (H (H jt))) qX)
lemma lX:X jF ad 4:=U _ (H (H (H jt))) (Z (F (H (H jt))) sh)
lemma o1:X 5452595520 ad 4:=U _ (I (H (H jt))) (Z (G (F (H jt))) lX)
lemma oi:X mi INP_ALL 3:=O (H (F (H jt))) J (by decide +kernel)
lemma oF:X vR INP_ALL 3:=U _ (F (F (H jt))) (Y 1204 oi)
lemma nz:X pt INP_ALL 3:=U _ (I (F (H jt))) (Y 2449 oF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oj:X i1 ad 8:=O (G (I (H jt))) (E ny (E qY (E lX (E o1 (E (Y 4063 nz) J))))) (by decide +kernel)
lemma q0:X nT aj 8:=U _ (H (I (H jt))) (Z (F (I (H jt))) oj)
lemma qZ:X jh aj 6:=U _ (I (I (H jt))) (Z (I (I (G jt))) ny)
lemma sk:X nU aj 6:=U _ (G (G (F jt))) (Z (H (G (F jt))) qZ)
lemma v9:X 834931776 ao 6:=U _ (F (G (F jt))) (Z (I (I (G jt))) ny)
lemma v0:X 419534400 aF 7:=U _ (I (G (F jt))) (Z (F (H (G jt))) oh)
lemma v2:X 218157888 aF 7:=U _ (G (H (F jt))) (Z (F (H (G jt))) oh)
lemma v3:X ko aF 7:=U _ (H (H (F jt))) (Z (F (H (G jt))) oh)
lemma si:X jn ai 6:=U _ (F (H (F jt))) (Z (H (G (F jt))) qZ)
lemma o2:X iN ae 6:=U _ (I (H (F jt))) (Z (G (F (F jt))) si)
lemma v4:X iN ak 6:=U _ (H (F (F jt))) (Z (F (F (F jt))) o2)
lemma v5:X mj ar 6:=U _ (I (F (F jt))) (Z (F (F (F jt))) o2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sj:X j2 aF 10:=O (G (I (F jt))) (E v0 (E v2 (E v3 (E (Z (H (I (F jt))) v4) (E (Z (F (I (F jt))) v5) J))))) (by decide +kernel)
lemma wc:X lZ aL 10:=U _ (I (I (F jt))) (Z (G (G (I jt))) sj)
lemma w9:T hU aL 11 []:=N (H (G (I jt))) (E v6 (E v7 (E v8 (E (Z (F (G (I jt))) q0) (E (Z (F (G (I jt))) sk) (E (Z (I (G (I jt))) v9) (E wc J))))))) (by decide +kernel)
lemma tV:X jo aR 10:=U _ (G (H (I jt))) (Z (G (G (I jt))) sj)
lemma w7:T hU aR 11 iD:=N (H (H (I jt))) (E tV J) (by decide +kernel)
lemma tW:X pu an 7:=U _ (F (H (I jt))) (Z (F (H (G jt))) oh)
lemma sn:X 55848209664 an 7:=U _ (I (H (I jt))) (Z (G (F (I jt))) tW)
lemma tX:X nV ai 4:=U _ (H (F (I jt))) (Z (F (H (H jt))) sh)
lemma sl:X nW aj 4:=U _ (F (F (I jt))) (Z (I (F (I jt))) tX)
abbrev su:List St:=(Rq i3 r3 d2 ad iO kf kw 0x259249249249228a2 9).flatMap (kidsL i3 kf kw 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wi:(Rq i3 r3 d2 ad iO kf kw 0x259249249249228a2 9).all (fun s=>!isGoalW r3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wh:(su.take 60).all (Fn i3 r3 pv kf kw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wg:(su.drop 60).all (Fn i3 r3 pv kf kw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jr:((((((((((chkTr (unpackSw 0x1231640a00e102205f5915d250e54f4904cd8918d280d84e78f7d071175268f6d060d64e38e3ce30e208248188) mk nW ad bt)&&(bt.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x8c47d68a281085c78a0581040920de00c4583544163943da30865771c69660b2d81d52972142561944d3596) ji mk ae bM))&&(bM.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x54a6ca26204134d4c76531df7d91454515cb7572e38dd10140d59f707299893509689221) iG ji ae aX)&&(aX.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6e485e3d255824c0c662179b30f495189003723660) 55834578176 iG ag au))&&(au.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0xc63d255e6d824c86404334f4db6551c97e110340f59571b2898a100330f49b6151897a1) 47982837760 ji ag aX)&&(checkNodeS 65431146240 4831840768 60599305472 lK kg 2210 7 dS))&&(an.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x3926a409e80620c5183526460647de1cc4d872312361f01f6e20e2) 56706990080 kT ag bq)))&&((((checkNodeS kA 4838132224 60608742656 g6 jm 630597794 10 dT)&&(chkTr (unpackSw 0x8443c48c64467813018854058033837c2342) rZ kA bn bN))&&(bN.all (fun a=>an.contains a)))&&(checkNodeS hU l3 l5 iz 32 32 11 dU)))&&(((((((chkTr (unpackSw 0x8646956d875671761365424c0c63d2) kp jF ad aJ)&&(chkTr (unpackSw 0x2de21b19925c29d1da45e39b3193dc41d35a) ml kp ad a2))&&(a2.all (fun a=>ad.contains a)))&&(checkNodeS nX 52428800 135004160 511 0 0 4 []))&&((((chkTr (unpackSw 0x5436c62423c58414db65e0461de35d7d959571810329b41589348960c00619e31b79e50f6922188125d2764) l6 nX aj bO)&&(bO.all (fun a=>ae.contains a)))&&(chkTr (unpackSw lH) lg l6 ad a6))&&(a6.all (fun a=>aj.contains a))))&&((((checkNodeS jj 2717974528 51808182272 kZ 0 0 5 [])&&(chkTr (unpackSw 0x8c57c388280684478114210344b34940838c3ca30774864c70968b6ca6072c91cb2895d74d5595) mm jj INP_ALL bu))&&(chkTr (unpackSw 0x1991da21b25c29d2de4994da51b55c59d5de) jp mm INP_ALL bP))&&(chkTr (unpackSw 0x3a16952153636570457d11dd4cb4647582d870b29731f6131933e26d6256) j3 jp INP_ALL bQ)))&&((((chkTr (unpackSw 0x1041445965d68a28e271c75c41045028a2ca) 15036055566 j3 INP_ALL bv)&&(checkNodeS mn 6444548100 42959634474 lK 32 32 6 dV))&&(chkTr (unpackSw 0x990d315f04710d81e8587cc8926d564970f2152562d81931d62903953d4458313356416557) 53448281152 mn ag bR))&&(bR.all (fun a=>ad.contains a)))))&&(((((((checkNodeS i3 r3 pv kf l7 0x258e59659638a2 10 dW)&&(an.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8c48037858468817c22ca18b5dc51b49d55e5994da450311) jo i3 bo cG))&&(cG.all (fun a=>an.contains a)))&&((((chkTr (unpackSw 0x2152562d82971931d4) mo jF ad aJ)&&(checkNodeS lh 4833937920 43160436992 iE hX 38177486945 8 dX))&&(chkTr (unpackSw 0x81985c8dd89b79e7da68d6d075170f61264e2132562d72951981d45185930910d014d11200f04e) 426088000 lh ai bw))&&(bw.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x81985b8dd89e79c7da6936d575771861665420d24f2d12921901ce5d70900cd15211100f04e451) nY i1 ai aK)&&(chkTr (unpackSw 0x8c48037868428817c51420040c51022ca18a2482885dc51b49e55a5994dd4503103ce40e75a61c6dd71a) nZ lh aj bw))&&(chkTr (unpackSw 0x304908f0db11516118920e25a2942e03153543913dd4174634975595df61b69d7627a1823) lz nZ al bS))&&(bS.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x39909a81e21d51c34d65904d7d21d14d045f15f2e35e240710758a3014843c4) 357912597 lz ai bT)&&(bT.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x8df1412d921b19e25c29d1da5d345e39b3193dc41d35a759) r4 kp ad a2))&&(chkTr (unpackSw kq) 21480080640 jF ad aJ))))&&(((((((chkTr (unpackSw 0x8638e36dd75d2152572d62981931d45585d70c51453d1451) mq jF ad aJ)&&(checkNodeS ko 4311745024 9865003328 rY kg kg 5 dY))&&(checkNodeS mr 4311745024 27313308992 134217727 32 32 6 dZ))&&(chkTr (unpackSw 0x8e07e289f14204410144e35040d7546567136956d86172c81ca2875d64d6) 56922213696 mr ad bU))&&((((bU.all (fun a=>ad.contains a))&&(checkNodeS px 4850712576 44234440704 lK iH 9050209 6 d0))&&(chkTr (unpackSw 0x8630c524b5573d16dd) 57811402752 px ad cH))&&(cH.all (fun a=>ad.contains a))))&&((((checkNodeS i3 r3 pv kf kw 0x218a2924924924922 9 d1)&&(checkNodeS i3 r3 pv kf kw 0x259249249249228a2 9 d2))&&(ad.all (fun a=>a==hX||an.contains a)))&&(chkTr (unpackSw lf) lZ i3 aj bx)))&&((((bx.all (fun a=>ad.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma tY:X mk ad 4:=U _ (G (G (G jr))) (Z (H (G (G jr))) sl)
lemma oG:X ji ae 4:=U _ (F (G (G jr))) (Z (I (G (G jr))) tY)
lemma me:X iG ae 4:=U _ (G (H (G jr))) (Z (H (H (G jr))) oG)
lemma q1:X 55834578176 ag 4:=U _ (F (H (G jr))) (Z (I (H (G jr))) me)
lemma tZ:X 47982837760 ag 4:=U _ (G (F (G jr))) (Z (H (H (G jr))) oG)
lemma wd:X 65431146240 an 7:=O (H (F (G jr))) (E (Z (F (F (G jr))) q1) (E (Z (F (F (G jr))) tZ) J)) (by decide +kernel)
lemma so:X 56706990080 ag 4:=U _ (I (F (G jr))) (Z (F (G (G jt))) sf)
lemma t0:X kA an 10:=O (G (I (G jr))) (E sn (E tU (E wd (E (Z (F (F (G jr))) q1) (E (Z (F (F (G jr))) so) J))))) (by decide +kernel)
lemma t1:X rZ bn 10:=U _ (H (I (G jr))) (Z (F (I (G jr))) t0)
lemma w5:T hU bn 11 jU:=N (I (I (G jr))) (E t1 J) (by decide +kernel)
lemma nl:X kp ad 4:=U _ (G (G (H jr))) (Z (G (F (H jt))) lX)
lemma om:X ml ad 4:=U _ (H (G (H jr))) (Z (F (G (H jr))) nl)
lemma p8:X nX ae 4:=O (I (G (H jr))) J (by decide +kernel)
lemma q2:X l6 aj 4:=U _ (G (H (H jr))) (Z (H (H (H jr))) p8)
lemma q3:X lg ad 4:=U _ (F (H (H jr))) (Z (I (H (H jr))) q2)
lemma lI:X jj INP_ALL 5:=O (G (F (H jr))) J (by decide +kernel)
lemma ol:X mm INP_ALL 5:=U _ (H (F (H jr))) (Y 3252 lI)
lemma nA:X jp INP_ALL 5:=U _ (F (F (H jr))) (Y 1415 ol)
lemma o3:X j3 INP_ALL 5:=U _ (I (F (H jr))) (Y 1429 nA)
lemma sp:X 15036055566 INP_ALL 5:=U _ (G (I (H jr))) (Y 1449 o3)
lemma sq:X mn ad 6:=O (H (I (H jr))) (E (Y 4063 sp) J) (by decide +kernel)
lemma t4:X 53448281152 ag 6:=U _ (F (I (H jr))) (Z (I (I (H jr))) sq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma we:X i3 an 10:=O (G (G (F jr))) (E sn (E tW (E (Z (H (G (F jr))) qY) (E (Z (H (G (F jr))) om) (E (Z (F (F (G jr))) q1) (E (Z (H (G (F jr))) q3) (E (Z (F (F (G jr))) so) (E (Z (F (F (G jr))) t4) (E (Z (H (G (F jr))) nl) J))))))))) (by decide +kernel)
lemma t5:X jo bo 10:=U _ (F (G (F jr))) (Z (I (G (F jr))) we)
lemma w3:T hU bo 11 iL:=N (H (H (I jt))) (E t5 J) (by decide +kernel)
lemma oH:X mo ad 4:=U _ (G (H (F jr))) (Z (G (F (H jt))) lX)
lemma p9:X lh ad 8:=O (H (H (F jr))) (E o0 (E ny (E oH (E nl (E om (E lX J)))))) (by decide +kernel)
lemma sw:X 426088000 ai 8:=U _ (F (H (F jr))) (Z (I (H (F jr))) p9)
lemma wv:X nY ai 8:=U _ (G (F (F jr))) (Z (F (I (H jt))) oj)
lemma t6:X nZ aj 8:=U _ (H (F (F jr))) (Z (I (H (F jr))) p9)
lemma sr:X lz al 8:=U _ (F (F (F jr))) (Z (I (F (F jr))) t6)
lemma ww:X 357912597 ai 8:=U _ (G (I (F jr))) (Z (H (I (F jr))) sr)
lemma o4:X r4 ad 4:=U _ (F (I (F jr))) (Z (F (G (H jr))) nl)
lemma q4:X 21480080640 ad 4:=U _ (I (I (F jr))) (Z (G (F (H jt))) lX)
lemma q5:X mq ad 4:=U _ (G (G (I jr))) (Z (G (F (H jt))) lX)
lemma ss:X ko ad 5:=O (H (G (I jr))) (E o1 (E lX J)) (by decide +kernel)
lemma t7:X mr ad 6:=O (F (G (I jr))) (E ss J) (by decide +kernel)
lemma t8:X 56922213696 ad 6:=U _ (I (G (I jr))) (Z (G (H (I jr))) t7)
lemma wf:X px ad 6:=O (H (H (I jr))) (E oH (E o4 (E om (E (Y 4063 nz) J)))) (by decide +kernel)
lemma t9:X 57811402752 ad 6:=U _ (F (H (I jr))) (Z (I (H (I jr))) wf)
lemma wj:T i3 an 9 []:=N (G (F (I jr))) (E (Z (H (G (F jr))) qY) (E (Z (H (G (F jr))) o4) (E (Z (H (G (F jr))) q4) (E (Z (H (G (F jr))) q5) (E (Z (H (G (F jr))) nl) (E (Z (H (G (F jr))) om) (E (Z (H (G (F jr))) o1) (E (Z (H (G (F jr))) q3) (E (Z (H (G (F jr))) t8) (E (Z (H (G (F jr))) t9) (E sn J))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk:T i3 ad 9 iO:=N (H (F (I jr))) (E t8 (E t9 (E qY (E o1 (E nl (E om (E q3 (E o4 (E q4 (E q5 (E (Y 4063 nz) J))))))))))) (expandR i3 r3 pv kf kw 6 (Rq i3 r3 d2 ad iO kf kw 0x259249249249228a2 9) wi (all_first su (Fn i3 r3 pv kf kw 8) 60 wh wg))
lemma wl:T i3 ad 9 []:=B hX (F (F (I jr))) wj wk
lemma ua:X i3 ad 9:=subRefuteFrom_of_rootFree wl
lemma ub:X lZ aj 9:=U _ (I (F (I jr))) (Z (G (I (I jr))) ua)
abbrev m6:List St:=(Rt iX 23151108 d4 ai iz kv 0x239a69a69a69a69a49218628a2 11).flatMap (kidsL iX iz kv 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wu:(Rt iX 23151108 d4 ai iz kv 0x239a69a69a69a69a49218628a2 11).all (fun s=>!isGoalW 23151108 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wt:(m6.take 18).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wr:((m6.drop 18).take 12).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wq:((m6.drop 30).take 12).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wp:((m6.drop 42).take 5).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wo:((m6.drop 47).take 2).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wn:((m6.drop 49).take 1).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wm:(m6.drop 50).all (Fn iX 23151108 471111001 iz kv 10)=true:=by decide +kernel
abbrev mf:List St:=(Rq hU l3 d5 aj kh iz kb 0x9a69a69248618a2 11).flatMap (kidsL hU iz kb 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:(Rq hU l3 d5 aj kh iz kb 0x9a69a69248618a2 11).all (fun s=>!isGoalW l3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wV:(mf.take 3).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wU:((mf.drop 3).take 3).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wT:((mf.drop 6).take 4).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wS:((mf.drop 10).take 2).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
abbrev sx:List St:=((mf.drop 12).take 1).flatMap (kidsL hU iz kb 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:((mf.drop 12).take 1).all (fun s=>!isGoalW l3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:(sx.take 20).all (Fn hU l3 l5 iz kb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:(sx.drop 20).all (Fn hU l3 l5 iz kb 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wR:((mf.drop 12).take 1).all (Fn hU l3 l5 iz kb 10)=true:=(expandR hU l3 l5 iz kb 7 ((mf.drop 12).take 1) wN (all_first sx (Fn hU l3 l5 iz kb 9) 20 wM wL))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wQ:((mf.drop 13).take 2).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wP:((mf.drop 15).take 7).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:(mf.drop 22).all (Fn hU l3 l5 iz kb 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ju:((((((((((chkTr (unpackSw 0x1011445995dc51b55e49d4da89f8e240d4502872ca) jo lZ aj bx)&&(bx.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x990dc15e01b05a11d81f20738d513) jo jo ai bV))&&(bV.all (fun a=>aj.contains a)))&&((((chkTr (unpackSw 0x990db15e01c05a11d81f85f6876c974c60a64870b3933d5458316354417516553) 486659933 jo ai bV)&&(chkTr (unpackSw 0x8dd7de89a81985c79b15a05d11e09b0dc01945e35a41d3993dc31b75d65d2d71d82942132561955d44d7) n0 i0 ai aM))&&(chkTr (unpackSw 0x8178538d48957967d868b6c774870960a64c0850c11423913cd44e) kx i0 ah aM))&&(chkTr (unpackSw 0x4dd51a49b59955c5de34b3883094073ca44c1d921d19a29b25c2de0450850057e38237a3) 357912576 kx ai a7)))&&((((a7.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x8d38177988558967d41580960130d71150542d921d19e25b29c1da5de51c49955d59b4da45939c31e3dd41b35a) jQ kp ah a2))&&(chkTr (unpackSw 0x4da51b49c59955d5de34838930a4073cb44c18b28a61d71c0041047a28a2) 153391104 jQ ai au))&&(au.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x85e3dd55b2590da4635e12df16030b48900858f10e094) 151032384 iG ai au)&&(chkTr (unpackSw 0x4da51b49d59955c5de31118b0057a3) jQ jQ ai au))&&(chkTr (unpackSw 0x4da51b49d59955c5de3111c22031852812442c67a3) 289669137 jQ ai au))&&(chkTr (unpackSw 0x1a05b0990dc11d15e19b1d921a25c29d2de31935a39b3dc41d45e4944d561a65b7a07e1) 85196805 m8 ai a5)))&&(((((((chkTr (unpackSw 0x1a05b0990dc11d15e18e1cf20d2502912d231b35939a3dc41d45e4944d561a65b7a07e1) 85217280 m8 ai a5)&&(chkTr (unpackSw 0x4da51b49d59955c5de35a39b31941d3dc45e18b61d0057a3) 285283392 jQ ai au))&&(chkTr (unpackSw 0x7596591410418df7df44d34d2c71c75d34d3) 285282321 nV ai bL))&&(chkTr (unpackSw 0xc68646896cc74a60764870b2152582d61931d42973953d8456313354417) tP l6 aj a6))&&((((chkTr (unpackSw 0x1a05c0990db11d15e19c1db21a25929d2de31b35939c3da41d45e4994da51b55c59d5de61a65c69c7a07e2822) 83906565 tP ai bW)&&(bW.all (fun a=>aj.contains a)))&&(checkNodeS j4 555747840 142868544 kZ 0 0 5 []))&&(chkTr (unpackSw 0x6db8553c954f2610c375a8d44485ce2e014261a78e32048819400271b88f42158929510369a80839452020e0827ce4c8) jG j4 INP_ALL cm)))&&((((chkTr (unpackSw 0x39a68e08282020851445d7511458e32cb5d73193dc) ms jG INP_ALL cI)&&(chkTr (unpackSw 0x35265e0467e41cc4d8) jn jp INP_ALL bQ))&&(chkTr (unpackSw 0xa10e216406001f123) mt jn INP_ALL cJ))&&(checkNodeS ib r5 py gR iH 8788065 7 d3)))&&((((chkTr (unpackSw 0x8d07d689c80a78415205811e08c0d001244e35441a3883d631875a65768b6172c81d51954d3) lA ib INP_ALL bX)&&(chkTr (unpackSw 0x5576c50dd2513cb8634d564305b1cf3497e149561b00318930f7a168320f7462d2) oB lA INP_ALL bY))&&(checkNodeS iX 23151108 471111001 iz kv 0x239a69a69a69a69a49218628a2 11 d4))&&(chkTr (unpackSw 0x6956d576164f6037090970c916305100510b81484f8e07ce7918883963d545635530940a2132572d71d318b518554) hU iX al bZ))))&&(((((((bZ.all (fun a=>ai.contains a))&&(bz.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x8e289f14410145040d7566547136956d86172ca287) li i1 ad aK))&&(chkTr (unpackSw lj) 15732540 li aj bA))&&((((bA.all (fun a=>ad.contains a))&&(chkTr (unpackSw lj) 11537196 ld aj br))&&(chkTr (unpackSw lj) 9439524 kp aj a2))&&(chkTr (unpackSw 0x10659e5dd51b55c4994da8a441228c) 613416996 nW aj bt)))&&((((checkNodeS hU l3 l5 iz kb 0x9a69a69248618a2 11 d5)&&(aj.all (fun a=>a==iI||bz.contains a)))&&(aj.all (fun a=>a==h5||bo.contains a)))&&(i4.all (fun r=>[h5,hY,iw,hX].contains r))))&&((((aj.all (fun a=>a==hX||bn.contains a))&&(iL.all (fun r=>[hX,hY,iw].contains r)))&&(aj.all (fun a=>a==iw||aR.contains a)))&&(jU.all (fun r=>[iw,hY].contains r)))))&&(((((((aj.all (fun a=>a==hY||aL.contains a))&&(chkTr (unpackSw 0x8e014244e75a2c85d4) ky hU aj b2))&&(b2.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x6d50d32573d485864f04d1d17d270910788c60378681e) iX ky ar cK))&&((((cK.all (fun a=>aj.contains a))&&(chkKill iX 11 14 cn))&&(cn.all (fun a=>ar.contains a)))&&(chkKill j2 10 14 aF)))&&((((chkKill iX 11 14 co)&&(co.all (fun a=>ai.contains a)))&&(chkKill iX 11 14 cp))&&(cp.all (fun a=>ar.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sv:X jo aj 9:=U _ (G (G (G ju))) (Z (H (G (G ju))) ub)
lemma wx:X jo ai 9:=U _ (F (G (G ju))) (Z (I (G (G ju))) sv)
lemma wy:X 486659933 ai 9:=U _ (G (H (G ju))) (Z (I (G (G ju))) sv)
lemma wz:X n0 ai 6:=U _ (H (H (G ju))) (Z (I (I (G jt))) ny)
lemma qa:X kx ah 6:=U _ (F (H (G ju))) (Z (I (I (G jt))) ny)
lemma wB:X 357912576 ai 6:=U _ (I (H (G ju))) (Z (G (F (G ju))) qa)
lemma on:X jQ ah 4:=U _ (H (F (G ju))) (Z (F (G (H jr))) nl)
lemma wC:X 153391104 ai 4:=U _ (F (F (G ju))) (Z (I (F (G ju))) on)
lemma wD:X 151032384 ai 4:=U _ (G (I (G ju))) (Z (I (H (G jr))) me)
lemma wE:X jQ ai 4:=U _ (H (I (G ju))) (Z (I (F (G ju))) on)
lemma wF:X 289669137 ai 4:=U _ (F (I (G ju))) (Z (I (F (G ju))) on)
lemma wG:X 85196805 ai 4:=U _ (I (I (G ju))) (Z (G (H (H jt))) qX)
lemma wH:X 85217280 ai 4:=U _ (G (G (H ju))) (Z (G (H (H jt))) qX)
lemma wI:X 285283392 ai 4:=U _ (H (G (H ju))) (Z (I (F (G ju))) on)
lemma wJ:X 285282321 ai 4:=U _ (F (G (H ju))) (Z (I (F (I jt))) tX)
lemma uc:X tP aj 4:=U _ (I (G (H ju))) (Z (I (H (H jr))) q2)
lemma ud:X 83906565 ai 4:=U _ (G (H (H ju))) (Z (H (H (H ju))) uc)
lemma q6:X j4 INP_ALL 5:=O (F (H (H ju))) J (by decide +kernel)
lemma oo:X jG INP_ALL 5:=U _ (I (H (H ju))) (Y 2650 q6)
lemma q7:X ms INP_ALL 5:=U _ (G (F (H ju))) (Y 2484 oo)
lemma o5:X jn INP_ALL 5:=U _ (H (F (H ju))) (Y 1429 nA)
lemma qb:X mt INP_ALL 5:=U _ (F (F (H ju))) (Y 3349 o5)
lemma nm:X ib INP_ALL 7:=O (I (F (H ju))) (E q7 (E qb (E oo (E lI J)))) (by decide +kernel)
lemma lS:X lA INP_ALL 7:=U _ (G (I (H ju))) (Y 3508 nm)
lemma o6:X oB INP_ALL 7:=U _ (H (I (H ju))) (Y 1694 lS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oI:X iX ai 11:=O (F (I (H ju))) (E sw (E wv (E ww (E wx (E wy (E wz (E wB (E wC (E wD (E wE (E wF (E wG (E wH (E wI (E wJ (E ud (E (Y 4079 o6) J))))))))))))))))) (expandR iX 23151108 471111001 iz kv 8 (Rt iX 23151108 d4 ai iz kv 0x239a69a69a69a69a49218628a2 11) wu (all_first m6 (Fn iX 23151108 471111001 iz kv 10) 18 wt (all_next m6 (Fn iX 23151108 471111001 iz kv 10) 18 12 wr (all_next m6 (Fn iX 23151108 471111001 iz kv 10) 30 12 wq (all_next m6 (Fn iX 23151108 471111001 iz kv 10) 42 5 wp (all_next m6 (Fn iX 23151108 471111001 iz kv 10) 47 2 wo (all_next m6 (Fn iX 23151108 471111001 iz kv 10) 49 1 wn wm)))))))
lemma wK:X hU al 11:=U _ (I (I (H ju))) (Z (G (G (F ju))) oI)
lemma w1:T hU bz 11 i4:=rootFree_of_subRefuteFrom _ (Z (H (G (F ju))) wK)
lemma qc:X li ad 8:=U _ (F (G (F ju))) (Z (F (I (H jt))) oj)
lemma wX:X 15732540 aj 8:=U _ (I (G (F ju))) (Z (G (H (F ju))) qc)
lemma wY:X 11537196 aj 6:=U _ (H (H (F ju))) (Z (H (I (G jt))) o0)
lemma wZ:X 9439524 aj 4:=U _ (F (H (F ju))) (Z (F (G (H jr))) nl)
lemma ue:X 613416996 aj 4:=U _ (I (H (F ju))) (Z (H (G (G jr))) sl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w2:T hU aj 11 kh:=N (G (F (F ju))) (E wX (E q0 (E ub (E sv (E wY (E qZ (E wZ (E sh (E sl (E ue J)))))))))) (expandR hU l3 l5 iz kb 8 (Rq hU l3 d5 aj kh iz kb 0x9a69a69248618a2 11) wW (all_first mf (Fn hU l3 l5 iz kb 10) 3 wV (all_next mf (Fn hU l3 l5 iz kb 10) 3 3 wU (all_next mf (Fn hU l3 l5 iz kb 10) 6 4 wT (all_next mf (Fn hU l3 l5 iz kb 10) 10 2 wS (all_next mf (Fn hU l3 l5 iz kb 10) 12 1 wR (all_next mf (Fn hU l3 l5 iz kb 10) 13 2 wQ (all_next mf (Fn hU l3 l5 iz kb 10) 15 7 wP wO))))))))
lemma w4:T hU aj 11 i4:=B iI (H (F (F ju))) w1 w2
lemma w6:T hU aj 11 iL:=B h5 (F (F (F ju))) w3 (rootFree_reqMono (I (F (F ju))) w4)
lemma w8:T hU aj 11 jU:=B hX (G (I (F ju))) w5 (rootFree_reqMono (H (I (F ju))) w6)
lemma xc:T hU aj 11 iD:=B iw (F (I (F ju))) w7 (rootFree_reqMono (I (I (F ju))) w8)
lemma xd:T hU aj 11 []:=B hY (G (G (I ju))) w9 xc
lemma q8:X hU aj 11:=subRefuteFrom_of_rootFree xd
lemma uf:X ky aj 11:=U _ (H (G (I ju))) (Z (F (G (I ju))) q8)
lemma sy:X iX ar 11:=U _ (I (G (I ju))) (Z (G (H (I ju))) uf)
lemma EV:T gR cn 14 [63,m4,kO,ie,il,h6,iI,h5,hY,hX]:=killP (H (H (I ju))) (Z (F (H (I ju))) sy)
lemma EW:T gR aF 14 [63,kO,jW,ie,il,h6,iI,h5,hY,hX]:=killP (I (H (I ju))) sj
lemma EX:T gR co 14 [63,m4,kO,jW,il,h6,iI,h5,hY,hX]:=killP (G (F (I ju))) (Z (H (F (I ju))) oI)
lemma EY:T gR cp 14 [63,m4,jW,ie,il,h6,iI,h5,hY,hX]:=killP (F (F (I ju))) (Z (I (F (I ju))) sy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jv:((((((((((chkKill jo 10 14 aR)&&(chkTr (unpackSw 0x1231640a10e201f060) pA hU ad b2))&&(chkKill pA 11 14 cq))&&(cq.all (fun a=>ad.contains a)))&&((((chkKill iX 11 14 ar)&&(chkTr (unpackSw 0x8e214445074a64870b6896cc6075d6) mu ib INP_ALL bX))&&(chkTr (unpackSw 0x8480a8498cc7877c888b69c3963d5458313354417) mv mu INP_ALL cL))&&(chkTr (unpackSw 0x8e37a31450052d72151982562931d45d349745131175d61d) mw ld ad br)))&&((((checkNodeS pB 4301259264 26240615680 lK 32 32 7 d6)&&(chkTr (unpackSw 0x8a28221040844583544163973d531371c69c2d81d4295216257193) ij jj INP_ALL bu))&&(chkTr (unpackSw 0xc63cc55e6d826485204534b4dd6571e37d14642e44232a330749919f38951b221) iY ij INP_ALL a8))&&(chkTr (unpackSw 0x7598df44d5d32c7141) n0 iY INP_ALL b3)))&&((((checkNodeS n1 560005120 411471872 iE kg kg 6 d7)&&(chkTr (unpackSw 0x6d384d3df5592470c17598df44d5d32c714161779132349d18b00571488e42059a28810269480e3a051a208082) pC n1 INP_ALL cM))&&(chkTr (unpackSw 0x79b7da81985c89d8de49530f189003) 32723435520 pC INP_ALL d8))&&(checkNodeS k0 6357632 566272 kZ 0 0 6 [])))&&(((((((chkTr (unpackSw 0x430850c519f1e12232602a22e43133553973d441645849f4e35225615a05e461f6606a16e27237647e1823863) kr k0 ad bB)&&(bB.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x6d88643d255e24c0c66177a331149d18b005695654) kk j4 INP_ALL cm))&&(chkTr (unpackSw 0x8e07a075a61a2c81885d449414200244e30e) kz kk INP_ALL cN))&&((((chkTr (unpackSw 0x10b14c0880ca00704951482070b74c6896ca60764840b44c3883ca307349) 23628088704 j3 INP_ALL bv)&&(chkTr (unpackSw 0x11d15e09a0dc01905b51482038e208) mx j3 INP_ALL bv))&&(chkTr (unpackSw 0x81b85c8da89d79e7d975961a2c81885d449414200244e30e) 27924104832 kk INP_ALL cN))&&(chkTr (unpackSw 0x11c15d09a0de01905b5965d65148a28e282071e75c41045038e28a2ca208) kB j3 INP_ALL bv)))&&((((checkNodeS i5 7012876288 34426847232 255 0 0 4 [])&&(chkTr (unpackSw 0x6a46e276166061f72308639220c518) i5 i5 ad cO))&&(cO.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x8646896cc74a70b6076485580c63d2) my i5 ad aY)))&&((((aY.all (fun a=>ad.contains a))&&(checkNodeS r6 6476005380 67108866 255 0 0 4 []))&&(chkTr (unpackSw 0x1241620a10df0200635a25df5215604a34e48928d080f84d78e7d170e75168f6d261064d28c2ca247188) mz r6 ad cP))&&(cP.all (fun a=>aj.contains a)))))&&(((((((chkTr (unpackSw 0x7e38a282204510408444c34b40a3883c930774c64a70968b6c86071c928920a4d7596516) kC mz ad b4)&&(b4.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8e27e28a214404410445035041074a64c7086896cb6072d61d82942152571935d44d7596) 12888048384 lg ad a6))&&(a6.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x81684a8ca88479c7d06946c875070261a64e2152552d62831941cf5185864904d20860c60020513903d230e) pD pt INP_ALL d9)&&(chkTr (unpackSw 0xd43c855a6c226084e0553494db6431e17cf14344f5d575b2c98e111540959b7032a188f01b32148361518f789) vS pD INP_ALL ea))&&(chkTr (unpackSw 0x3830a134665e0647d21cc4d846416440512330101f3c40e2) lk vS INP_ALL eb))&&(chkTr (unpackSw 0xa00e116302206411f8088498cb78a7cc8876946d575761665871320b24c1883983d4453315357416517558494) mA lk INP_ALL cr)))&&((((checkNodeS i6 6482297472 26241139968 gT kd lV 9 cQ)&&(az.all (fun a=>ad.contains a)))&&(ad.all (fun a=>a==hY||az.contains a)))&&(chkTr (unpackSw 0x6d054a74d8df4595c72d31416117a331d48b19700571158b68e82039a508214082) ij iN ae aW)))&&((((chkTr (unpackSw 0x8168dc8847907ca6946ca75a70260e6482152562d428318f1d551858649208614201139244e) lB i5 ae aY)&&(chkTr (unpackSw qU) l8 lB ae a9))&&(a9.all (fun a=>ae.contains a)))&&(chkTr (unpackSw pE) kC lB ae a9))))&&(((((((checkNodeS pF 2720008832 43092803584 iE l9 141472 7 ec)&&(chkTr (unpackSw 0x5616e40e32603df4c964c04b3475957181152894138a14836060151893157a150f6925d2152) ks pF ad cR))&&(cR.all (fun a=>ae.contains a)))&&(checkNodeS 50175937408 7014976128 43160961280 hV kN 2443376203936 9 ed))&&((((chkTr (unpackSw 0x305508f0c911b1611891d621029c2e230f35341945f49559a5e061b7637a1) kU k0 ae bB)&&(checkNodeS ma 52429440 135004235 iE 32 32 7 ee))&&(chkTr (unpackSw 0xd004e15211100d08f) 187478720 ma ae bC))&&(bC.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x8e27c489c80a85079615005011e08c0d201835041a38831475c65c68b6172ca1ca1955d64d6) mb mz ae b4)&&(chkTr (unpackSw 0x6d08507528d261179d32349718b00572389168f80f64e7ce) 104000 iG ae au))&&(chkTr (unpackSw 0x3dc54a04535d4cb6511d77e31454515d775d2cb8e341d58b31948739b509) 6391296 lB ae a9))&&(chkTr (unpackSw 0x6dd8633cb5572510c57598df4475d32cd141389348) n2 iY INP_ALL b3)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma EZ:T gR aR 14 [m4,kO,jW,ie,il,h6,iI,h5,hY,hX]:=killP (G (G (G jv))) tV
lemma xe:X pA ad 11:=U _ (H (G (G jv))) (Z (F (G (I ju))) q8)
lemma E0:T gR cq 14 [63,m4,kO,jW,ie,h6,iI,h5,hY,hX]:=killP (F (G (G jv))) (Z (I (G (G jv))) xe)
lemma E1:T gR ar 14 [63,m4,kO,jW,ie,il,h6,iI,h5,hY,hX]:=killP (G (H (G jv))) sy
lemma o7:X mu INP_ALL 7:=U _ (H (H (G jv))) (Y 3508 nm)
lemma nc:X mv INP_ALL 7:=U _ (F (H (G jv))) (Y 1958 o7)
lemma q9:X mw ad 6:=U _ (I (H (G jv))) (Z (H (I (G jt))) o0)
lemma rc:X pB ad 7:=O (G (F (G jv))) (E q9 J) (by decide +kernel)
lemma lJ:X ij INP_ALL 5:=U _ (H (F (G jv))) (Y 3252 lI)
lemma oq:X iY INP_ALL 5:=U _ (F (F (G jv))) (Y 2744 lJ)
lemma oJ:X n0 INP_ALL 5:=U _ (I (F (G jv))) (Y 3612 oq)
lemma ug:X n1 INP_ALL 6:=O (G (I (G jv))) (E oJ (E oq J)) (by decide +kernel)
lemma uh:X pC INP_ALL 6:=U _ (H (I (G jv))) (Y 3676 ug)
lemma rd:X 32723435520 INP_ALL 6:=U _ (F (I (G jv))) (Y 1784 uh)
lemma ra:X k0 ak 6:=O (I (I (G jv))) J (by decide +kernel)
lemma nt:X kr ad 6:=U _ (G (G (H jv))) (Z (H (G (H jv))) ra)
lemma qd:X kk INP_ALL 5:=U _ (F (G (H jv))) (Y 2650 q6)
lemma m3:X kz INP_ALL 5:=U _ (I (G (H jv))) (Y 3610 qd)
lemma nB:X 23628088704 INP_ALL 5:=U _ (G (H (H jv))) (Y 1449 o3)
lemma oK:X mx INP_ALL 5:=U _ (H (H (H jv))) (Y 1449 o3)
lemma nC:X 27924104832 INP_ALL 5:=U _ (F (H (H jv))) (Y 3610 qd)
lemma nd:X kB INP_ALL 5:=U _ (I (H (H jv))) (Y 1449 o3)
lemma ui:X i5 ai 4:=O (G (F (H jv))) J (by decide +kernel)
lemma ns:X i5 ad 4:=U _ (H (F (H jv))) (Z (F (F (H jv))) ui)
lemma ot:X my ad 4:=U _ (I (F (H jv))) (Z (G (I (H jv))) ns)
lemma sB:X r6 aj 4:=O (H (I (H jv))) J (by decide +kernel)
lemma uj:X mz ad 4:=U _ (F (I (H jv))) (Z (I (I (H jv))) sB)
lemma oL:X kC ad 4:=U _ (G (G (F jv))) (Z (H (G (F jv))) uj)
lemma re:X 12888048384 ad 4:=U _ (F (G (F jv))) (Z (I (G (F jv))) q3)
lemma os:X pD INP_ALL 3:=U _ (G (H (F jv))) (Y 2416 nz)
lemma rb:X vS INP_ALL 3:=U _ (H (H (F jv))) (Y 696 os)
lemma o8:X lk INP_ALL 3:=U _ (F (H (F jv))) (Y 405 rb)
lemma oM:X mA INP_ALL 3:=U _ (I (H (F jv))) (Y 2353 o8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xf:T i6 az 9 []:=N (G (F (F jv))) (E (Y 3039 nc) (E (Z (H (F (F jv))) rc) (E (Y 3039 rd) (E (Z (H (F (F jv))) q9) (E (Z (H (F (F jv))) nt) (E (Y 3039 m3) (E (Y 3039 nB) (E (Y 3039 oK) (E (Y 3039 nC) (E (Y 3039 nd) (E (Z (H (F (F jv))) lX) (E (Z (H (F (F jv))) oH) (E (Z (H (F (F jv))) q4) (E (Z (H (F (F jv))) q5) (E (Z (H (F (F jv))) ot) (E (Z (H (F (F jv))) oL) (E (Z (H (F (F jv))) re) (E (Y 3039 os) (E (Y 3039 oM) J))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xg:T i6 ad 9 iD:=N (G (F (F jv))) (E (Y 4063 nc) (E rc (E (Y 4063 rd) (E q9 (E nt (E (Y 4063 m3) (E (Y 4063 nB) (E (Y 4063 oK) (E (Y 4063 nC) (E (Y 4063 nd) (E lX (E oH (E q4 (E q5 (E ot (E oL (E re (E (Y 4063 os) (E (Y 4063 oM) J))))))))))))))))))) (by decide +kernel)
lemma xh:T i6 ad 9 []:=B hY (F (F (F jv))) xf xg
lemma rG:X i6 ad 9:=subRefuteFrom_of_rootFree xh
lemma oN:X ij ae 6:=U _ (I (F (F jv))) (Z (F (F (F jt))) o2)
lemma nD:X lB ae 4:=U _ (G (I (F jv))) (Z (G (I (H jv))) ns)
lemma rf:X l8 ae 4:=U _ (H (I (F jv))) (Z (F (I (F jv))) nD)
lemma sC:X kC ae 4:=U _ (I (I (F jv))) (Z (F (I (F jv))) nD)
lemma sD:X pF ae 7:=O (G (G (I jv))) (E oN (E rf (E sC J))) (by decide +kernel)
lemma sE:X ks ad 7:=U _ (H (G (I jv))) (Z (F (G (I jv))) sD)
lemma uW:X 50175937408 ad 9:=O (I (G (I jv))) (E p9 (E nt (E sE (E oL (E ns (E (Y 4063 lJ) (E (Y 4063 nd) J))))))) (by decide +kernel)
lemma oO:X kU ae 6:=U _ (G (H (I jv))) (Z (H (G (H jv))) ra)
lemma sF:X ma ae 7:=O (H (H (I jv))) (E oO J) (by decide +kernel)
lemma uk:X 187478720 ae 7:=U _ (F (H (I jv))) (Z (I (H (I jv))) sF)
lemma qe:X mb ae 4:=U _ (G (F (I jv))) (Z (H (G (F jv))) uj)
lemma sG:X 104000 ae 4:=U _ (H (F (I jv))) (Z (I (H (G jr))) me)
lemma o9:X 6391296 ae 4:=U _ (F (F (I jv))) (Z (F (I (F jv))) nD)
lemma nE:X n2 INP_ALL 5:=U _ (I (F (I jv))) (Y 3612 oq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jw:((((((((((chkTr (unpackSw 0x8ce7d288f81185078d15204e11108f0d000d44e40f75a71b2c82895d4595) lC i1 aq aK)&&(checkNodeS ir 56689280 vT gT jH pG 9 ef))&&(aO.all (fun a=>ae.contains a)))&&(aO.all (fun a=>aq.contains a)))&&((((checkNodeS ir 56689280 vT gT jH pG 9 eg)&&(ay.all (fun a=>ae.contains a)))&&(ay.all (fun a=>ai.contains a)))&&(checkNodeS ir 56689280 vT gT kb 0x8e48e4924924862 9 eh)))&&((((ae.all (fun a=>a==ie||ay.contains a))&&(ae.all (fun a=>a==kO||aO.contains a)))&&(chkTr (unpackSw 0xe23e45606e326185f0643524d26511cf7cd15f45f5e47452c38c11234235a329b89900d49f1950a13a1521) jI ir ad b5))&&(b5.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw i2) mB jI ad bd)&&(bd.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x4d051648458a55c5e23903024083da46020a18525d2e369c60376108415f822) oC kx ae a7))&&(chkTr (unpackSw 0x6c464270549560301b18930f7a1746) 1820 iG ae au)))&&(((((((chkTr (unpackSw 0x55c6c40ca4dd64504b1d73517e358570b49b60300919530f7a15036895de74614c) 3670030 iG ae au)&&(checkNodeS 7866270 6292100 1574170 iE kg 2210 7 ei))&&(chkTr (unpackSw 0x130540970d611515820b39169d823) m9 mm INP_ALL bP))&&(chkTr (unpackSw 0x4d559634938830740a3cb44c65b71c0431047e18a2) 3728256 m9 INP_ALL b6))&&((((checkNodeS jg tQ tR gT iH 9058402 9 ej)&&(aG.all (fun a=>ae.contains a)))&&(aG.all (fun a=>ak.contains a)))&&(chkTr (unpackSw jV) 7456512 kU ae bD)))&&((((bD.all (fun a=>ae.contains a))&&(chkTr (unpackSw jV) 7454720 mb ae cS))&&(cS.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6d085054a7528d25cc60f79b32148919500370e89a4205882941026a180f6607ce) 3727360 iG ae au)))&&((((chkTr (unpackSw 0x704908a0c810b14c1ca20a3133553963d44174584d651665b69c7e1822) 7341852 mm INP_ALL bP)&&(checkNodeS vU 33555072 402654234 rY 0 0 3 []))&&(checkNodeS n3 39846528 403178522 iE kg 2208 6 ek))&&(chkTr (unpackSw 0x54a6d04cb6510451d735d7e348760d50968f5cc752) tS n3 INP_ALL cT))))&&(((((((chkTr (unpackSw 0x54a6d00d04cb65105d1d73457e370511148760d00d50968f08f5cc752152) k0 kz INP_ALL cU)&&(chkTr (unpackSw 0xdd3c55516cb25786304b35d4c56571d17e315744b5dd7512c58e311b40358f7092958a100330f49561b1897a109b39b51b689) 7454748 k0 INP_ALL el))&&(chkTr (unpackSw 0x7e186330734944c3883cb40a65b6dd0430c54d5557) mC kr ad aN))&&(aN.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x7947da81a84888e8c26136536946c770d7414974cd50e54b5915c530e3913c944318b1cb20b2c4005045085) ms mC af b7)&&(b7.all (fun a=>ad.contains a)))&&(checkNodeS jG 7012892672 34426986496 kZ 0 0 6 []))&&(chkTr (unpackSw 0xc23d45606da24884e0453574e365d1cb7d14585e431349f395521) mD ji af aX)))&&((((checkNodeS ib r5 py gR l9 145505 8 em)&&(ap.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x39168b09d81720552335064a05c7d61c44e245074414a8e22dc5d670510b31061c00479618a4a26ca0ca) lD ib aC bE))&&(bE.all (fun a=>ap.contains a))))&&((((checkNodeS jg tQ tR gT jH 0x8238a38e49249218a2 9 en)&&(aC.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0xd83d46d525785305264f1d17cd7432c58c170988700330f49561b18979b6a1) lD lA INP_ALL bY))&&(chkTr (unpackSw 0x130550960d71141581931d62172542952d83133573943d541645865b69c6dd7e1822863) k3 mm INP_ALL bP))))&&(((((((checkNodeS jg tQ tR gT mE 0x9249249238e38e38e38a28a1861 9 eo)&&(ae.all (fun a=>a==jW||aC.contains a)))&&(iJ.all (fun r=>[jW,m4].contains r)))&&(ae.all (fun a=>a==m4||aG.contains a)))&&((((chkTr (unpackSw 0xc93cb54a6cc24884705b35d4cc65e1de7d91434455c97432db8c111541758370929b8930213134876211a108f51b) md jg ak b8)&&(b8.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0xcc3c75486cb8490583536577d54417458c341989b78f) ir ir ak b5))&&(checkNodeS g2 kt j5 gQ kg kg 10 cV)))&&((((chkTr (unpackSw 0x8d47d889681785579314210408444e41039075a71c69c2d81d42952162571935d4) ku i1 ah aK)&&(checkNodeS ll 6496976900 18590990355 g6 32 32 9 cW))&&(chkTr (unpackSw 0x4dd51c49b59955a5de3453843034013c24461e32221a129f2602e46416826047036c574605f0a00221210e31647e38227a28a2) n4 ll ai cX))&&(cX.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rg:X lC aq 8:=U _ (G (G (G jw))) (Z (F (I (H jt))) oj)
lemma xk:T ir aO 9 []:=N (H (G (G jw))) (E (Z (F (G (G jw))) oO) (E (Z (F (G (G jw))) uk) (E (Y 3579 lS) (E (Z (F (G (G jw))) me) (E (Z (F (G (G jw))) qe) (E (Z (F (G (G jw))) sG) (E (Z (F (G (G jw))) o9) (E (Z (F (G (G jw))) nD) (E (Y 3579 oJ) (E (Z (F (G (G jw))) p8) (E (Y 3579 nE) (E (Z (I (G (G jw))) rg) J)))))))))))) (by decide +kernel)
lemma xi:T ir ay 9 ng:=N (G (H (G jw))) (E (Z (H (H (G jw))) oO) (E (Z (H (H (G jw))) uk) (E (Y 3567 lS) (E (Z (H (H (G jw))) me) (E (Z (H (H (G jw))) qe) (E (Z (H (H (G jw))) sG) (E (Z (H (H (G jw))) o9) (E (Z (H (H (G jw))) nD) (E (Y 3567 oJ) (E (Z (H (H (G jw))) p8) (E (Y 3567 nE) (E (Z (F (H (G jw))) sw) J)))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xj:T ir ae 9 qV:=N (I (H (G jw))) (E oO (E (Y 3583 lS) (E me (E qe (E sG (E o9 (E nD (E (Y 3583 oJ) (E p8 (E (Y 3583 nE) J)))))))))) (by decide +kernel)
lemma xl:T ir ae 9 ng:=B ie (G (F (G jw))) xi xj
lemma xm:T ir ae 9 []:=B kO (H (F (G jw))) xk xl
lemma sH:X ir ae 9:=subRefuteFrom_of_rootFree xm
lemma qf:X jI ad 9:=U _ (F (F (G jw))) (Z (I (F (G jw))) sH)
lemma uX:X mB ad 9:=U _ (G (I (G jw))) (Z (H (I (G jw))) qf)
lemma sI:X oC ae 6:=U _ (F (I (G jw))) (Z (G (F (G ju))) qa)
lemma ul:X 1820 ae 4:=U _ (I (I (G jw))) (Z (I (H (G jr))) me)
lemma rh:X 3670030 ae 4:=U _ (G (G (H jw))) (Z (I (H (G jr))) me)
lemma ri:X 7866270 ae 7:=O (H (G (H jw))) (E ul (E rh J)) (by decide +kernel)
lemma nu:X m9 INP_ALL 5:=U _ (F (G (H jw))) (Y 1415 ol)
lemma ou:X 3728256 INP_ALL 5:=U _ (I (G (H jw))) (Y 1422 nu)
lemma xp:T jg aG 9 []:=N (G (H (H jw))) (E (Z (H (H (H jw))) sI) (E (Z (H (H (H jw))) ri) (E (Y 3581 ou) (E (Z (F (H (H jw))) ra) J)))) (by decide +kernel)
lemma up:X 7456512 ae 6:=U _ (I (H (H jw))) (Z (G (F (H jw))) oO)
lemma uq:X 7454720 ae 4:=U _ (H (F (H jw))) (Z (F (F (H jw))) qe)
lemma ur:X 3727360 ae 4:=U _ (I (F (H jw))) (Z (I (H (G jr))) me)
lemma sM:X 7341852 INP_ALL 5:=U _ (G (I (H jw))) (Y 1415 ol)
lemma um:X vU INP_ALL 3:=O (H (I (H jw))) J (by decide +kernel)
lemma sJ:X n3 INP_ALL 6:=O (F (I (H jw))) (E m3 (E um J)) (by decide +kernel)
lemma qg:X tS INP_ALL 6:=U _ (I (I (H jw))) (Y 1691 sJ)
lemma nF:X k0 INP_ALL 5:=U _ (G (G (F jw))) (Y 1690 m3)
lemma ut:X 7454748 INP_ALL 5:=U _ (H (G (F jw))) (Y 1678 nF)
lemma sK:X mC ad 6:=U _ (F (G (F jw))) (Z (I (G (F jw))) nt)
lemma un:X ms af 6:=U _ (G (H (F jw))) (Z (H (H (F jw))) sK)
lemma uo:X jG ap 6:=O (F (H (F jw))) J (by decide +kernel)
lemma rj:X mD af 4:=U _ (I (H (F jw))) (Z (H (H (G jr))) oG)
lemma sL:X ib ap 8:=O (G (F (F jw))) (E (Z (H (F (F jw))) un) (E uo (E (Z (H (F (F jw))) rj) J))) (by decide +kernel)
lemma uu:X lD aC 8:=U _ (F (F (F jw))) (Z (I (F (F jw))) sL)
lemma xn:T jg aC 9 lL:=N (G (I (F jw))) (E (Z (H (I (F jw))) sI) (E (Z (H (I (F jw))) up) (E (Z (H (I (F jw))) ri) (E (Z (H (I (F jw))) uq) (E (Z (H (I (F jw))) ur) (E (Z (H (I (F jw))) rh) (E (Z (H (I (F jw))) o9) (E (Y 3575 ou) (E (Y 3575 sM) (E (Y 3575 qg) (E (Y 3575 ut) (E uu J)))))))))))) (by decide +kernel)
lemma ov:X lD INP_ALL 7:=U _ (F (I (F jw))) (Y 1694 lS)
lemma uv:X k3 INP_ALL 5:=U _ (I (I (F jw))) (Y 1415 ol)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xo:T jg ae 9 iJ:=N (G (G (I jw))) (E (Y 3583 o6) (E ri (E (Y 3583 ov) (E (Y 3583 qg) (E sI (E up (E (Y 3583 ol) (E (Y 3583 nF) (E (Y 3583 nu) (E (Y 3583 ou) (E (Y 3583 sM) (E (Y 3583 ut) (E (Y 3583 uv) (E o9 (E ul (E rh (E uq (E ur J)))))))))))))))))) (by decide +kernel)
lemma xq:T jg ae 9 lL:=B jW (H (G (I jw))) xn (rootFree_reqMono (F (G (I jw))) xo)
lemma xr:T jg ae 9 []:=B m4 (I (G (I jw))) xp xq
lemma uw:X jg ae 9:=subRefuteFrom_of_rootFree xr
lemma ux:X md ak 9:=U _ (G (H (I jw))) (Z (H (H (I jw))) uw)
lemma uy:X ir ak 9:=U _ (F (H (I jw))) (Z (I (F (G jw))) sH)
lemma yn:T g2 ak 10 []:=N (I (H (I jw))) (E ux (E uy J)) (by decide +kernel)
lemma sN:X ku ah 8:=U _ (G (F (I jw))) (Z (F (I (H jt))) oj)
lemma xt:X ll ah 9:=O (H (F (I jw))) (E sN J) (by decide +kernel)
lemma xw:X n4 ai 9:=U _ (F (F (I jw))) (Z (I (F (I jw))) xt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jq:((((((((((chkTr (unpackSw 0x8088498cb88c7877ca6946d575771861365620a2485165540820c214538e3ce451) 6817408 i5 ak aY)&&(chkTr (unpackSw 0x704808a0c910b14c3133543963d541745869c822) 49932 tP ak bW))&&(chkTr (unpackSw 0x8e37e38a114504510345d35e41b39a3dc31975b65d2d71d82952142561935d54d7) jJ i0 ad aM))&&(chkTr (unpackSw 0x7817c38058428848c66016456846c37027464874c950b54858a5cc30734b38a3c940844c1811c42022452832c6045084) k3 jJ aj bB))&&((((bB.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x704b08a0c910814c18d1d121024f28e2d23133573963d541445865d69c7e3822) oC k3 ak aN))&&(aN.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x70490880cb10a14c18d1cf20e2512902d231935b39a3dd41c45e4d55577e1863) 5858710 nZ ak bS)))&&((((checkNodeS jg tQ tR gT nh 0x8229248e38e2 9 ep)&&(chkTr (unpackSw 0x1a0880ce11416019b24f2952e131c41646249d5e375f) jg jg al cY))&&(cY.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x39a21d09951c81e40810758a88c3024847864d07d2858) ir jg ai bF)))&&((((bF.all (fun a=>al.contains a))&&(checkNodeS g2 kt j5 gQ kg kg 10 er))&&(chkTr (unpackSw 0x8498d589b7837cf6cb7576056512d61841d05035445d35854814cd14105244d) pH jI al bd))&&(chkTr (unpackSw 0x69439721309881670e28d11289061a30e19a01e49479c64804c7ca6cc3d225e0c6558846164) md pH ah cZ)))&&(((((((cZ.all (fun a=>al.contains a))&&(chkTr (unpackSw 0xd33d46d825785504d6521d17cf14144d5d37412c58c310770788901f30f4956031897a16a1) ir jg ah b8))&&(chkTr (unpackSw 0x8f0d014e00d05211180f8508d278d7ce89175a2c844e5d4) lz nT aq aK))&&(aK.all (fun a=>aj.contains a)))&&((((checkNodeS g2 kt j5 gQ kg 2145 10 es)&&(chkTr (unpackSw 0x69d39120b085517823) lC lz ao bT))&&(checkNodeS g2 kt j5 gQ 32 33 10 c2))&&(chkTr (unpackSw 0x8dc81678488a7d015e09801e0dc10c0522da2141922502881ce5db49b5944cf45d31a40e759) i7 lh ae bw)))&&((((chkTr (unpackSw 0x5596d30c12473df84d4dd6570451cb3637d151b3a15de464) nY i7 ar a3)&&(a3.all (fun a=>ae.contains a)))&&(checkNodeS g2 kt j5 gQ 32 33 10 et))&&(checkNodeS g2 kt j5 gQ 32 33 10 eu)))&&((((chkTr (unpackSw 0xc83c754c6cb8490543534d86571cc7d51584417458c311741989b01378f095) kl lA INP_ALL bY)&&(chkTr (unpackSw 0x8e075a2c85d414244e) lE kl INP_ALL c3))&&(chkTr (unpackSw 0x8c0c914a00704810b81e85b8dc7997da89d6926cf75060d64e71120f2502d218d1ce2913983d5456313354417) j6 kr ai aN))&&(checkNodeS ik lM lm g6 l9 137378 8 ev))))&&(((((((chkTr (unpackSw 0x470930df10d15921426028e2da3973e345d5615db61f6606a16e2723762864) ln tS INP_ALL bF)&&(chkTr (unpackSw 0x68e39a20208851482071241e28610c5988a461031c18400a4967a26de3d224c0c6558864) mF ln INP_ALL cs))&&(checkNodeS ik lM lm g6 l9 145505 8 ew))&&(checkNodeS ik lM lm g6 iH 9320546 8 ex))&&((((checkNodeS kD 6478102532 8792834058 iE kg 2274 7 ey)&&(checkNodeS ik lM lm g6 jm 545667170 8 ez))&&(chkTr (unpackSw 0x6dd61d0c50058637a33d131124b18b557497) pI mF INP_ALL c4))&&(chkTr (unpackSw 0x8c289481a84e78811809e0d200c45835441739d3d730b7156d56092d81d4296215257197593) 41449685030 pI INP_ALL eA)))&&((((checkNodeS ik lM lm g6 jm 562440354 8 eB)&&(INP_ALL.all (fun a=>a==il||ad.contains a)))&&(jL.all (fun r=>[il,h5,ie,63].contains r)))&&(INP_ALL.all (fun a=>a==63||aj.contains a))))&&((((jK.all (fun r=>[63,h5,ie].contains r))&&(INP_ALL.all (fun a=>a==h5||ae.contains a)))&&(INP_ALL.all (fun a=>a==ie||ai.contains a)))&&(chkTr (unpackSw 0x69c7590960d515305401811780a8498c77c878c88b3953d64583543134175165d3) lF ik INP_ALL eC))))&&(((((((chkTr (unpackSw 0x4cb50748958854a5cc35d39931b41a3dc45e0450817e381f) n4 lF INP_ALL b9)&&(chkTr (unpackSw 0x4db51c49959a55d5de34938a3074083cb44c1ca20b65c69d0430841047e18228a2) 234939264 m9 INP_ALL b6))&&(chkTr (unpackSw 0x1da21b19929d25c2de) 374956032 m9 INP_ALL b6))&&(chkTr (unpackSw 0xc53d15576dd26384b1e014144d5d37592df8c7221) kx ij INP_ALL a8))&&((((chkTr (unpackSw 0xc53d75516dd26384b3541e01414535cd7592df8c7395221) n5 ij INP_ALL a8)&&(chkTr (unpackSw 0x4ce51048f59154d5d238d3101da21c19b29d2592de69961c0840048227a2) vV m9 INP_ALL b6))&&(chkTr (unpackSw 0x54a6d00ca4cb6510571c535d7e358510b48760d00750968f0895cc75214c) n6 vV INP_ALL eD))&&(chkTr (unpackSw 0x6986c666460c71209606200a1108158568d87d578988f39735730b2142562d81d5195297513) iY jn ag bJ)))&&((((chkTr (unpackSw 0x1452d745d5cb7518e310229441a58870e8a02563dc08221439a50868e820193319) n6 iY ao ca)&&(ca.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x704b0880c910a14c18d1d120e24f2902d23133573943d541645865d69d6dd7e3823863) mm k3 ak aN))&&(checkNodeS iZ pJ n7 g6 l9 141474 9 eE)))&&((((aS.all (fun a=>ak.contains a))&&(aS.all (fun a=>ao.contains a)))&&true)&&true)))=true:=by decide +kernel
lemma sO:X 6817408 ak 4:=U _ (G (G (G jq))) (Z (G (I (H jv))) ns)
lemma uz:X 49932 ak 4:=U _ (H (G (G jq))) (Z (H (H (H ju))) uc)
lemma rk:X jJ ad 6:=U _ (F (G (G jq))) (Z (I (I (G jt))) ny)
lemma qh:X k3 aj 6:=U _ (I (G (G jq))) (Z (G (H (G jq))) rk)
lemma sP:X oC ak 6:=U _ (H (H (G jq))) (Z (F (H (G jq))) qh)
lemma xu:X 5858710 ak 8:=U _ (I (H (G jq))) (Z (I (F (F jr))) t6)
lemma xv:X jg ak 9:=O (G (F (G jq))) (E ra (E (Y 4093 uv) (E (Y 4093 ou) (E (Y 4093 sM) (E sO (E uz (E sP (E xu J)))))))) (by decide +kernel)
lemma uA:X jg al 9:=U _ (H (F (G jq))) (Z (F (F (G jq))) xv)
lemma xx:X ir ai 9:=U _ (I (F (G jq))) (Z (G (I (G jq))) uA)
lemma yl:T g2 ai 10 lL:=N (H (I (G jq))) (E xw (E xx J)) (by decide +kernel)
lemma xy:X pH al 9:=U _ (F (I (G jq))) (Z (H (I (G jw))) qf)
lemma uB:X md ah 9:=U _ (I (I (G jq))) (Z (G (G (H jq))) xy)
lemma sQ:X ir ah 9:=U _ (H (G (H jq))) (Z (H (H (I jw))) uw)
lemma yj:T g2 ah 10 kc:=N (I (H (I jw))) (E uB (E sQ J)) (by decide +kernel)
lemma xz:X lz aq 8:=U _ (F (G (H jq))) (Z (I (G (H jq))) q0)
lemma yh:T g2 aq 10 ig:=N (G (H (H jq))) (E xz (E rg J)) (by decide +kernel)
lemma uC:X lC ao 8:=U _ (H (H (H jq))) (Z (H (I (F jr))) sr)
lemma yf:T g2 ao 10 iV:=N (F (H (H jq))) (E uC J) (by decide +kernel)
lemma oP:X i7 ae 8:=U _ (I (H (H jq))) (Z (I (H (F jr))) p9)
lemma xA:X nY ar 8:=U _ (G (F (H jq))) (Z (H (F (H jq))) oP)
lemma yd:T g2 ar 10 jf:=N (F (F (H jq))) (E xA J) (by decide +kernel)
lemma yb:T g2 al 10 h7:=N (I (F (H jq))) (E sr J) (by decide +kernel)
lemma qi:X kl INP_ALL 7:=U _ (G (I (H jq))) (Y 1694 lS)
lemma nn:X lE INP_ALL 7:=U _ (H (I (H jq))) (Y 3674 qi)
lemma sR:X j6 ai 6:=U _ (F (I (H jq))) (Z (I (G (F jw))) nt)
lemma xI:T ik ai 8 []:=N (I (I (H jq))) (E (Y 4079 lJ) (E (Y 4079 nd) (E sR J))) (by decide +kernel)
lemma oQ:X ln INP_ALL 6:=U _ (G (G (F jq))) (Y 1679 qg)
lemma nG:X mF INP_ALL 6:=U _ (H (G (F jq))) (Y 1510 oQ)
lemma xG:T ik ae 8 k4:=N (F (G (F jq))) (E (Y 3583 nG) (E oN (E rh J))) (by decide +kernel)
lemma xE:T ik aj 8 kV:=N (I (G (F jq))) (E (Y 4094 sp) (E (Y 4094 nG) (E ue (E sB J)))) (by decide +kernel)
lemma qj:X kD ad 7:=O (G (H (F jq))) (E oH (E (Y 4063 os) J)) (by decide +kernel)
lemma xC:T ik ad 8 jK:=N (H (H (F jq))) (E (Y 4063 lJ) (E (Y 4063 nG) (E om (E sq (E qj J))))) (by decide +kernel)
lemma oR:X pI INP_ALL 6:=U _ (F (H (F jq))) (Y 2993 nG)
lemma xB:X 41449685030 INP_ALL 6:=U _ (I (H (F jq))) (Y 3505 oR)
lemma xD:T ik INP_ALL 8 jL:=N (G (F (F jq))) (E lJ (E sp (E nd (E nG (E xB J))))) (by decide +kernel)
lemma xF:T ik INP_ALL 8 jK:=B il (H (F (F jq))) xC (rootFree_reqMono (F (F (F jq))) xD)
lemma xH:T ik INP_ALL 8 kV:=B 63 (I (F (F jq))) xE (rootFree_reqMono (G (I (F jq))) xF)
lemma xJ:T ik INP_ALL 8 k4:=B h5 (H (I (F jq))) xG xH
lemma xK:T ik INP_ALL 8 []:=B ie (F (I (F jq))) xI xJ
lemma uD:X ik INP_ALL 8:=subRefuteFrom_of_rootFree xK
lemma nH:X lF INP_ALL 8:=U _ (I (I (F jq))) (Y 3001 uD)
lemma qm:X n4 INP_ALL 8:=U _ (G (G (I jq))) (Y 990 nH)
lemma sS:X 234939264 INP_ALL 5:=U _ (H (G (I jq))) (Y 1422 nu)
lemma ro:X 374956032 INP_ALL 5:=U _ (F (G (I jq))) (Y 1422 nu)
lemma nv:X kx INP_ALL 5:=U _ (I (G (I jq))) (Y 2744 lJ)
lemma nK:X n5 INP_ALL 5:=U _ (G (H (I jq))) (Y 2744 lJ)
lemma qk:X vV INP_ALL 5:=U _ (H (H (I jq))) (Y 1422 nu)
lemma nJ:X n6 INP_ALL 5:=U _ (F (H (I jq))) (Y 1692 qk)
lemma rl:X iY ag 6:=U _ (I (H (I jq))) (Z (G (F (F jt))) si)
lemma xL:X n6 ao 6:=U _ (G (F (I jq))) (Z (H (F (I jq))) rl)
lemma uE:X mm ak 6:=U _ (F (F (I jq))) (Z (F (H (G jq))) qh)
lemma xS:T iZ aS 9 []:=N (I (F (I jq))) (E (Z (G (I (I jq))) sP) (E (Z (H (I (I jq))) xL) (E (Z (G (I (I jq))) uE) J))) (by decide +kernel)
abbrev sT:List St:=(Rq g2 kt eL INP_ALL hW gQ jR 0x249249249249249218628a2 10).flatMap (kidsL g2 gQ jR 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xY:(Rq g2 kt eL INP_ALL hW gQ jR 0x249249249249249218628a2 10).all (fun s=>!isGoalW kt s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xX:(sT.take 25).all (Fn g2 kt j5 gQ jR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xW:(sT.drop 25).all (Fn g2 kt j5 gQ jR 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx:((((((((((chkTr (unpackSw 0x809a0ce1141601891da21b24f2952e131b35a3993db41345f49551d55d5e369c7627a1822) kT m8 af a5)&&(checkNodeS jp 33636356 335552530 kZ 32 34 7 eF))&&(aT.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x441931d62152542972d83504994dc51b55a59d5de65c7e2) oC jp aG aZ))&&((((aZ.all (fun a=>aT.contains a))&&(checkNodeS iZ pJ n7 g6 32 33 9 eG))&&(chkTr (unpackSw 0x1931d42152562972d84994da51b55c59d5de) mm jp aU aZ))&&(checkNodeS iZ pJ n7 g6 32 33 9 eH)))&&((((chkTr (unpackSw 0x11b15d09e0d901a05c59e5db51d55a49c4d98898cb80c8477887ca40c44938b3c830a347) jh j3 INP_ALL bv)&&(chkTr (unpackSw 0x1420028e07a075a61a2c818844e30e5d4494) 234881934 jh INP_ALL bp))&&(checkNodeS iZ pJ n7 g6 hX 39234451682 9 eI))&&(ak.all (fun a=>a==h6||aU.contains a))))&&((((jX.all (fun r=>[h6,hY,h5].contains r))&&(ak.all (fun a=>a==h5||aG.contains a)))&&(ia.all (fun r=>nx.contains r)))&&(ak.all (fun a=>a==hY||aS.contains a))))&&(((((((chkTr (unpackSw 0x1304d0990d310715f1951cf21b25929b2e131439a3d441a46049651c5995e269d7637a2823) j7 iZ al cb)&&(cb.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x69439721309681870e28d11089262031219f0224987a41e005c7de6de3d22640e455884c164) kE j7 ah bf))&&(bf.all (fun a=>al.contains a)))&&((((chkTr (unpackSw 0x4ce50248e59a5485e034d3814193c745f1c720429c2e265968576305f0860201230e2164824) km kE af bg)&&(bg.all (fun a=>ah.contains a)))&&(checkNodeS g2 kt j5 gQ kv m5 10 eJ))&&(checkNodeS g2 kt j5 gQ kv m5 10 eK)))&&((((checkNodeS g2 kt j5 gQ jR 0x249249249249249218628a2 10 eL)&&(hW.all (fun r=>[h5,iI,hY,iw,h6,ie,kO,m4,jW].contains r)))&&(INP_ALL.all (fun a=>a==h6||af.contains a)))&&(g4.all (fun r=>[h6,iI,hY,iw,ie,kO,m4,jW].contains r))))&&((((INP_ALL.all (fun a=>a==iI||al.contains a))&&(INP_ALL.all (fun a=>a==iw||ar.contains a)))&&(h7.all (fun r=>[iw,hY,ie,kO,m4,jW].contains r)))&&(INP_ALL.all (fun a=>a==hY||ao.contains a)))))&&(((((((INP_ALL.all (fun a=>a==kO||aq.contains a))&&(iV.all (fun r=>[kO,ie,m4,jW].contains r)))&&(INP_ALL.all (fun a=>a==jW||ah.contains a)))&&(ig.all (fun r=>[jW,ie,m4].contains r)))&&((((INP_ALL.all (fun a=>a==m4||ak.contains a))&&(chkTr (unpackSw 0xc33d554f6db2618493541e01414535cd7592df8c74172a3) 67628687360 g2 INP_ALL cc))&&(chkTr (unpackSw pE) mG lA INP_ALL bY))&&(checkNodeS n8 39912064 403219482 vW l9 137312 8 eM)))&&((((chkTr (unpackSw 0xe20643524d865e1cc7c612301f0a1) 61083979264 n8 ae cd)&&(cd.all (fun a=>ae.contains a)))&&(checkNodeS 357913920 21053440 336860480 lK 32 33 6 eN))&&(checkNodeS km 54608000 337392960 g6 iH 8792225 8 eO)))&&((((chkTr (unpackSw 0x4d852449259e54c5c63463a030641a3c84421cc22218c29c2c465e6a361e7450640a10201230e21617e481f) ix km ag bG)&&(bG.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x1442ca4625dc7568d010228842059a71488e3a151b31f499) ix ix ae c5))&&(c5.all (fun a=>ag.contains a)))))&&(((((((chkTr (unpackSw 0x49861e00618c3127a451869e08620c392824) 715653120 nX ae bO)&&(chkTr (unpackSw 0x8e282214408445039074a64870b68c6c96072c920a5d6516) 27917395584 jj INP_ALL bu))&&(chkTr (unpackSw 0x6e27608da44e5d42c814261a7a030e4941880027236a081a38e514208082) jJ iY INP_ALL b3))&&(chkTr (unpackSw 0x69238c22409e50681871040a2a211c58489660a32219601049c78464c3641d80524de7c66e23d62447644582c6) mH j7 ag bf))&&((((chkTr (unpackSw 0x6e43e355f2600e145d5d92da15b61a7a030b48718800958b28e10f69a82038e5082140881c2) ix mH ai ce)&&(ce.all (fun a=>ag.contains a)))&&(checkNodeS hG k5 kF gU 0x820820820820820820820 0x8249249259659618628a2 10 eP))&&(chkTr (unpackSw 0x3833424464053013c4) j6 jG INP_ALL cI)))&&((((chkTr (unpackSw 0x6dd8633c55512570cb4465c62c661a7a030248e19400871b8a140358f2951093955092033484c2) vX n1 INP_ALL cM)&&(checkNodeS kG 7012958212 51875291186 gT kN 2306960140448 8 eQ))&&(chkTr (unpackSw 0x68b6dd75165760572308c0d115205801212480a8638d07d67913883d744e35431841624b2c81d51955574d3) kH kG INP_ALL cf))&&(chkTr (unpackSw i2) pK j6 INP_ALL ct)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uF:X kT af 4:=U _ (G (G (G jx))) (Z (G (H (H jt))) qX)
lemma rm:X jp aT 7:=O (H (G (G jx))) (E (Z (F (G (G jx))) uF) J) (by decide +kernel)
lemma xM:X oC aG 7:=U _ (I (G (G jx))) (Z (G (H (G jx))) rm)
lemma xQ:T iZ aG 9 iD:=N (H (H (G jx))) (E xM J) (by decide +kernel)
lemma xN:X mm aU 7:=U _ (F (H (G jx))) (Z (G (H (G jx))) rm)
lemma xO:T iZ aU 9 ia:=N (I (H (G jx))) (E xN J) (by decide +kernel)
lemma nf:X jh INP_ALL 5:=U _ (G (F (G jx))) (Y 1449 o3)
lemma nI:X 234881934 INP_ALL 5:=U _ (H (F (G jx))) (Y 2835 nf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xP:T iZ ak 9 jX:=N (F (F (G jx))) (E uE (E (Y 4093 nI) (E (Y 4093 sS) (E (Y 4093 nJ) (E sP (E uz J)))))) (by decide +kernel)
lemma xR:T iZ ak 9 ia:=B h6 (I (F (G jx))) xO (rootFree_reqMono (G (I (G jx))) xP)
lemma xT:T iZ ak 9 iD:=B h5 (H (I (G jx))) xQ (rootFree_reqMono (F (I (G jx))) xR)
lemma xU:T iZ ak 9 []:=B hY (I (I (G jx))) xS xT
lemma uG:X iZ ak 9:=subRefuteFrom_of_rootFree xU
lemma ql:X j7 al 9:=U _ (G (G (H jx))) (Z (H (G (H jx))) uG)
lemma rn:X kE ah 9:=U _ (F (G (H jx))) (Z (I (G (H jx))) ql)
lemma xV:X km af 9:=U _ (G (H (H jx))) (Z (H (H (H jx))) rn)
lemma x9:T g2 af 10 it:=N (F (H (H jx))) (E (Y 3967 ov) (E (Y 3967 nn) (E (Y 3967 lS) (E (Y 3967 qm) (E (Y 3967 nH) (E (Y 3967 sS) (E (Y 3967 nu) (E (Y 3967 ou) (E (Y 3967 ro) (E (Y 3967 nv) (E (Y 3967 nE) (E (Y 3967 nK) (E (Y 3967 oJ) (E (Y 3967 m3) (E (Y 3967 nJ) (E (Y 3967 nF) (E xV J))))))))))))))))) (by decide +kernel)
lemma xZ:T g2 ae 10 g4:=N (I (H (H jx))) (E (Y 3583 ov) (E (Y 3583 nn) (E (Y 3583 lS) (E (Y 3583 qm) (E (Y 3583 nH) (E (Y 3583 sS) (E (Y 3583 nu) (E (Y 3583 ou) (E (Y 3583 ro) (E (Y 3583 nv) (E (Y 3583 nE) (E (Y 3583 nK) (E (Y 3583 oJ) (E (Y 3583 m3) (E (Y 3583 nJ) (E (Y 3583 nF) (E sH J))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma x8:T g2 INP_ALL 10 hW:=N (G (F (H jx))) (E ov (E nn (E lS (E qm (E nH (E nu (E ou (E ro (E nv (E nE (E nK (E oJ (E m3 (E nJ (E nF J))))))))))))))) (expandR g2 kt j5 gQ jR 7 (Rq g2 kt eL INP_ALL hW gQ jR 0x249249249249249218628a2 10) xY (all_first sT (Fn g2 kt j5 gQ jR 9) 25 xX xW))
lemma ya:T g2 INP_ALL 10 g4:=B h5 (H (I (F jq))) xZ (rootFree_reqMono (H (F (H jx))) x8)
lemma yc:T g2 INP_ALL 10 it:=B h6 (F (F (H jx))) x9 (rootFree_reqMono (I (F (H jx))) ya)
lemma ye:T g2 INP_ALL 10 h7:=B iI (G (I (H jx))) yb yc
lemma yg:T g2 INP_ALL 10 jf:=B iw (H (I (H jx))) yd (rootFree_reqMono (F (I (H jx))) ye)
lemma yi:T g2 INP_ALL 10 iV:=B hY (I (I (H jx))) yf yg
lemma yk:T g2 INP_ALL 10 ig:=B kO (G (G (F jx))) yh (rootFree_reqMono (H (G (F jx))) yi)
lemma ym:T g2 INP_ALL 10 kc:=B jW (F (G (F jx))) yj (rootFree_reqMono (I (G (F jx))) yk)
lemma yo:T g2 INP_ALL 10 lL:=B ie (F (I (F jq))) yl ym
lemma yp:T g2 INP_ALL 10 []:=B m4 (G (H (F jx))) yn yo
lemma pa:X g2 INP_ALL 10:=subRefuteFrom_of_rootFree yp
lemma rH:X 67628687360 INP_ALL 10:=U _ (H (H (F jx))) (Y 2014 pa)
lemma np:X mG INP_ALL 7:=U _ (F (H (F jx))) (Y 1694 lS)
lemma uH:X n8 ae 8:=O (I (H (F jx))) (E (Y 3583 lS) (E (Y 3583 qg) (E (Y 3583 sJ) J))) (by decide +kernel)
lemma uI:X 61083979264 ae 8:=U _ (G (F (F jx))) (Z (H (F (F jx))) uH)
lemma yq:X 357913920 ah 6:=O (F (F (F jx))) (E on J) (by decide +kernel)
lemma sU:X km ah 8:=O (I (F (F jx))) (E qa (E (Y 4087 ro) (E (Y 4087 nu) (E yq J)))) (by decide +kernel)
lemma sV:X ix ag 8:=U _ (G (I (F jx))) (Z (H (I (F jx))) sU)
lemma sW:X ix ae 8:=U _ (F (I (F jx))) (Z (I (I (F jx))) sV)
lemma uJ:X 715653120 ae 4:=U _ (G (G (I jx))) (Z (H (H (H jr))) p8)
lemma nL:X 27917395584 INP_ALL 5:=U _ (H (G (I jx))) (Y 3252 lI)
lemma rq:X jJ INP_ALL 5:=U _ (F (G (I jx))) (Y 3612 oq)
lemma rp:X mH ag 9:=U _ (I (G (I jx))) (Z (I (G (H jx))) ql)
lemma yr:X ix ai 9:=U _ (G (H (I jx))) (Z (H (H (I jx))) rp)
lemma yD:T hG ay 10 []:=N (F (H (I jx))) (E (Y 3567 np) (E (Y 3567 lS) (E (Z (H (H (G jw))) sD) (E (Z (H (H (G jw))) uI) (E (Z (H (H (G jw))) sW) (E (Z (H (H (G jw))) sC) (E (Z (H (H (G jw))) nD) (E (Z (H (H (G jw))) uJ) (E (Z (H (H (G jw))) rf) (E (Y 3567 nL) (E (Y 3567 nJ) (E (Y 3567 rq) (E (Y 3567 oq) (E (Z (F (H (G jw))) yr) J)))))))))))))) (by decide +kernel)
lemma nq:X j6 INP_ALL 5:=U _ (I (H (I jx))) (Y 2484 oo)
lemma qn:X vX INP_ALL 6:=U _ (G (F (I jx))) (Y 3676 ug)
lemma nM:X kG INP_ALL 8:=O (H (F (I jx))) (E nm (E nA (E o5 (E nq (E oR (E oF (E qn J))))))) (by decide +kernel)
lemma pe:X kH INP_ALL 8:=U _ (F (F (I jx))) (Y 3509 nM)
lemma oS:X pK INP_ALL 5:=U _ (I (F (I jx))) (Y 2481 nq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jy:((((((((((chkTr (unpackSw 0xc68646896cc74a60764870b3d2558) 15032386446 j6 INP_ALL ct)&&(chkTr (unpackSw lH) i0 jh INP_ALL bp))&&(checkNodeS ks 7012878976 43150999808 iE 32 32 6 eR))&&(chkTr (unpackSw 0x7cc88681285e79814c04810808e0da0143494093db31564a70a6161cb1974d7) 2860 mi INP_ALL cE))&&((((chkTr (unpackSw 0x9e0dc15b01905a11d80c84a8c97877c888b6896ca74c60764870b392518) lg lk INP_ALL cr)&&(chkTr (unpackSw 0x6896ca74c60764870b) 38654708004 lk INP_ALL cr))&&(checkNodeS pL 2717908992 43083890730 rY 0 0 3 []))&&(chkTr (unpackSw 0x6896cf74366161570908a0d015006201610f80884e8ce79488838c3d231840a2072582d61d4193295558497) 47982840620 vX INP_ALL eS)))&&((((checkNodeS ic lN lp hV jR 0x208649249248618a28a28a2 8 eT)&&(checkNodeS ic lN lp hV iH 8788130 8 eU))&&(checkNodeS mI 2149583488 42958585856 kZ 0 0 4 []))&&(chkTr (unpackSw 0x15d0970e301104b5db56148f4c98dc7907ca61264c347) 15267267456 mI af cg)))&&((((cg.all (fun a=>ak.contains a))&&(checkNodeS 41439725952 7012878464 34426847488 rY 32 32 4 eV))&&(checkNodeS ks 7012878976 43150999808 iE kg 2145 6 eW))&&(checkNodeS ic lN lp hV iH 8792226 8 eX)))&&(((((((checkNodeS ic lN lp hV jR 0x218649249248618a28a28a2 8 eY)&&(checkNodeS ic lN lp hV kb 0x9249218a28a28a2 8 eZ))&&(jM.all (fun r=>[63,h6,ie,il].contains r)))&&(chkTr (unpackSw 0x8dc7ca88481679015d04b09701145b3494173953d631564c698618214194513) lq ic INP_ALL cu))&&((((chkTr (unpackSw 0xe26e20643524d86461cc7de15e76412372301f61f0a16a1) mJ tS INP_ALL bF)&&(chkTr (unpackSw 0xe23e24d865e0641cc3467d212342349861e01218c32478651869e08620c392824164464) pM n3 INP_ALL cT))&&(chkTr (unpackSw qW) mK ij INP_ALL a8))&&(chkTr (unpackSw lW) mL ij INP_ALL a8)))&&((((chkTr (unpackSw i2) kI jj INP_ALL bu)&&(chkTr (unpackSw 0x6d054a7518e345d5cb2d714560d48768f50964e4c8) 939757056 iY INP_ALL b3))&&(chkTr (unpackSw 0xe33c55516cb25785d0643464d264c1d87de15d4635c57572d18cb11740b59d2a301f31f49f60719f0a13a1521689221) pN pL INP_ALL e0))&&(checkNodeS 63250108032 2717911680 60532196352 gR 32 32 4 e1)))&&((((checkNodeS hG k5 kF gU 0x20820820820820820820820820820820820820820820820820820 0x269a69a59659659659249249249249249249248e38e28a2861861 10 e2)&&(chkTr (unpackSw 0x38568608480120250435d65e05c7d91de4c644b74c14a8c75dc70b11088d59031061c01679318a4846ca0e2) lr hG ad c6))&&(c6.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x7a20042de21b19c25929d1da496310) 67612438400 lr ad c7))))&&(((((((c7.all (fun a=>ad.contains a))&&(checkNodeS ix 2724265984 60541280256 g6 jm 596523170 9 e3))&&(checkNodeS hG k5 kF gU 32 32 10 e4))&&(aE.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw lW) mL ij ao bh)&&(bh.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0xc53d75516cb25d86335464845874c313607395689) kI ij ao bh))&&(chkTr (unpackSw 0xc53dd5516cb25786304534b4dd6571d17e345e5de74c10141958d70729389f39b51b689) k0 kU ao bD)))&&((((chkTr (unpackSw 0x5516cb0e32573dd8454dd6570451d134b7e358b71112329149260c02419831e78651e69808621238c8245cc7521642d2) mJ ma ao bC)&&(chkTr (unpackSw 0xc53d75516dd24b863354458313395) mD ji ao aX))&&(checkNodeS kH 2153843328 60138628096 gT hX 39217146018 9 e5))&&(checkNodeS hG k5 kF gU 32 32 10 e6)))&&((((az.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0xd04e0910cf11015218d1ce21025128f2d23133543973d541645851755761f6606a36e1722764822863) jJ jp ap aZ))&&(checkNodeS hG k5 kF gU 32 34 10 e7))&&(chkTr (unpackSw 0x6e28643df5632600e17644595dd2da15b62379d31349719401541728e10f6a081a39450e2080881c2) mM iG ad au))))&&(((((((checkNodeS hG k5 kF gU 0x820820820820820820820820820820820820820820 0x9a69a69659649249249249249249249238e38a2861 10 e8)&&(ad.all (fun a=>a==h6||ap.contains a)))&&(i8.all (fun r=>[h6,hY,h5,hX].contains r)))&&(ad.all (fun a=>a==h5||aE.contains a)))&&((((chkTr (unpackSw 0x8f0d015211100d04e) mN kD ad bi)&&(bi.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x4c25054865815435c43423813044063c54431e02231a429f2612e269d61e71e6de0860061040c681f7a28a4864) mO lF INP_ALL b9))&&(chkTr (unpackSw 0x8d07d189280f84e78d14e05211008f0d100d4513504107566577186956d46132ca1cb28a5d4596) kJ mO INP_ALL c8)))&&((((chkTr (unpackSw 0x11015108f0d200d04e5965d68a28e271275068f6d160d64e28a2ca) 15036112896 j3 INP_ALL bv)&&(chkTr (unpackSw 0x6d585b3c956124f0c37578dd44b5e32d114562179530f49b1890037238973896547d4348) 30072225792 j4 INP_ALL cm))&&(chkTr (unpackSw 0x86489f6956d875671361765424c2870c61013d240d) pO pM INP_ALL e9))&&(chkTr (unpackSw 0x6d58583d32570d474f8d244d5d32d114e62178d1a302071b88f42159529b11a6890886487ce) 64440483840 pO INP_ALL fa)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qo:X 15032386446 INP_ALL 5:=U _ (G (G (G jy))) (Y 2481 nq)
lemma pb:X i0 INP_ALL 5:=U _ (H (G (G jy))) (Y 2835 nf)
lemma rr:X ks INP_ALL 6:=O (F (G (G jy))) (E pb J) (by decide +kernel)
lemma sX:X 2860 INP_ALL 3:=U _ (I (G (G jy))) (Y 1204 oi)
lemma nN:X lg INP_ALL 3:=U _ (G (H (G jy))) (Y 2353 o8)
lemma qp:X 38654708004 INP_ALL 3:=U _ (H (H (G jy))) (Y 2353 o8)
lemma rs:X pL INP_ALL 3:=O (F (H (G jy))) J (by decide +kernel)
lemma uK:X 47982840620 INP_ALL 6:=U _ (I (H (G jy))) (Y 3477 qn)
lemma yA:T ic ad 8 []:=N (G (F (G jy))) (E (Y 4063 oS) (E (Y 4063 nI) (E (Y 4063 qo) (E (Y 4063 pb) (E (Y 4063 nf) (E (Y 4063 nq) (E (Y 4063 rr) (E (Y 4063 nG) (E (Y 4063 sX) (E (Y 4063 nN) (E (Y 4063 qp) (E (Y 4063 oF) (E (Y 4063 rs) (E (Y 4063 uK) (E sE J))))))))))))))) (by decide +kernel)
lemma yy:T ic ai 8 kn:=N (H (F (G jy))) (E (Y 4079 nI) (E (Y 4079 nf) (E (Y 4079 rr) (E sR J)))) (by decide +kernel)
lemma uL:X mI ak 4:=O (F (F (G jy))) J (by decide +kernel)
lemma sY:X 15267267456 af 4:=U _ (I (F (G jy))) (Z (G (I (G jy))) uL)
lemma pc:X 41439725952 INP_ALL 4:=O (H (I (G jy))) (E nN J) (by decide +kernel)
lemma rt:X ks af 6:=O (F (I (G jy))) (E sY (E (Y 3967 pc) J)) (by decide +kernel)
lemma yw:T ic af 8 kP:=N (I (I (G jy))) (E (Y 3967 nI) (E (Y 3967 qo) (E (Y 3967 nq) (E rt J)))) (by decide +kernel)
lemma yu:T ic aj 8 jY:=N (G (G (H jy))) (E (Y 4094 oS) (E (Y 4094 nI) (E (Y 4094 qo) (E (Y 4094 pb) (E (Y 4094 nf) (E (Y 4094 nq) (E (Y 4094 rr) (E (Y 4094 nG) (E (Y 4094 sX) (E (Y 4094 nN) (E (Y 4094 qp) (E (Y 4094 oF) (E (Y 4094 rs) (E (Y 4094 uK) (E qZ J))))))))))))))) (by decide +kernel)
lemma yv:T ic INP_ALL 8 jM:=N (H (G (H jy))) (E oS (E nI (E qo (E pb (E nf (E nq (E nG (E sX (E nN (E rs J)))))))))) (by decide +kernel)
lemma yx:T ic INP_ALL 8 jY:=B 63 (I (F (F jq))) yu (rootFree_reqMono (F (G (H jy))) yv)
lemma yz:T ic INP_ALL 8 kP:=B h6 (F (F (H jx))) yw yx
lemma yB:T ic INP_ALL 8 kn:=B ie (F (I (F jq))) yy yz
lemma yC:T ic INP_ALL 8 []:=B il (H (F (F jq))) yA yB
lemma ru:X ic INP_ALL 8:=subRefuteFrom_of_rootFree yC
lemma ow:X lq INP_ALL 8:=U _ (I (G (H jy))) (Y 2995 ru)
lemma rx:X mJ INP_ALL 6:=U _ (G (H (H jy))) (Y 1679 qg)
lemma qq:X pM INP_ALL 6:=U _ (H (H (H jy))) (Y 1691 sJ)
lemma ry:X mK INP_ALL 5:=U _ (F (H (H jy))) (Y 2744 lJ)
lemma pf:X mL INP_ALL 5:=U _ (I (H (H jy))) (Y 2744 lJ)
lemma nO:X kI INP_ALL 5:=U _ (G (F (H jy))) (Y 3252 lI)
lemma rz:X 939757056 INP_ALL 5:=U _ (H (F (H jy))) (Y 3612 oq)
lemma pd:X pN INP_ALL 3:=U _ (F (F (H jy))) (Y 2737 rs)
lemma sZ:X 63250108032 INP_ALL 4:=O (I (F (H jy))) (E pd J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yE:T hG ae 10 k4:=N (G (I (H jy))) (E sW (E (Y 3583 pe) (E (Y 3583 ow) (E uI (E (Y 3583 lS) (E sD (E (Y 3583 np) (E (Y 3583 rx) (E (Y 3583 qq) (E oN (E (Y 3583 lI) (E (Y 3583 qd) (E (Y 3583 m3) (E (Y 3583 nF) (E (Y 3583 oq) (E (Y 3583 nC) (E (Y 3583 rq) (E (Y 3583 qk) (E (Y 3583 nJ) (E (Y 3583 nL) (E (Y 3583 ry) (E (Y 3583 pf) (E (Y 3583 nO) (E (Y 3583 rz) (E (Y 3583 sZ) (E oG (E sC (E nD (E rf (E o9 (E uJ (E (Y 3583 pd) (E (Y 3583 oi) (E (Y 3583 os) (E (Y 3583 oM) J))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma yF:T hG ae 10 []:=B ie (G (F (G jw))) yD yE
lemma uM:X hG ae 10:=subRefuteFrom_of_rootFree yF
lemma uN:X lr ad 10:=U _ (H (I (H jy))) (Z (F (I (H jy))) uM)
lemma uY:X 67612438400 ad 10:=U _ (I (I (H jy))) (Z (G (G (F jy))) uN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yG:X ix an 9:=O (H (G (F jy))) (E (Z (H (G (F jr))) rk) (E (Z (F (F (G jr))) rl) (E (Y 2015 ry) (E (Y 2015 lI) (E (Y 2015 lJ) J))))) (by decide +kernel)
lemma yR:T hG an 10 []:=N (F (G (F jy))) (E yG J) (by decide +kernel)
lemma yP:T hG aE 10 iO:=rootFree_of_subRefuteFrom _ (Z (I (G (F jy))) uM)
lemma uO:X mL ao 6:=U _ (G (H (F jy))) (Z (H (H (F jy))) oN)
lemma yH:X kI ao 6:=U _ (F (H (F jy))) (Z (H (H (F jy))) oN)
lemma yI:X k0 ao 6:=U _ (I (H (F jy))) (Z (G (F (H jw))) oO)
lemma yJ:X mJ ao 7:=U _ (G (F (F jy))) (Z (I (H (I jv))) sF)
lemma yK:X mD ao 4:=U _ (H (F (F jy))) (Z (H (H (G jr))) oG)
lemma rA:X kH ao 9:=O (F (F (F jy))) (E uO (E yH (E yI (E yJ (E (Y 3071 np) (E yK J)))))) (by decide +kernel)
lemma yN:T hG az 10 kQ:=N (I (F (F jy))) (E (Z (G (I (F jy))) rA) J) (by decide +kernel)
lemma s3:X jJ ap 7:=U _ (H (I (F jy))) (Z (G (H (G jx))) rm)
lemma yL:T hG ap 10 jS:=N (F (I (F jy))) (E s3 J) (by decide +kernel)
lemma rB:X mM ad 4:=U _ (I (I (F jy))) (Z (I (H (G jr))) me)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yM:T hG ad 10 i8:=N (G (G (I jy))) (E (Y 4063 pe) (E (Y 4063 ow) (E (Y 4063 lS) (E (Y 4063 np) (E (Y 4063 rx) (E (Y 4063 qq) (E rk (E (Y 4063 lI) (E (Y 4063 qd) (E (Y 4063 m3) (E (Y 4063 nF) (E (Y 4063 lJ) (E (Y 4063 oq) (E (Y 4063 nC) (E (Y 4063 qk) (E (Y 4063 nJ) (E (Y 4063 nL) (E (Y 4063 ry) (E (Y 4063 pf) (E (Y 4063 nO) (E (Y 4063 rz) (E (Y 4063 sZ) (E oL (E rB (E (Y 4063 pd) (E (Y 4063 oi) (E (Y 4063 os) (E (Y 4063 oM) J)))))))))))))))))))))))))))) (by decide +kernel)
lemma yO:T hG ad 10 jS:=B h6 (H (G (I jy))) yL (rootFree_reqMono (F (G (I jy))) yM)
lemma yQ:T hG ad 10 kQ:=B hY (F (F (F jv))) yN yO
lemma yS:T hG ad 10 iO:=B h5 (I (G (I jy))) yP yQ
lemma yT:T hG ad 10 []:=B hX (F (F (I jr))) yR yS
lemma rI:X hG ad 10:=subRefuteFrom_of_rootFree yT
lemma ta:X mN ad 7:=U _ (G (H (I jy))) (Z (H (H (I jy))) qj)
lemma s4:X mO INP_ALL 8:=U _ (F (H (I jy))) (Y 990 nH)
lemma ox:X kJ INP_ALL 8:=U _ (I (H (I jy))) (Y 3513 s4)
lemma s7:X 15036112896 INP_ALL 5:=U _ (G (F (I jy))) (Y 1449 o3)
lemma s8:X 30072225792 INP_ALL 5:=U _ (H (F (I jy))) (Y 2650 q6)
lemma qr:X pO INP_ALL 6:=U _ (F (F (I jy))) (Y 3642 qq)
lemma uZ:X 64440483840 INP_ALL 6:=U _ (I (F (I jy))) (Y 2682 qr)
abbrev s9:List St:=(Rq g7 lO fm ah jc gU 0x820820820820820820820820 0x9659a69a69a38e3924861862 11).flatMap (kidsL g7 gU 0x820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y9:(Rq g7 lO fm ah jc gU 0x820820820820820820820820 0x9659a69a69a38e3924861862 11).all (fun s=>!isGoalW lO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y8:(s9.take 5).all (Fn g7 lO lt gU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y7:(s9.drop 5).all (Fn g7 lO lt gU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jz:((((((((((chkTr (unpackSw 0x7937d78168558948d860d6516906cf70e7521cb20a045084) mx jJ a1 bj)&&(bj.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x6db8493d556124f0c37598c74535df2cd14161a7883144a018e00288b41758b80f5097d43484c8) kl ib ax bE))&&(chkTr (unpackSw 0x319531b48960f7a10431c934f4d565b7e108621839e50c6928242563dc10628c41259871e8a42d845e) lD kl a1 bH))&&((((bH.all (fun a=>ax.contains a))&&(chkTr (unpackSw 0xce3d254f6d225184d3464c36461c57c11434585d574f2d78d31014135a170d2a389f32148960919f51b221) kK kl a1 bH))&&(checkNodeS g7 lO lt gU iH 9316515 11 fb))&&(chkTr (unpackSw 0x7937d68178558948d860d6506916cf70e7524d555734f3d11ca20b24b0440850c5) kB jJ aC bj)))&&((((chkTr (unpackSw 0x38868b08980a20c5073546570477d61d84d34537511588d02d35cd41672310a8a229059f31f62201079c1964a23d66ca0e2) mG ib aC bE)&&(chkTr (unpackSw 0x1f0600a10e212316461f6606a16e2723764) kK oB INP_ALL cv))&&(checkNodeS g7 lO lt gU iH 9316515 11 fc))&&(chkTr (unpackSw 0x6d88643d254c25e0c674c5cc61348771758b6955096544c8) mt iN ag aW)))&&((((checkNodeS ib r5 py gR iH 9058529 8 fd)&&(chkTr (unpackSw 0x7937d78168588948d560d6516906d270e74f51855830734b38a3cc4084491cb0450840c6) lD ib aP a4))&&(a4.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x1151580970d60130548a171b40f289) 817892352 l6 ah a6)))&&(((((((chkTr (unpackSw 0x6d88643d255e24c0c6613717695654) l8 l8 ag c9)&&(c9.all (fun a=>ae.contains a)))&&(checkNodeS kk 543164928 411042816 kZ kg 2210 7 fe))&&(aH.all (fun a=>ah.contains a)))&&((((aH.all (fun a=>ag.contains a))&&(checkNodeS vY 543230464 411206656 gR 32 32 8 ff))&&(chkTr (unpackSw 0x7997da81e85d89c8db51855730734838c3cb40a4490860c5) kK vY aP da))&&(da.all (fun a=>aH.contains a))))&&((((chkTr (unpackSw 0x79b7cf8438898d561d6516896c570b75748b4cd5095415875cb3113c24084481851c22032442842c10050c6) mP ib aP a4)&&(chkTr (unpackSw 0x39769809681321435d65e05c7d91de4d84457461448c12dc5d670511088d29031061c00a7871844966ca0e2) kL jg ah bF))&&(chkTr (unpackSw jZ) kB kx ah a7))&&(chkTr (unpackSw 0x7937d78168558948d86136546956d67177584d751630734b38a3c940844c045084) kz mC ah b7)))&&((((checkNodeS g7 lO lt gU kN 2512094898338 11 fg)&&(aP.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x7e182465b69e4d551834f3921c920c043086) kz kk aA db))&&(db.all (fun a=>aH.contains a)))))&&(((((((chkTr (unpackSw 0x79a7c880884288e8d461c64a6826c47107564844c750a54158d5c43023493883c340844a1831cb2452c20c6) mQ ib aA a4)&&(chkTr (unpackSw 0x6ce8503d255124f0cd7608d25e32e115f61a78e32049d19b01a71489129511468880f088642) 23997276160 kl INP_ALL c3))&&(checkNodeS g7 lO lt gU iH 9312419 11 fh))&&(aA.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw 0x6d40d72533d88554d56600631df3647e17232814068834956210031a131e79b5186a408621e3928127642d2) mN i7 ah a3)&&(chkTr (unpackSw 0x704a0880cb10914c1931d62142572952d831f3623a03e342146449f4e35225615a05e461f6626a06e37217647e3822) mP oB INP_ALL cv))&&(chkTr (unpackSw 0x451931d72152562942d831f3633a13e242046461f6606a16e27237647e3) pP oB INP_ALL cv))&&(chkTr (unpackSw 0x15208f00d0d011104e) mQ pP INP_ALL fj)))&&((((chkTr (unpackSw 0x4580f8508d278d7d188e65d2152562d81931d7294) 32220241920 mu INP_ALL cL)&&(chkTr (unpackSw 0x8e37e18a282214504310408444b34940a38c3c830774a64c70868b6c96072c81cb28920a5d74d5596516) iN jj INP_ALL bu))&&(chkTr (unpackSw kq) mw i0 INP_ALL cw))&&(chkTr (unpackSw 0x8c980a78c84788b7c81550960180d31170542ca2075d651344f39031075b69c61c) kr pK INP_ALL fk)))&&((((checkNodeS 32220243840 6448824960 25771418880 hV lP 0x258e38e38e38e38e38e3861861861861 9 fl)&&(chkTr (unpackSw 0xcc3cb54a6c72488490643634c965f1e07e115e45d5c77592df8db1074175a171328989501930749f19b7833a1509) i6 kH ah ch))&&(ch.all (fun a=>ao.contains a)))&&(checkNodeS n9 37748864 268960768 511 0 0 4 []))))&&(((((((chkTr (unpackSw 0x6606a161f7236e27640600a101f1230e2164) mA n9 ah ci)&&(ci.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x4d551359634938730840a3cb44c1c720766169f6207226e376405f0a00211230e21648a2) mM jQ ah au))&&(chkTr (unpackSw 0x51338d1da21919b29d25c2de66069f6217236e276406009f0211230e2164) mq jQ ah au))&&((((chkTr (unpackSw 0x1da21b19929d25c2de6606a161f7236e27640600a101f1230e2164) 19634061312 n9 ah ci)&&(chkTr (unpackSw jZ) mo jQ ah au))&&(checkNodeS g7 lO lt gU 0x820820820820820820820820 0x9659a69a69a38e3924861862 11 fm))&&(ah.all (fun a=>a==h6||aA.contains a))))&&((((jc.all (fun r=>[h6,iI,hY,h5].contains r))&&(ah.all (fun a=>a==iI||aP.contains a)))&&(ah.all (fun a=>a==h5||aC.contains a)))&&(ah.all (fun a=>a==hY||a1.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yU:X mx a1 7:=U _ (G (G (G jz))) (Z (H (G (G jz))) s3)
lemma qs:X kl ax 8:=U _ (F (G (G jz))) (Z (I (F (F jw))) sL)
lemma yV:X lD a1 8:=U _ (I (G (G jz))) (Z (G (H (G jz))) qs)
lemma yW:X kK a1 8:=U _ (H (H (G jz))) (Z (G (H (G jz))) qs)
lemma zq:T g7 a1 11 []:=N (F (H (G jz))) (E yU (E yV (E yW (E (Y 3063 np) J)))) (by decide +kernel)
lemma yX:X kB aC 7:=U _ (I (H (G jz))) (Z (H (G (G jz))) s3)
lemma yY:X mG aC 8:=U _ (G (F (G jz))) (Z (I (F (F jw))) sL)
lemma qt:X kK INP_ALL 7:=U _ (H (F (G jz))) (Y 1807 o6)
lemma zo:T g7 aC 11 iD:=N (F (F (G jz))) (E yX (E uu (E yY (E (Y 3575 qt) J)))) (by decide +kernel)
lemma yZ:X mt ag 6:=U _ (I (F (G jz))) (Z (F (F (F jt))) o2)
lemma qu:X ib an 8:=O (G (I (G jz))) (E (Z (F (F (G jr))) yZ) (E (Z (F (F (G jr))) so) (E (Z (H (G (F jr))) ns) (E (Y 2015 lI) J)))) (by decide +kernel)
lemma y2:X lD aP 8:=U _ (H (I (G jz))) (Z (F (I (G jz))) qu)
lemma y0:X 817892352 ah 4:=U _ (I (I (G jz))) (Z (I (H (H jr))) q2)
lemma qv:X l8 ag 4:=U _ (G (G (H jz))) (Z (H (G (H jz))) rf)
lemma uQ:X kk aH 7:=O (F (G (H jz))) (E (Z (I (G (H jz))) y0) (E (Z (G (H (H jz))) qv) J)) (by decide +kernel)
lemma y1:X vY aH 8:=O (H (H (H jz))) (E uQ J) (by decide +kernel)
lemma y3:X kK aP 8:=U _ (F (H (H jz))) (Z (I (H (H jz))) y1)
lemma y4:X mP aP 8:=U _ (G (F (H jz))) (Z (F (I (G jz))) qu)
lemma uR:X kL ah 9:=U _ (H (F (H jz))) (Z (G (I (G jq))) uA)
lemma uS:X kB ah 6:=U _ (F (F (H jz))) (Z (G (F (G ju))) qa)
lemma uT:X kz ah 6:=U _ (I (F (H jz))) (Z (H (H (F jw))) sK)
lemma zm:T g7 aP 11 ia:=N (G (I (H jz))) (E y2 (E y3 (E y4 (E (Z (H (I (H jz))) uR) (E (Z (H (I (H jz))) uS) (E (Y 3831 nc) (E (Z (H (I (H jz))) uT) J))))))) (by decide +kernel)
lemma y5:X kz aA 7:=U _ (F (I (H jz))) (Z (I (I (H jz))) uQ)
lemma y6:X mQ aA 8:=U _ (G (G (F jz))) (Z (F (I (G jz))) qu)
lemma rC:X 23997276160 INP_ALL 7:=U _ (H (G (F jz))) (Y 3674 qi)
lemma zk:T g7 aA 11 j0:=N (F (G (F jz))) (E y5 (E y6 (E (Z (I (G (F jz))) uR) (E (Y 3959 rC) J)))) (by decide +kernel)
lemma zd:X mN ah 8:=U _ (G (H (F jz))) (Z (H (F (H jq))) oP)
lemma rD:X mP INP_ALL 7:=U _ (H (H (F jz))) (Y 1807 o6)
lemma uU:X pP INP_ALL 7:=U _ (F (H (F jz))) (Y 1807 o6)
lemma rE:X mQ INP_ALL 7:=U _ (I (H (F jz))) (Y 939 uU)
lemma s5:X 32220241920 INP_ALL 7:=U _ (G (F (F jz))) (Y 1958 o7)
lemma s6:X iN INP_ALL 5:=U _ (H (F (F jz))) (Y 3252 lI)
lemma pg:X mw INP_ALL 5:=U _ (F (F (F jz))) (Y 2866 pb)
lemma oT:X kr INP_ALL 5:=U _ (I (F (F jz))) (Y 2467 oS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rF:X 32220243840 INP_ALL 9:=O (G (I (F jz))) (E ov (E np (E o7 (E qt (E rD (E nc (E rE (E s5 (E s6 (E pg (E nF (E oT (E nB (E nC (E nu (E ou (E rq (E nL (E s7 (E s8 (E oM J))))))))))))))))))))) (by decide +kernel)
lemma ze:X i6 ah 9:=U _ (H (I (F jz))) (Z (F (I (F jz))) rA)
lemma uV:X n9 ah 4:=O (I (I (F jz))) J (by decide +kernel)
lemma zf:X mA ah 4:=U _ (G (G (I jz))) (Z (H (G (I jz))) uV)
lemma zg:X mM ah 4:=U _ (F (G (I jz))) (Z (I (F (G ju))) on)
lemma zh:X mq ah 4:=U _ (I (G (I jz))) (Z (I (F (G ju))) on)
lemma zi:X 19634061312 ah 4:=U _ (G (H (I jz))) (Z (H (G (I jz))) uV)
lemma zj:X mo ah 4:=U _ (H (H (I jz))) (Z (I (F (G ju))) on)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl:T g7 ah 11 jc:=N (F (H (I jz))) (E zd (E uB (E (Y 4087 rF) (E ze (E uT (E uS (E (Y 4087 qt) (E (Y 4087 np) (E (Y 4087 rC) (E zf (E zg (E zh (E zi (E zj (E (Y 4087 qk) (E (Y 4087 rq) J)))))))))))))))) (expandR g7 lO lt gU 0x820820820820820820820820 8 (Rq g7 lO fm ah jc gU 0x820820820820820820820820 0x9659a69a69a38e3924861862 11) y9 (all_first s9 (Fn g7 lO lt gU 0x820820820820820820820820 10) 5 y8 y7))
lemma zn:T g7 ah 11 j0:=B h6 (I (H (I jz))) zk (rootFree_reqMono (G (F (I jz))) zl)
lemma zp:T g7 ah 11 ia:=B iI (H (F (I jz))) zm zn
lemma zr:T g7 ah 11 iD:=B h5 (F (F (I jz))) zo (rootFree_reqMono (F (I (G jx))) zp)
lemma zt:T g7 ah 11 []:=B hY (I (F (I jz))) zq zr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:((((((((((chkTr (unpackSw 0x4c949b58f5615c334b31d3e344519a2602c264268361e7056e47460060df7a4) j8 g7 al bk)&&(bk.all (fun a=>ah.contains a)))&&(checkNodeS im 7019252352 60609438976 k9 0x820820820820820820820820820820820820 0x8259a69a69e79e79e78e39249618618a28a3 12 fn))&&(aD.all (fun a=>ad.contains a)))&&((((aD.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x590930df10d1471991da21426028e2da35d3973e345d4db5615db65e6e47e4) jI md af bI))&&(bI.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x39168e09281120d5103636600647d11df4e245d7511518e32d95dc41772211c89029359631c6100167a21964843c46e2256) kL jI ad dc)))&&((((dc.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x6e385d3cb5572510c57618db4495d52cf14361f307660348) kA kJ INP_ALL cj))&&(chkTr (unpackSw 0x38a68908c80820b5073626480641e34df45074a1508e22d15cd41670710d89f29759331c61300a3c46d6256) 49404373888 kG INP_ALL cf))&&(chkTr (unpackSw pQ) 50164067200 ic INP_ALL cu)))&&((((chkTr (unpackSw 0x11015208f0d100d04e5968a271c28a) 50176122880 mO INP_ALL c8)&&(chkTr (unpackSw i2) 57982283136 ib INP_ALL bX))&&(checkNodeS im 7019252352 60609438976 k9 hE 0x279e79e79e69a69a69a69a69a69a69a59659659659659649249249249249249249248e38e38e38e38e28a28a28a1861 12 fo))&&(ad.all (fun a=>a==iI||aD.contains a))))&&(((((((chkTr (unpackSw 0x8dc7ca89081678415904710d09345d34b39764c698214) im im ae de)&&(de.all (fun a=>ad.contains a)))&&(chkKill im 12 14 aC))&&(chkTr (unpackSw 0x4d559634938830740a3cb44c6436826017046c57467e18a2) i9 g7 ah bk))&&((((chkTr (unpackSw 0x1025885cc50954a4874cb88e8d280f85078d7d171a) i9 i9 ak df)&&(df.all (fun a=>ah.contains a)))&&(chkKill i9 11 14 aG))&&(chkKill iX 11 14 ay)))&&((((chkKill im 12 14 aO)&&(chkKill jo 10 14 bo))&&(chkKill im 12 14 aE))&&(aE.all (fun a=>ad.contains a))))&&((((chkKill im 12 14 ae)&&(chkTr (unpackSw 0x4ce50e48258855a5e035039a30440a3dc4621c42021812812592df69c6037027610430840051637e28227a3) ky iX al bZ))&&(chkKill ky 11 14 aP))&&(aP.all (fun a=>al.contains a)))))&&(((((((chkKill i9 11 14 aV)&&(aV.all (fun a=>ak.contains a)))&&(chkKill iX 11 14 cx))&&(cx.all (fun a=>ai.contains a)))&&((((chkTr (unpackSw kW) g7 g7 aq bk)&&(chkKill g7 11 14 cy))&&(cy.all (fun a=>aq.contains a)))&&(chkKill ky 11 14 bz)))&&((((chkKill im 12 14 aD)&&(chkKill j8 11 14 al))&&(chkTr (unpackSw 0x4cb52349d5915515c53493a131b4213e34431ca22219c2a32612c46446a461e7036c574604509f0061240df7e18a2) j8 g7 ao bk))&&(chkKill j8 11 14 a1)))&&((((a1.all (fun a=>ao.contains a))&&(chkKill i9 11 14 aS))&&(chkKill iX 11 14 cz))&&(cz.all (fun a=>ai.contains a)))))&&(((((((chkKill g7 11 14 cA)&&(cA.all (fun a=>aq.contains a)))&&(chkKill hU 11 14 aL))&&(chkKill j8 11 14 az))&&((((chkKill j8 11 14 ao)&&(chkKill g7 11 14 aA))&&(chkKill i9 11 14 aU))&&(aU.all (fun a=>ak.contains a))))&&((((chkTr (unpackSw 0x55a6d40c22483e084e4dd6570451cb3637d159971310128741f88d51b3a15de464) 511303680 i7 af a3)&&(chkTr (unpackSw 0xce3c255a6d42488601525de10d40159971328789f00f30349b6151897a108f51b) lC 7866270 af bl))&&(bl.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0xdb16100f04911581b85c8dc7907ca8966de61264c71824c18e2943953d8456311354417497) pR mI af cg)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qw:X g7 ah 11:=subRefuteFrom_of_rootFree zt
lemma u0:X j8 al 11:=U _ (G (G (G jA))) (Z (H (G (G jA))) qw)
lemma zu:T im aD 12 []:=N (F (G (G jA))) (E (Z (I (G (G jA))) qc) (E (Z (I (G (G jA))) rG) (E (Z (I (G (G jA))) uW) (E (Z (I (G (G jA))) uX) (E (Y 3807 rH) (E (Z (I (G (G jA))) uY) (E (Z (I (G (G jA))) rI) (E (Z (I (G (G jA))) o0) (E (Z (I (G (G jA))) ta) (E (Y 3807 o7) (E (Y 3807 ow) (E (Y 3807 ox) (E (Z (I (G (G jA))) ns) (E (Z (I (G (G jA))) lX) (E (Z (I (G (G jA))) om) (E (Z (I (G (G jA))) rB) (E (Z (I (G (G jA))) nl) (E (Z (I (G (G jA))) ot) (E (Y 3807 nL) (E (Y 3807 s7) (E (Y 3807 s8) (E (Y 3807 nB) (E (Y 3807 uZ) (E (Z (G (H (G jA))) u0) J)))))))))))))))))))))))) (by decide +kernel)
lemma u2:X jI af 9:=U _ (H (H (G jA))) (Z (F (H (G jA))) ux)
lemma tb:X kL ad 9:=U _ (I (H (G jA))) (Z (G (F (G jA))) u2)
lemma rJ:X kA INP_ALL 8:=U _ (H (F (G jA))) (Y 3900 ox)
lemma tc:X 49404373888 INP_ALL 8:=U _ (F (F (G jA))) (Y 3509 nM)
lemma td:X 50164067200 INP_ALL 8:=U _ (I (F (G jA))) (Y 2995 ru)
lemma te:X 50176122880 INP_ALL 8:=U _ (G (I (G jA))) (Y 3513 s4)
lemma qx:X 57982283136 INP_ALL 7:=U _ (H (I (G jA))) (Y 3508 nm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zv:T im ad 12 [iI]:=N (F (I (G jA))) (E (Y 4063 rH) (E uY (E rI (E rG (E uW (E uX (E qf (E tb (E (Y 4063 rF) (E (Y 4063 ow) (E (Y 4063 ox) (E (Y 4063 rJ) (E (Y 4063 pe) (E (Y 4063 tc) (E (Y 4063 td) (E (Y 4063 te) (E qc (E p9 (E ta (E (Y 4063 o7) (E (Y 4063 nm) (E (Y 4063 lS) (E sE (E (Y 4063 ov) (E (Y 4063 np) (E (Y 4063 qt) (E (Y 4063 rD) (E (Y 4063 nc) (E (Y 4063 rE) (E (Y 4063 rC) (E (Y 4063 s5) (E (Y 4063 qx) (E rc (E (Y 4063 uZ) (E (Y 4063 rd) (E (Y 4063 rx) (E (Y 4063 qq) (E o0 (E ny (E q9 (E nt (E sK (E rk (E (Y 4063 nL) (E (Y 4063 s7) (E (Y 4063 s8) (E (Y 4063 nB) (E (Y 4063 s6) (E (Y 4063 lI) (E (Y 4063 oo) (E (Y 4063 q7) (E (Y 4063 qb) (E (Y 4063 qd) (E (Y 4063 m3) (E (Y 4063 nF) (E (Y 4063 oK) (E (Y 4063 lJ) (E ns (E lX (E om (E rB (E nl (E ot J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma zw:T im ad 12 []:=B iI (I (I (G jA))) zu zv
lemma ph:X im ad 12:=subRefuteFrom_of_rootFree zw
lemma tf:X im ae 12:=U _ (G (G (H jA))) (Z (H (G (H jA))) ph)
lemma E2:T gR aC 14 [63,m4,kO,ie,il,iw,h6,iI,hY,hX]:=killP (F (G (H jA))) (Z (H (I (F jw))) tf)
lemma u3:X i9 ah 11:=U _ (I (G (H jA))) (Z (H (G (G jA))) qw)
lemma qy:X i9 ak 11:=U _ (G (H (H jA))) (Z (H (H (H jA))) u3)
lemma E3:T gR aG 14 [63,kO,jW,ie,il,iw,h6,iI,hY,hX]:=killP (F (H (H jA))) (Z (F (H (H jw))) qy)
lemma E4:T gR ay 14 [63,m4,kO,jW,il,iw,h6,iI,hY,hX]:=killP (I (H (H jA))) (Z (F (H (G jw))) oI)
lemma E5:T gR aO 14 [63,m4,jW,ie,il,iw,h6,iI,hY,hX]:=killP (G (F (H jA))) (Z (F (G (G jw))) tf)
lemma E6:T gR bo 14 [m4,kO,jW,ie,il,iw,h6,iI,hY,hX]:=killP (H (F (H jA))) t5
lemma E7:T gR aE 14 [63,m4,kO,jW,ie,iw,h6,iI,hY,hX]:=killP (F (F (H jA))) (Z (I (F (H jA))) ph)
lemma E8:T gR ae 14 [63,m4,kO,jW,ie,il,iw,h6,iI,hY,hX]:=killP (G (I (H jA))) tf
lemma u4:X ky al 11:=U _ (H (I (H jA))) (Z (G (G (F ju))) oI)
lemma E9:T gR aP 14 [63,m4,kO,ie,il,iw,h6,h5,hY,hX]:=killP (F (I (H jA))) (Z (I (I (H jA))) u4)
lemma Fa:T gR aV 14 [63,kO,jW,ie,il,iw,h6,h5,hY,hX]:=killP (G (G (F jA))) (Z (H (G (F jA))) qy)
lemma Fb:T gR cx 14 [63,m4,kO,jW,il,iw,h6,h5,hY,hX]:=killP (F (G (F jA))) (Z (I (G (F jA))) oI)
lemma rK:X g7 aq 11:=U _ (G (H (F jA))) (Z (H (G (G jA))) qw)
lemma Fc:T gR cy 14 [63,m4,jW,ie,il,iw,h6,h5,hY,hX]:=killP (H (H (F jA))) (Z (F (H (F jA))) rK)
lemma Fd:T gR bz 14 [m4,kO,jW,ie,il,iw,h6,h5,hY,hX]:=killP (I (H (F jA))) (Z (H (G (F ju))) u4)
lemma Fe:T gR aD 14 [63,m4,kO,jW,ie,iw,h6,h5,hY,hX]:=killP (G (F (F jA))) (Z (I (G (G jA))) ph)
lemma Ff:T gR al 14 [63,m4,kO,jW,ie,il,iw,h6,h5,hY,hX]:=killP (H (F (F jA))) u0
lemma tg:X j8 ao 11:=U _ (F (F (F jA))) (Z (H (G (G jA))) qw)
lemma Fg:T gR a1 14 [63,m4,kO,ie,il,iw,h6,iI,h5,hX]:=killP (I (F (F jA))) (Z (G (I (F jA))) tg)
lemma Fh:T gR aS 14 [63,kO,jW,ie,il,iw,h6,iI,h5,hX]:=killP (H (I (F jA))) (Z (G (I (I jq))) qy)
lemma Fi:T gR cz 14 [63,m4,kO,jW,il,iw,h6,iI,h5,hX]:=killP (F (I (F jA))) (Z (I (I (F jA))) oI)
lemma Fj:T gR cA 14 [63,m4,jW,ie,il,iw,h6,iI,h5,hX]:=killP (G (G (I jA))) (Z (H (G (I jA))) rK)
lemma Fk:T gR aL 14 [m4,kO,jW,ie,il,iw,h6,iI,h5,hX]:=killP (F (G (I jA))) (Z (F (G (I jt))) q8)
lemma Fl:T gR az 14 [63,m4,kO,jW,ie,iw,h6,iI,h5,hX]:=killP (I (G (I jA))) (Z (G (I (F jy))) tg)
lemma Fm:T gR ao 14 [63,m4,kO,jW,ie,il,iw,h6,iI,h5,hX]:=killP (G (H (I jA))) tg
lemma Fo:T gR aA 14 [63,m4,kO,ie,il,iw,iI,h5,hY,hX]:=killP (H (H (I jA))) (Z (I (G (F jz))) qw)
lemma Fp:T gR aU 14 [63,kO,jW,ie,il,iw,iI,h5,hY,hX]:=killP (F (H (I jA))) (Z (I (H (I jA))) qy)
lemma vh:X 511303680 af 8:=U _ (G (F (I jA))) (Z (H (F (H jq))) oP)
lemma u7:X lC af 7:=U _ (H (F (I jA))) (Z (F (F (I jA))) ri)
lemma oU:X pR af 4:=U _ (I (F (I jA))) (Z (G (I (G jy))) uL)
abbrev mg:List St:=(Rq j9 r7 fu af ng gQ lP 0x269a59659659659249249249248e28a1 10).flatMap (kidsL j9 gQ lP 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zG:(Rq j9 r7 fu af ng gQ lP 0x269a59659659659249249249248e28a1 10).all (fun s=>!isGoalW r7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:(mg.take 15).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zE:((mg.drop 15).take 15).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zD:((mg.drop 30).take 15).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zC:((mg.drop 45).take 20).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zB:((mg.drop 65).take 15).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zA:((mg.drop 80).take 19).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zz:((mg.drop 99).take 16).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zy:(mg.drop 115).all (Fn j9 r7 pW gQ lP 9)=true:=by decide +kernel
abbrev nr:List St:=(Rt 59992968640 7033849984 fy af gQ 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10).flatMap (kidsL 59992968640 gQ 0x20820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zQ:(Rt 59992968640 7033849984 fy af gQ 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10).all (fun s=>!isGoalW 7033849984 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zP:(nr.take 20).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zO:((nr.drop 20).take 14).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zN:((nr.drop 34).take 30).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zM:((nr.drop 64).take 13).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zL:((nr.drop 77).take 16).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zK:(nr.drop 93).all (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js:((((((((((checkNodeS 46892321472 2734688896 44157632576 iE 32 33 6 fp)&&(chkTr (unpackSw 0x81a8548c888278e6d574970360f2152562d62841901d45035575c45854914c21450123d1451) mR kD af bi))&&(chkTr (unpackSw pS) ku mR af ck))&&(ck.all (fun a=>af.contains a)))&&((((chkTr (unpackSw 0x55a6d40c22483ce86059b71510328940f8a149561b00318930f7a151b5de) 5768576 iG af au)&&(chkTr (unpackSw 0x5556db0c32613cf8491e059571b10328940f8a119f2212e4) 7633633728 pR af dg))&&(dg.all (fun a=>af.contains a)))&&(checkNodeS pT 6496977024 18590991680 g6 iH 9316576 8 fq)))&&((((chkTr (unpackSw 0x8419f1e02222612a32e43133543963d541745869c) 29444126400 pT af dh)&&(dh.all (fun a=>af.contains a)))&&(checkNodeS oD 4276228 1314833 kZ 0 0 4 []))&&(chkTr (unpackSw 0x4d0990d310715f1991cf21b25529b2e139a3d441a46051c59c5e269d763823) 184550091 oD INP_ALL cB)))&&((((checkNodeS pU 2197815936 9797894219 iE kg kg 5 fr)&&(checkNodeS pV 2734688896 44157632619 gT l9 141408 7 fs))&&(chkTr (unpackSw pQ) 46892497600 pV af di))&&(di.all (fun a=>af.contains a))))&&(((((((chkTr (unpackSw iS) 79040 lY af bs)&&(chkTr (unpackSw 0x5546ce0c225a3c88604d364d0411d93477df59371910128740d89f60d18d68f20f7522d2) 436314112 iG af au))&&(chkTr (unpackSw 0xc53d75516dd24b8633541414535cd7592c78df395) mS ij INP_ALL a8))&&(checkNodeS j9 r7 pW gQ jR 0x219249649249259658a18e2 10 ft))&&((((aQ.all (fun a=>af.contains a))&&(aQ.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0xc53d75516dd26384b0463584d265e1e47cc1414535cd7592df8c731319f395221) oa ij INP_ALL a8))&&(chkTr (unpackSw 0x1f05f0990cd1071531a01df21a24e29f2d432435339e3d24144584a24e451c5585a26216616de7217a3864) lu oD INP_ALL cB)))&&((((chkTr (unpackSw 0x8508d278d89180f7ce) 688036416 lu INP_ALL cC)&&(checkNodeS j9 r7 pW gQ lP 0x269a59659659659249249249248e28a1 10 fu))&&(af.all (fun a=>a==kO||aQ.contains a)))&&(chkTr (unpackSw 0x6c785f3cd5532590c174c70b689648) 42530245056 ks af cw)))&&((((cw.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x5436db0d52613cf8494c21e059571b10328940f8a148119f5032215c62e4) 7635468736 pU af dj))&&(dj.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x6e48583de55224c0c67608d445a5ce2c814262179531b48f18900370e89a4145a028810269580f) 40812153216 lu INP_ALL cC))))&&(((((((chkTr (unpackSw 0x8168558d48987937d769c75a71a2152562d72941931d851608414210239044e40e) 7635468288 lu INP_ALL cC)&&(checkNodeS 42540468672 7029655680 35510812992 gT iH 9054304 7 fv))&&(chkTr (unpackSw 0x8638e36896cb74a70c60764824c2cb5575d70c51453d1451) lv kD ad bi))&&(chkTr (unpackSw 0x8c280878e85a89408c0120de11818f25b29549155d3d9) mT lv af bl))&&((((bl.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0xa10df1640220601236896c774c60a64870b3cd553) mh jh INP_ALL bp))&&(chkTr (unpackSw 0xc53d15576dd24b86314144d5d37592c78df) 20724842496 ij INP_ALL a8))&&(chkTr (unpackSw kX) 4981952 iG af au)))&&((((chkTr (unpackSw 0x5416c70d32593cd85f4c264858370911529b40f8a15c674c) 119275968 vU INP_ALL fw)&&(chkTr (unpackSw 0x8168558d48937987d768a6c974870760c64b2152562d72981941d308414210100239044e40d30e) 7518028224 pN INP_ALL fx))&&(checkNodeS 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10 fy))&&(chkTr (unpackSw 0x8c282078884e8947da14309a0090cf11505b2c920824d2931d95cf50e48d5505904dc45a39b3193da41b35e69c71a) i7 lv af bl)))&&((((checkNodeS 16357786560 6492783232 9865003328 gR l9 141474 7 fz)&&(chkTr (unpackSw 0x8c281a78884e89409e00c0d21182de21b19b24f2951da5d251c48f5505904ce45e39931b3db41935a69d61c) 50175934464 lv af bl))&&(chkTr (unpackSw 0x82085a8d488278e7c869a75670461064a2082d528318f51458649208201138e) kC i5 af aY))&&(chkTr (unpackSw kX) kU kz INP_ALL cU))))&&(((((((chkTr (unpackSw 0x8df8a281f1411040814533544163983d731575971c6992d51d4297213256198596) 11998593024 jj INP_ALL bu)&&(checkNodeS ja ni mU hV iH 9054433 8 fA))&&(chkTr (unpackSw 0x8d481a7a08428887ce15809e0140d810c0522d621c1922582981d05d551b49a55e59c4cf45a39930e3d941a75c69d) 238551040 kp af a2))&&(chkTr (unpackSw 0xc23ce5606da2488545e45a349f521) ji ji af aX))&&((((chkTr (unpackSw 0x59641028a71c1048a2) i7 ku ah dk)&&(dk.all (fun a=>ah.contains a)))&&(checkNodeS jN r8 pX gU jH 0x8649259628638a38a2 10 fB))&&(aA.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x5616e20df2603e38644c966004734b7cc59b72411928c42489e49562101518931b7985036983a18065c6464) pY ma ad bC)&&(chkTr (unpackSw 0x1418df7592c744d5d3) 7633633280 i5 ad aY))&&(checkNodeS iy r9 sc gT 0x20820820820820820820 0x209238e4924924924862 9 fC))&&(checkNodeS iy r9 sc gT hX 35996715298 9 fD)))&&((((ap.all (fun a=>ad.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma oV:X 46892321472 af 6:=O (G (G (G js))) (E oU J) (by decide +kernel)
lemma th:X mR af 7:=U _ (H (G (G js))) (Z (H (H (I jy))) qj)
lemma ti:X ku af 7:=U _ (F (G (G js))) (Z (I (G (G js))) th)
lemma u5:X 5768576 af 4:=U _ (G (H (G js))) (Z (I (H (G jr))) me)
lemma qz:X 7633633728 af 4:=U _ (H (H (G js))) (Z (F (H (G js))) oU)
lemma u6:X pT af 8:=O (I (H (G js))) (E ti (E u5 (E (Y 3967 nv) (E qz J)))) (by decide +kernel)
lemma u8:X 29444126400 af 8:=U _ (G (F (G js))) (Z (H (F (G js))) u6)
lemma tj:X oD INP_ALL 4:=O (F (F (G js))) J (by decide +kernel)
lemma rL:X 184550091 INP_ALL 4:=U _ (I (F (G js))) (Y 1357 tj)
lemma tk:X pU af 5:=O (G (I (G js))) (E oU (E (Y 3967 rL) J)) (by decide +kernel)
lemma zx:X pV af 7:=O (H (I (G js))) (E oV (E tk (E (Y 3967 rL) J))) (by decide +kernel)
lemma u9:X 46892497600 af 7:=U _ (F (I (G js))) (Z (I (I (G js))) zx)
lemma tm:X 79040 af 4:=U _ (G (G (H js))) (Z (F (G (H jt))) sg)
lemma va:X 436314112 af 4:=U _ (H (G (H js))) (Z (I (H (G jr))) me)
lemma oW:X mS INP_ALL 5:=U _ (F (G (H js))) (Y 2744 lJ)
lemma zH:T j9 aQ 10 []:=N (I (G (H js))) (E (Z (G (H (H js))) u7) (E (Z (G (H (H js))) oV) (E (Z (G (H (H js))) u8) (E (Z (G (H (H js))) u9) (E (Z (G (H (H js))) tm) (E (Z (G (H (H js))) rj) (E (Z (G (H (H js))) va) (E (Y 3963 nO) (E (Y 3963 nL) (E (Y 3963 nK) (E (Y 3963 nJ) (E (Z (G (H (H js))) oU) (E (Y 3963 oW) (E (Y 3963 lI) (E (Z (H (H (H js))) rg) J))))))))))))))) (by decide +kernel)
lemma oX:X oa INP_ALL 5:=U _ (F (H (H js))) (Y 2744 lJ)
lemma nP:X lu INP_ALL 4:=U _ (I (H (H js))) (Y 1357 tj)
lemma vb:X 688036416 INP_ALL 4:=U _ (G (F (H js))) (Y 2674 nP)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zI:T j9 af 10 ng:=N (H (F (H js))) (E u8 (E u9 (E u7 (E oV (E (Y 3967 lI) (E (Y 3967 nK) (E (Y 3967 nJ) (E (Y 3967 nL) (E (Y 3967 nO) (E (Y 3967 oW) (E (Y 3967 oX) (E (Y 3967 rz) (E (Y 3967 sZ) (E oU (E (Y 3967 nP) (E (Y 3967 vb) (E rj (E tm (E va (E (Y 3967 pd) (E (Y 3967 oi) J))))))))))))))))))))) (expandR j9 r7 pW gQ lP 7 (Rq j9 r7 fu af ng gQ lP 0x269a59659659659249249249248e28a1 10) zG (all_first mg (Fn j9 r7 pW gQ lP 9) 15 zF (all_next mg (Fn j9 r7 pW gQ lP 9) 15 15 zE (all_next mg (Fn j9 r7 pW gQ lP 9) 30 15 zD (all_next mg (Fn j9 r7 pW gQ lP 9) 45 20 zC (all_next mg (Fn j9 r7 pW gQ lP 9) 65 15 zB (all_next mg (Fn j9 r7 pW gQ lP 9) 80 19 zA (all_next mg (Fn j9 r7 pW gQ lP 9) 99 16 zz zy))))))))
lemma zJ:T j9 af 10 []:=B kO (F (F (H js))) zH zI
lemma vi:X j9 af 10:=subRefuteFrom_of_rootFree zJ
lemma rM:X 42530245056 af 6:=U _ (I (F (H js))) (Z (G (I (H js))) rt)
lemma tn:X 7635468736 af 5:=U _ (H (I (H js))) (Z (F (I (H js))) tk)
lemma tp:X 40812153216 INP_ALL 4:=U _ (I (I (H js))) (Y 2674 nP)
lemma pj:X 7635468288 INP_ALL 4:=U _ (G (G (F js))) (Y 2674 nP)
lemma rO:X 42540468672 af 7:=O (H (G (F js))) (E rM (E tn (E (Y 3967 tp) (E (Y 3967 pj) J)))) (by decide +kernel)
lemma rN:X lv ad 7:=U _ (F (G (F js))) (Z (H (H (I jy))) qj)
lemma zR:X mT af 7:=U _ (I (G (F js))) (Z (G (H (F js))) rN)
lemma pk:X mh INP_ALL 5:=U _ (H (H (F js))) (Y 2835 nf)
lemma pl:X 20724842496 INP_ALL 5:=U _ (F (H (F js))) (Y 2744 lJ)
lemma zS:X 4981952 af 4:=U _ (I (H (F js))) (Z (I (H (G jr))) me)
lemma qA:X 119275968 INP_ALL 3:=U _ (G (F (F js))) (Y 1683 um)
lemma qB:X 7518028224 INP_ALL 3:=U _ (H (F (F js))) (Y 3634 pd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj:X 59992968640 af 10:=O (F (F (F js))) (E u6 (E rO (E ti (E th (E zR (E rM (E tn (E (Y 3967 pk) (E (Y 3967 nv) (E (Y 3967 nB) (E (Y 3967 oK) (E (Y 3967 ry) (E (Y 3967 pf) (E (Y 3967 pl) (E (Y 3967 pc) (E qz (E (Y 3967 tp) (E (Y 3967 pj) (E u5 (E zS (E (Y 3967 qA) (E (Y 3967 qB) (E (Y 3967 nz) (E (Y 3967 nN) (E (Y 3967 oM) J))))))))))))))))))))))))) (expandR 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 7 (Rt 59992968640 7033849984 fy af gQ 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10) zQ (all_first nr (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9) 20 zP (all_next nr (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9) 20 14 zO (all_next nr (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9) 34 30 zN (all_next nr (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9) 64 13 zM (all_next nr (Fn 59992968640 7033849984 52959118656 gQ 0x20820820820820820820820820820820820820 9) 77 16 zL zK))))))
lemma rP:X i7 af 7:=U _ (I (F (F js))) (Z (G (H (F js))) rN)
lemma pn:X 16357786560 af 7:=O (G (I (F js))) (E oU (E qz (E sY J))) (by decide +kernel)
lemma tq:X 50175934464 af 7:=U _ (H (I (F js))) (Z (G (H (F js))) rN)
lemma vc:X kC af 4:=U _ (F (I (F js))) (Z (G (I (H jv))) ns)
lemma oy:X kU INP_ALL 5:=U _ (I (I (F js))) (Y 1690 m3)
lemma pm:X 11998593024 INP_ALL 5:=U _ (G (G (I js))) (Y 3252 lI)
lemma tr:X ja af 8:=O (H (G (I js))) (E oV (E vc (E (Y 3967 oy) (E (Y 3967 pm) J)))) (by decide +kernel)
lemma ts:X 238551040 af 4:=U _ (F (G (I js))) (Z (F (G (H jr))) nl)
lemma tu:X ji af 4:=U _ (I (G (I js))) (Z (H (H (G jr))) oG)
lemma vd:X i7 ah 8:=U _ (G (H (I js))) (Z (H (H (I js))) sN)
lemma Ag:T jN aA 10 []:=N (F (H (I js))) (E (Z (I (H (I js))) rP) (E (Z (I (H (I js))) pn) (E (Z (I (H (I js))) oV) (E (Z (I (H (I js))) tq) (E (Z (I (H (I js))) rt) (E (Z (I (H (I js))) tr) (E (Z (I (H (I js))) rO) (E (Z (I (H (I js))) ts) (E (Z (I (H (I js))) tu) (E (Y 3959 oy) (E (Y 3959 oT) (E (Z (I (G (F jz))) vd) J)))))))))))) (by decide +kernel)
lemma tv:X pY ad 7:=U _ (G (F (I js))) (Z (I (H (I jv))) sF)
lemma qC:X 7633633280 ad 4:=U _ (H (F (I js))) (Z (G (I (H jv))) ns)
lemma zV:T iy aE 9 []:=N (F (F (I js))) (E (Z (I (F (H jA))) nt) (E (Z (I (F (H jA))) tv) (E (Z (I (F (H jA))) ot) (E (Z (I (F (H jA))) oL) (E (Z (I (F (H jA))) o1) (E (Z (I (F (H jA))) lX) (E (Z (I (F (H jA))) qC) (E (Z (I (F (H jA))) o4) (E (Z (I (F (H jA))) oH) (E (Y 3551 pm) (E (Y 3551 nd) (E (Z (I (F (H jA))) re) (E (Z (I (G (F jy))) oP) J))))))))))))) (by decide +kernel)
lemma zT:T iy ap 9 oE:=N (I (F (I js))) (E (Z (G (I (I js))) nt) (E (Z (G (I (I js))) ot) (E (Z (G (I (I js))) oL) (E (Z (G (I (I js))) qC) (E (Z (H (F (F jw))) rP) (E (Z (H (F (F jw))) pn) J)))))) (by decide +kernel)
abbrev qH:List St:=(Rq jN r8 fN af k6 gU 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10).flatMap (kidsL jN gU 0x820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ad:(Rq jN r8 fN af k6 gU 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10).all (fun s=>!isGoalW r8 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ac:(qH.take 12).all (Fn jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ab:((qH.drop 12).take 19).all (Fn jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Aa:(qH.drop 31).all (Fn jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:((((((((((checkNodeS iy r9 sc gT kw 0x248e3924924924862 9 fE)&&(checkNodeS jN r8 pX gU jH 0x8249259628638a38a2 10 fF))&&(chkTr (unpackSw 0x69a38820208e51482071e40c2861125988a43071813421c26de3c62520cc558864) mV ln INP_ALL cs))&&(chkTr (unpackSw 0x8e21442ca5d645075c) 16106128335 mV INP_ALL dl))&&((((chkTr (unpackSw pZ) 16357785615 mF INP_ALL c4)&&(checkNodeS io lQ lR gT jm 596519009 8 fG))&&(chkTr (unpackSw 0xc114285f8e06896c774860a64c70b3cd44e5535d4) oc jh INP_ALL bp))&&(chkTr (unpackSw 0x8198478df8937817cd6c975971560364f2c72961841d05035445c15814864d210105144d40d) 218104640 jF ar aJ)))&&((((checkNodeS io lQ lR gT iH 9312354 8 fH)&&(checkNodeS io lQ lR gT hX 34938951842 8 fI))&&(checkNodeS io lQ lR gT iH 9312354 8 fJ))&&(chkTr (unpackSw pZ) 7633633287 j6 INP_ALL ct)))&&((((checkNodeS io lQ lR gT jm 596256930 8 fK)&&(jd.all (fun r=>[h5,iw,h6,il].contains r)))&&(iP.all (fun r=>[h6,iw,il].contains r)))&&(chkTr (unpackSw 0x1171580960d501305488b8cc80a8497877c869c390) iy io INP_ALL fL)))&&(((((((chkTr (unpackSw 0x69a3a020e08850281471a4142a010e58888231f19f01f49f3421d40604e03e22620e25624642e41645e4) sd oD INP_ALL cB)&&(chkTr (unpackSw 0x8cc80a78784988b7c81580960130d511705439069c) 11814044352 sd INP_ALL fM))&&(chkTr (unpackSw 0x7947da81a84e8888c261665c68e6d070a7444d651654d5875c13904094431ca20a2c5044084) 11814043648 r4 af dm))&&(dm.all (fun a=>ad.contains a)))&&((((checkNodeS jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10 fN)&&(af.all (fun a=>a==il||ap.contains a)))&&(k6.all (fun r=>[il,jW].contains r)))&&(af.all (fun a=>a==jW||aA.contains a))))&&((((checkNodeS gR nj mW g8 iH 9320677 14 fO)&&(chkKill g7 11 14 aQ))&&(chkKill ky 11 14 cD))&&(cD.all (fun a=>aj.contains a))))&&((((chkKill im 12 14 ap)&&(chkTr (unpackSw 0x50248e59a5485e03814193c745f20429c2e2685763161) ir ir af dn))&&(dn.all (fun a=>ah.contains a)))&&(chkTr (unpackSw iS) j7 j7 af bf))))&&(((((((chkTr (unpackSw 0x8c289480884e79a11808c0d201e41638a31c74c6487156896ca609293207513) 32220120990 jI af bd)&&(chkTr (unpackSw 0x4d25184a459e54c5c634d3a431f4193c74411df2011a029a25f2c26646866217066c17430600a00221220df15f7e17a3864) mX kE ag bg))&&(chkTr (unpackSw 0x39e69208c82420651835265e0467e41cc4d845e14c41970d10789f2815933dc0ca) od j7 ag bf))&&(checkNodeS gV je iQ gP kg 2145 11 fP))&&((((chkTr (unpackSw 0xd0520910ce10f1501991de21d25a29b2dc3503d249f4e45235605a15e265c6de7e2864) jj k3 aq aN)&&(chkTr (unpackSw 0xe04d0910d210f15019a1d921d25e29b2dc4994da51b55c59d5de61a69d6de7a0823864) oa k3 aq aN))&&(chkTr (unpackSw 0xd03d25516ce24f84d04e35e4dd1db7d914f44c5cb75b2c98c710940f58971b28388100f30348961b195789395221) n5 ij aq bh))&&(chkTr (unpackSw 0x1522d044d5ce7518cf11129c41959a89b0cf2623df5606db86108d20f38150269980d05f1cd3474cd6597c1007313) mS iY aq ca)))&&((((chkTr (unpackSw 0xd0520910ce10f1501cc20b24c3503d249f4e45235605a15e261f6626a16e4723760823) kI k3 aq aN)&&(checkNodeS lw 2734753920 52881929280 gT jm 579479714 9 fQ))&&(chkTr (unpackSw 0x2105b0d510f1491a41de25829232335d3d74a24dc620) lw lw ao dp))&&(dp.all (fun a=>aq.contains a))))&&((((chkTr (unpackSw i2) mY kG INP_ALL cf)&&(chkTr (unpackSw 0x4dd50548b5915515e335b3833094033c54611d92012812412df65e68661f7216e37640640a401f1060e11607e3864) od km ao bG))&&(chkTr (unpackSw 0x7a38630050c518b24b4975573113d161d6dd) mZ mV INP_ALL dl))&&(chkTr (unpackSw 0xd73c55516dd26384b0543541e01534415cd7592df8c711540358f71b2a188900330f49561b1a178908f395221) j7 ix ao dq))))&&(((((((dq.all (fun a=>ae.contains a))&&(checkNodeS gV je iQ gP nh 0x8a29249628a1 11 fR))&&(chkTr (unpackSw 0x4db48958f5615c335d30b3e34451da21b19a29d2602c265e6836027056e47460640a10201230e21627e47a2) mX kE al bg))&&(checkNodeS gV je iQ gP kg 2145 11 fS))&&((((chkTr (unpackSw 0x39a68e08882020251445d75114b8e32c55d741970d10789f2815933190073dc0ca) m0 kG INP_ALL cf)&&(chkTr (unpackSw iS) 25082032151 m0 INP_ALL dr))&&(chkTr (unpackSw lT) lx ic INP_ALL cu))&&(chkTr (unpackSw 0xd04e08f0d0111152) 42530404800 lx INP_ALL fT)))&&((((chkTr (unpackSw pS) 25082032128 ib INP_ALL bX)&&(chkTr (unpackSw 0x69a38820e08251482071e40c2921065988a43076de3d224c0c655886444c) 41876093376 ln INP_ALL cs))&&(chkTr (unpackSw lU) nU jh INP_ALL bp))&&(chkTr (unpackSw le) vZ jp INP_ALL bQ)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zU:T iy ad 9 ob:=N (G (G (G jB))) (E nt (E tv (E ot (E o1 (E lX (E qC (E o4 (E oH (E (Y 4063 pm) (E (Y 4063 nd) (E re J))))))))))) (by decide +kernel)
lemma zW:T iy ad 9 oE:=B h6 (H (G (I jy))) zT zU
lemma zX:T iy ad 9 []:=B h5 (I (G (I jy))) zV zW
lemma tw:X iy ad 9:=subRefuteFrom_of_rootFree zX
lemma Ae:T jN ap 10 jO:=N (H (G (G jB))) (E (Z (H (F (F jw))) rP) (E (Z (H (F (F jw))) pn) (E (Z (H (F (F jw))) oV) (E (Z (H (F (F jw))) tq) (E (Z (H (F (F jw))) rt) (E (Z (H (F (F jw))) tr) (E (Z (H (F (F jw))) rO) (E (Z (H (F (F jw))) ts) (E (Z (H (F (F jw))) tu) (E (Y 3935 oy) (E (Y 3935 oT) (E (Z (G (I (I js))) tw) J)))))))))))) (by decide +kernel)
lemma qD:X mV INP_ALL 6:=U _ (F (G (G jB))) (Y 1510 oQ)
lemma rQ:X 16106128335 INP_ALL 6:=U _ (I (G (G jB))) (Y 2531 qD)
lemma rR:X 16357785615 INP_ALL 6:=U _ (G (H (G jB))) (Y 2993 nG)
lemma z7:T io ad 8 []:=N (H (H (G jB))) (E (Y 4063 rQ) (E (Y 4063 rR) (E ss (E ot (E qC J))))) (by decide +kernel)
lemma qE:X oc INP_ALL 5:=U _ (F (H (G jB))) (Y 2835 nf)
lemma ve:X 218104640 ar 4:=U _ (I (H (G jB))) (Z (G (F (H jt))) lX)
lemma z5:T io ar 8 kn:=N (G (F (G jB))) (E (Y 4031 qE) (E (Y 4031 rQ) (E (Y 4031 rR) (E ve J)))) (by decide +kernel)
lemma z3:T io af 8 kR:=N (H (F (G jB))) (E (Y 3967 qE) (E (Y 3967 nI) (E (Y 3967 rQ) (E (Y 3967 rR) (E tk (E pn J)))))) (by decide +kernel)
lemma zY:T io ae 8 iP:=N (F (F (G jB))) (E (Y 3583 nI) (E (Y 3583 rQ) (E (Y 3583 rR) (E qe J)))) (by decide +kernel)
lemma qF:X 7633633287 INP_ALL 5:=U _ (I (F (G jB))) (Y 2481 nq)
lemma zZ:T io INP_ALL 8 jd:=N (G (I (G jB))) (E qo (E qF (E qE (E nI (E rL J))))) (by decide +kernel)
lemma z4:T io INP_ALL 8 iP:=B h5 (H (I (F jq))) zY (rootFree_reqMono (H (I (G jB))) zZ)
lemma z6:T io INP_ALL 8 kR:=B h6 (F (F (H jx))) z3 (rootFree_reqMono (F (I (G jB))) z4)
lemma z8:T io INP_ALL 8 kn:=B iw (H (I (H jx))) z5 z6
lemma z9:T io INP_ALL 8 []:=B il (H (F (F jq))) z7 z8
lemma vf:X io INP_ALL 8:=subRefuteFrom_of_rootFree z9
lemma oz:X iy INP_ALL 8:=U _ (I (I (G jB))) (Y 1011 vf)
lemma qG:X sd INP_ALL 4:=U _ (G (G (H jB))) (Y 1357 tj)
lemma tx:X 11814044352 INP_ALL 4:=U _ (H (G (H jB))) (Y 483 qG)
lemma vg:X 11814043648 af 4:=U _ (F (G (H jB))) (Z (I (G (H jB))) o4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Af:T jN af 10 k6:=N (G (H (H jB))) (E tr (E (Y 3967 oz) (E rO (E rP (E pn (E tq (E (Y 3967 rr) (E (Y 3967 qr) (E oV (E rM (E tn (E (Y 3967 pb) (E (Y 3967 pk) (E (Y 3967 q6) (E (Y 3967 oT) (E (Y 3967 lJ) (E (Y 3967 nd) (E (Y 3967 oy) (E (Y 3967 pm) (E sY (E (Y 3967 pc) (E oU (E qz (E (Y 3967 nP) (E (Y 3967 tp) (E (Y 3967 pj) (E (Y 3967 tx) (E tu (E vc (E ts (E vg (E (Y 3967 qA) (E (Y 3967 qB) (E (Y 3967 nz) (E (Y 3967 nN) (E (Y 3967 os) J)))))))))))))))))))))))))))))))))))) (expandR jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 7 (Rq jN r8 fN af k6 gU 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10) Ad (all_first qH (Fn jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 9) 12 Ac (all_next qH (Fn jN r8 pX gU 0x820820820820820820820820820820820820820820820820820820 9) 12 19 Ab Aa)))
lemma Ah:T jN af 10 jO:=B il (H (H (H jB))) Ae (rootFree_reqMono (F (H (H jB))) Af)
lemma Ai:T jN af 10 []:=B jW (I (H (H jB))) Ag Ah
lemma vk:X jN af 10:=subRefuteFrom_of_rootFree Ai
lemma Fq:T gR aT 14 iW:=N (G (F (H jB))) (E (Z (F (G (G jx))) vh) (E (Z (F (G (G jx))) vi) (E (Z (F (G (G jx))) vj) (E (Z (F (G (G jx))) vk) J)))) (by decide +kernel)
lemma Fr:T gR aQ 14 [63,m4,jW,ie,il,iw,iI,h5,hY,hX]:=killP (H (F (H jB))) (Z (H (H (H js))) rK)
lemma Fs:T gR cD 14 [m4,kO,jW,ie,il,iw,iI,h5,hY,hX]:=killP (F (F (H jB))) (Z (I (F (H jB))) uf)
lemma Ft:T gR ap 14 [63,m4,kO,jW,ie,iw,iI,h5,hY,hX]:=killP (G (I (H jB))) (Z (G (I (I js))) ph)
lemma vr:X ir af 9:=U _ (H (I (H jB))) (Z (F (I (H jB))) sQ)
lemma vn:X j7 af 9:=U _ (I (I (H jB))) (Z (I (G (H jx))) ql)
lemma Ba:X 32220120990 af 9:=U _ (G (G (F jB))) (Z (H (I (G jw))) qf)
lemma vl:X mX ag 9:=U _ (H (G (F jB))) (Z (H (H (H jx))) rn)
lemma Aj:X od ag 9:=U _ (F (G (F jB))) (Z (I (G (H jx))) ql)
lemma A7:T gV ag 11 []:=N (I (G (F jB))) (E vl (E Aj J)) (by decide +kernel)
lemma Ak:X jj aq 6:=U _ (G (H (F jB))) (Z (F (H (G jq))) qh)
lemma Al:X oa aq 6:=U _ (H (H (F jB))) (Z (F (H (G jq))) qh)
lemma Am:X n5 aq 6:=U _ (F (H (F jB))) (Z (H (H (F jy))) oN)
lemma An:X mS aq 6:=U _ (I (H (F jB))) (Z (H (F (I jq))) rl)
lemma Ao:X kI aq 6:=U _ (G (F (F jB))) (Z (F (H (G jq))) qh)
lemma vm:X lw aq 9:=O (H (F (F jB))) (E Ak (E Al (E Am (E An (E Ao J))))) (by decide +kernel)
lemma Ap:X lw ao 9:=U _ (F (F (F jB))) (Z (I (F (F jB))) vm)
lemma qI:X mY INP_ALL 8:=U _ (G (I (F jB))) (Y 3509 nM)
lemma Aq:X od ao 8:=U _ (H (I (F jB))) (Z (H (I (F jx))) sU)
lemma qJ:X mZ INP_ALL 6:=U _ (F (I (F jB))) (Y 2531 qD)
lemma Ar:X j7 ao 8:=U _ (I (I (F jB))) (Z (G (G (I jB))) sW)
lemma A5:T gV ao 11 iO:=N (H (G (I jB))) (E Ap (E (Y 3071 qI) (E Aq (E (Y 3071 nA) (E (Y 3071 oR) (E (Y 3071 qJ) (E (Y 3071 nM) (E Ar J)))))))) (by decide +kernel)
lemma As:X mX al 9:=U _ (F (G (I jB))) (Z (H (H (H jx))) rn)
lemma A3:T gV al 11 iA:=N (I (G (I jB))) (E As (E ql J)) (by decide +kernel)
lemma oA:X m0 INP_ALL 8:=U _ (G (H (I jB))) (Y 3509 nM)
lemma rS:X 25082032151 INP_ALL 8:=U _ (H (H (I jB))) (Y 1526 oA)
lemma po:X lx INP_ALL 8:=U _ (F (H (I jB))) (Y 2995 ru)
lemma qL:X 42530404800 INP_ALL 8:=U _ (I (H (I jB))) (Y 2547 po)
lemma rT:X 25082032128 INP_ALL 7:=U _ (G (F (I jB))) (Y 3508 nm)
lemma rU:X 41876093376 INP_ALL 6:=U _ (H (F (I jB))) (Y 1510 oQ)
lemma vo:X nU INP_ALL 5:=U _ (F (F (I jB))) (Y 2835 nf)
lemma qK:X vZ INP_ALL 5:=U _ (I (F (I jB))) (Y 1429 nA)
abbrev m7:List St:=(Rq gV je f4 INP_ALL hI gP 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11).flatMap (kidsL gV gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AM:(Rq gV je f4 INP_ALL hI gP 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11).all (fun s=>!isGoalW je s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AL:(m7.take 3).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AK:((m7.drop 3).take 10).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AJ:((m7.drop 13).take 3).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev tz:List St:=((m7.drop 16).take 1).flatMap (kidsL gV gP 0x820820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AE:((m7.drop 16).take 1).all (fun s=>!isGoalW je s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AD:(tz.take 17).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AC:(tz.drop 17).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AI:((m7.drop 16).take 1).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=(expandR gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 7 ((m7.drop 16).take 1) AE (all_first tz (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 9) 17 AD AC))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AH:((m7.drop 17).take 8).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AG:((m7.drop 25).take 18).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AF:(m7.drop 43).all (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:((((((((((chkTr (unpackSw 0xa15211235a301f49f0604e00e25621645e4) mj vZ INP_ALL fU)&&(chkTr (unpackSw 0x8f0cd15201004e11180f8508d278d7ce8916896c774c60a64870b3cd553) 620910912 jh INP_ALL bp))&&(chkTr (unpackSw 0x39a68e0888022205140607c845e14c8cc41970d10788129f59301f7873dc0ca84a) 117469632 jp INP_ALL bQ))&&(chkTr (unpackSw 0x6896ca74c64860770b80984a8cc7c878788b) 216372 jn INP_ALL cJ))&&((((checkNodeS gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a69a69a59659659659659659659659659659659249249249248e38e28a28a28a1 11 fV)&&(checkNodeS gV je iQ gP 32 32 11 ds))&&(chkTr (unpackSw qW) mK ij ao bh))&&(checkNodeS lq 2724203136 60541109248 hV jm 597043362 9 fW)))&&((((chkTr (unpackSw 0x39169209080d20e51135d65e05c7d91de4d244b74c14a8c75dd40570a10488129c59031060a01679319c4843d60e2) lx lq aR dt)&&(dt.all (fun a=>az.contains a)))&&(checkNodeS m1 7029655684 52948895091 gQ 32 32 10 fX))&&(checkNodeS gV je iQ gP 32 32 11 fY)))&&((((chkTr (unpackSw 0x4c25054815835445c63423833014053c444620b69d085823) oc kx aj a7)&&(checkNodeS m1 7029655684 52948895091 gQ iH 9054370 9 fZ))&&(checkNodeS gV je iQ gP 0x20820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69659659659659659659659659659659249249249248e38e28a28a28a1 11 f0))&&(ii.all (fun r=>[iw,iI,hY,h6,hX,il].contains r))))&&(((((((chkTr (unpackSw 0x405c0960e211014a19c1da21426028e2da31035d3973e345d4964db5615db62065e6e47a2) lr hG ar du)&&(du.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8f0d015204e00d111) jG j6 ai dv))&&(dv.all (fun a=>ai.contains a)))&&((((checkNodeS gV je iQ gP hX 39301830819 11 f1)&&(chkTr (unpackSw 0x6e28633e45602610df75f8c54465c22c314162379d31d49a19b02372188b40358828911b6a080838251421409a6603541c2) mY kH ak ch))&&(checkNodeS gV je iQ gP 32 33 11 f2))&&(checkNodeS gV je iQ gP 32 33 11 f3)))&&((((checkNodeS gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11 f4)&&(hI.all (fun r=>[kO,iI,hY,iw,h6,hX,ie,m4,63,il].contains r)))&&(g0.all (fun r=>[m4,iI,hY,iw,h6,hX,ie,63,il].contains r)))&&(g1.all (fun r=>[ie,iI,hY,iw,h6,hX,63,il].contains r))))&&((((g9.all (fun r=>[iw,iI,hY,h6,hX,63,il].contains r))&&(hO.all (fun r=>[63,iI,hY,h6,hX,il].contains r)))&&(g5.all (fun r=>[il,iI,hY,h6,hX].contains r)))&&(ip.all (fun r=>[h6,iI,hY,hX].contains r)))))&&(((((((INP_ALL.all (fun a=>a==hX||ag.contains a))&&(chkTr (unpackSw 0x68964874c70b31060a0047a219c496) 67612438462 gV INP_ALL aC))&&(checkNodeS gR nj mW g8 l7 9726524212267301 14 f5))&&(chkTr (unpackSw 0x39669c08482220a510354458417313) jl jl aH aI))&&((((chkTr (unpackSw 0x8d47d689381785879514204410108144e35040d38d7566587156936d46172c81ca287207) mT i1 ah aK)&&(chkTr (unpackSw 0x81e7868528987cc0990cd1130472de21b19924f2951db51d5514dd39c35c69a) 56720834560 li ag bA))&&(chkTr (unpackSw 0x49831218c61e0067a4) ix kE ah bg))&&(checkNodeS hH k7 kM gY iH 9324837 13 f6)))&&((((chkTr (unpackSw 0x460c61cc24c3523d24d855865e6de7e4864) jn jp aw aZ)&&(chkTr (unpackSw 0x1101520910cf00d04e58f5d251055148d4ce8a282271c69c28a20a) iY jn aw aZ))&&(aZ.all (fun a=>aw.contains a)))&&(chkTr (unpackSw 0x6c985b3d554f2610c374c8cc45862178930f49519b00370b88b4173956487c8354) p0 iY ax bj)))&&((((bj.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0x1f6070e26ca0a168916474c06064812370b) 55834791168 jn ax aZ))&&(chkTr (unpackSw 0x39669c09080a20452235865e0527cc1c64e445375914d8c72c15df42271c11688429058a30701f7871933ca0e284a256) j4 jG ax dw))&&(dw.all (fun a=>ap.contains a)))))&&(((((((chkTr (unpackSw 0x19f31f49f0441e234a4d065c7d608522338b51169d8170c52573e354b6dd8511062a440c59271e8982e44645e4) 7633661952 j4 ap dx)&&(dx.all (fun a=>ax.contains a)))&&(checkNodeS p3 6494896128 9866883072 g6 hX 38194530402 9 f7))&&(chkTr (unpackSw 0x7877cc80a8498888cb65e69c71e48d4d251054f58e5d13514121cb28c046084106) lG p3 ax dy))&&((((dy.all (fun a=>ap.contains a))&&(chkTr (unpackSw 0xc63d255e6d824c8640463524d865e1cc7e45de10140d59971328789f51b) kk kU ag bD))&&(checkNodeS 1022365440 543164928 479200512 iE 32 32 7 f8))&&(chkTr (unpackSw 0x81e8528987867cc69c6d075271660464a21024f2d22951831d05165514854d10840cd04d3ce) oe kD ag bi)))&&((((checkNodeS hH k7 kM gY hX 40358529381 13 f9)&&(ax.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x55e6d80c624c3e48524dd6570451cb3637d149861e00618c3127a451b3a15de464) 1022607360 i7 ag a3))&&(chkTr (unpackSw 0x910d015200d04f10e80e8508d278d7d188f69d65d20b1cb5174d7) oe nT aq aK)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ty:X mj INP_ALL 5:=U _ (G (G (G jC))) (Y 1365 qK)
lemma qM:X 620910912 INP_ALL 5:=U _ (H (G (G jC))) (Y 2835 nf)
lemma rV:X 117469632 INP_ALL 5:=U _ (F (G (G jC))) (Y 1429 nA)
lemma rW:X 216372 INP_ALL 5:=U _ (I (G (G jC))) (Y 3349 o5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AZ:T gV af 11 jT:=N (G (H (G jC))) (E vn (E (Y 3967 nM) (E (Y 3967 qI) (E (Y 3967 oA) (E (Y 3967 rS) (E (Y 3967 po) (E (Y 3967 qL) (E (Y 3967 nm) (E (Y 3967 qx) (E (Y 3967 rT) (E (Y 3967 oQ) (E (Y 3967 oR) (E (Y 3967 qn) (E rM (E (Y 3967 qD) (E (Y 3967 qJ) (E (Y 3967 rU) (E un (E (Y 3967 pk) (E (Y 3967 vo) (E (Y 3967 o5) (E (Y 3967 ty) (E (Y 3967 lI) (E (Y 3967 ol) (E (Y 3967 nA) (E (Y 3967 oo) (E (Y 3967 qb) (E (Y 3967 nq) (E (Y 3967 nK) (E (Y 3967 nO) (E (Y 3967 oS) (E (Y 3967 oW) (E (Y 3967 oX) (E (Y 3967 qE) (E (Y 3967 qK) (E (Y 3967 qF) (E (Y 3967 qM) (E (Y 3967 rV) (E (Y 3967 rW) (E (Y 3967 pc) (E qz (E (Y 3967 qG) (E uF (E rj (E tm (E (Y 3967 oi) (E (Y 3967 oF) (E (Y 3967 nz) (E (Y 3967 nN) (E (Y 3967 rb) (E (Y 3967 o8) (E (Y 3967 qp) J)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma AX:T gV ad 11 ip:=N (H (H (G jC))) (E uN J) (by decide +kernel)
lemma At:X mK ao 6:=U _ (F (H (G jC))) (Z (H (H (F jy))) oN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Au:X lq az 9:=O (I (H (G jC))) (E (Z (G (I (F jy))) uO) (E (Z (G (I (F jy))) At) (E (Y 3039 qq) (E (Y 3039 pd) (E (Y 3039 nC) J))))) (by decide +kernel)
lemma Av:X lx aR 9:=U _ (G (F (G jC))) (Z (H (F (G jC))) Au)
lemma Aw:X m1 aR 10:=O (F (F (G jC))) (E Av J) (by decide +kernel)
lemma Ay:T gV aR 11 g5:=N (I (F (G jC))) (E Aw J) (by decide +kernel)
lemma vp:X oc aj 6:=U _ (G (I (G jC))) (Z (G (F (G ju))) qa)
lemma Ax:X m1 aj 9:=O (H (I (G jC))) (E sk (E vp (E (Y 4094 oR) (E (Y 4094 qJ) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Az:T gV aj 11 ii:=N (F (I (G jC))) (E Ax (E (Y 4094 nM) (E (Y 4094 qI) (E (Y 4094 oA) (E (Y 4094 rS) (E (Y 4094 po) (E (Y 4094 qL) (E (Y 4094 nm) (E (Y 4094 qx) (E (Y 4094 rT) (E (Y 4094 oQ) (E (Y 4094 oR) (E (Y 4094 qn) (E (Y 4094 qD) (E (Y 4094 qJ) (E (Y 4094 rU) (E sk (E vp (E (Y 4094 pk) (E (Y 4094 o5) (E (Y 4094 ty) (E (Y 4094 lI) (E (Y 4094 ol) (E (Y 4094 nA) (E (Y 4094 oo) (E (Y 4094 q7) (E (Y 4094 qb) (E (Y 4094 nq) (E (Y 4094 nK) (E (Y 4094 nO) (E (Y 4094 oS) (E (Y 4094 oW) (E (Y 4094 oX) (E (Y 4094 qK) (E (Y 4094 qF) (E (Y 4094 qM) (E (Y 4094 rV) (E (Y 4094 rW) (E (Y 4094 pc) (E (Y 4094 qG) (E q2 (E sB (E (Y 4094 oi) (E (Y 4094 oF) (E (Y 4094 nz) (E (Y 4094 nN) (E (Y 4094 rb) (E (Y 4094 o8) (E (Y 4094 qp) J))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma AV:T gV aj 11 g5:=B iw (F (I (F ju))) Ay (rootFree_reqMono (I (I (G jC))) Az)
lemma AA:X lr ar 10:=U _ (G (G (H jC))) (Z (H (G (H jC))) rI)
lemma AT:T gV ar 11 hO:=N (H (H (G jC))) (E AA J) (by decide +kernel)
lemma vq:X jG ai 6:=U _ (F (G (H jC))) (Z (I (G (H jC))) sR)
lemma AR:T gV ai 11 g9:=N (G (H (H jC))) (E (Y 4079 rT) (E (Y 4079 po) (E (Y 4079 oW) (E si (E ud (E vq J)))))) (by decide +kernel)
lemma AB:X mY ak 9:=U _ (H (H (H jC))) (Z (F (I (F jz))) rA)
lemma AP:T gV ak 11 g1:=N (F (H (H jC))) (E AB J) (by decide +kernel)
lemma AN:T gV aq 11 g0:=N (I (H (H jC))) (E vm J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AO:T gV INP_ALL 11 hI:=N (G (F (H jC))) (E nM (E qI (E oA (E rS (E po (E qL (E nm (E qx (E rT (E oQ (E oR (E qn (E qD (E qJ (E rU (E pk (E vo (E o5 (E ty (E lI (E ol (E nA (E oo (E q7 (E qb (E nq (E nK (E nO (E oS (E oW (E oX (E qE (E qK (E qF (E qM (E rV (E rW (E pc (E qG (E oi (E oF (E nz (E nN (E rb (E o8 (E qp J)))))))))))))))))))))))))))))))))))))))))))))) (expandR gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 8 (Rq gV je f4 INP_ALL hI gP 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11) AM (all_first m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 3 AL (all_next m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 3 10 AK (all_next m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 13 3 AJ (all_next m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 16 1 AI (all_next m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 17 8 AH (all_next m7 (Fn gV je iQ gP 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 25 18 AG AF)))))))
lemma AQ:T gV INP_ALL 11 g0:=B kO (G (G (F jx))) AN (rootFree_reqMono (H (F (H jC))) AO)
lemma AS:T gV INP_ALL 11 g1:=B m4 (G (H (F jx))) AP (rootFree_reqMono (F (F (H jC))) AQ)
lemma AU:T gV INP_ALL 11 g9:=B ie (F (I (F jq))) AR (rootFree_reqMono (I (F (H jC))) AS)
lemma AW:T gV INP_ALL 11 hO:=B iw (H (I (H jx))) AT (rootFree_reqMono (G (I (H jC))) AU)
lemma AY:T gV INP_ALL 11 g5:=B 63 (I (F (F jq))) AV (rootFree_reqMono (H (I (H jC))) AW)
lemma A0:T gV INP_ALL 11 ip:=B il (H (F (F jq))) AX (rootFree_reqMono (F (I (H jC))) AY)
lemma A4:T gV INP_ALL 11 jT:=B h6 (F (F (H jx))) AZ (rootFree_reqMono (I (I (H jC))) A0)
lemma A6:T gV INP_ALL 11 iA:=B iI (G (I (H jx))) A3 A4
lemma A8:T gV INP_ALL 11 iO:=B hY (I (I (H jx))) A5 A6
lemma A9:T gV INP_ALL 11 []:=B hX (G (G (F jC))) A7 A8
lemma tA:X gV INP_ALL 11:=subRefuteFrom_of_rootFree A9
lemma tB:X 67612438462 INP_ALL 11:=U _ (H (G (F jC))) (Y 3575 tA)
lemma Fu:T gR af 14 iK:=N (F (G (F jC))) (E vh (E vr (E vn (E u2 (E Ba (E vi (E vj (E vk (E (Y 3967 tB) J))))))))) (by decide +kernel)
lemma Bb:X jl aH 7:=U _ (I (G (F jC))) (Z (F (H (G jt))) oh)
lemma Bc:X mT ah 8:=U _ (G (H (F jC))) (Z (F (I (H jt))) oj)
lemma vs:X 56720834560 ag 8:=U _ (H (H (F jC))) (Z (G (H (F ju))) qc)
lemma Bd:X ix ah 9:=U _ (F (H (F jC))) (Z (H (H (H jx))) rn)
lemma DL:T hH aH 13 []:=N (I (H (F jC))) (E Bb (E (Z (I (G (H jz))) Bc) (E (Z (G (H (H jz))) vs) (E (Z (I (G (H jz))) Bd) J)))) (by decide +kernel)
lemma vt:X jn aw 7:=U _ (G (F (F jC))) (Z (G (H (G jx))) rm)
lemma vu:X iY aw 7:=U _ (H (F (F jC))) (Z (F (F (F jC))) vt)
lemma vw:X p0 ax 7:=U _ (I (F (F jC))) (Z (G (I (F jC))) vu)
lemma Bg:X 55834791168 ax 7:=U _ (H (I (F jC))) (Z (F (F (F jC))) vt)
lemma vv:X j4 ax 6:=U _ (F (I (F jC))) (Z (I (I (F jC))) uo)
lemma Be:X 7633661952 ap 6:=U _ (G (G (I jC))) (Z (H (G (I jC))) vv)
lemma Bf:X p3 ap 9:=O (F (G (I jC))) (E Be (E (Z (G (I (I js))) ta) (E (Z (G (I (I js))) rB) (E (Z (H (F (F jw))) vg) (E (Z (G (I (I js))) qC) (E (Y 3935 nd) J)))))) (by decide +kernel)
lemma vx:X lG ax 9:=U _ (I (G (I jC))) (Z (G (H (I jC))) Bf)
lemma tC:X kk ag 6:=U _ (H (H (I jC))) (Z (G (F (H jw))) oO)
lemma Bh:X 1022365440 ag 7:=O (F (H (I jC))) (E tC J) (by decide +kernel)
lemma rX:X oe ag 7:=U _ (I (H (I jC))) (Z (H (H (I jy))) qj)
lemma DJ:T hH ax 13 jO:=N (G (F (I jC))) (E vw (E Bg (E qs (E vx (E (Z (H (F (I jC))) Bh) (E (Z (H (F (I jC))) rX) J)))))) (by decide +kernel)
lemma vy:X 1022607360 ag 8:=U _ (F (F (I jC))) (Z (H (F (H jq))) oP)
lemma Bj:X oe aq 8:=U _ (I (F (I jC))) (Z (I (G (H jq))) q0)
abbrev qN:List St:=(Rt j9 r7 gf aw gQ hX 39268538466 10).flatMap (kidsL j9 gQ hX 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bq:(Rt j9 r7 gf aw gQ hX 39268538466 10).all (fun s=>!isGoalW r7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bp:(qN.take 10).all (Fn j9 r7 pW gQ hX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bo:((qN.drop 10).take 11).all (Fn j9 r7 pW gQ hX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bn:(qN.drop 21).all (Fn j9 r7 pW gQ hX 9)=true:=by decide +kernel
abbrev tE:List St:=(Rq hH k7 gh aw iT gY kb 0xa28a289249a68a5 13).flatMap (kidsL hH gY kb 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bv:(Rq hH k7 gh aw iT gY kb 0xa28a289249a68a5 13).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bu:(tE.take 13).all (Fn hH k7 kM gY kb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bt:(tE.drop 13).all (Fn hH k7 kM gY kb 12)=true:=by decide +kernel
abbrev tF:List St:=(Rt p7 6497058944 gn ar gQ kN 2444449945697 10).flatMap (kidsL p7 gQ kN 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BK:(Rt p7 6497058944 gn ar gQ kN 2444449945697 10).all (fun s=>!isGoalW 6497058944 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BJ:(tF.take 20).all (Fn p7 6497058944 18591003968 gQ kN 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BI:(tF.drop 20).all (Fn p7 6497058944 18591003968 gQ kN 9)=true:=by decide +kernel
abbrev nQ:List St:=(Rq gW jk gu INP_ALL hC gP mE 0x9a69a59659659659659628e38e3 11).flatMap (kidsL gW gP mE 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BV:(Rq gW jk gu INP_ALL hC gP mE 0x9a69a59659659659659628e38e3 11).all (fun s=>!isGoalW jk s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BU:(nQ.take 16).all (Fn gW jk jb gP mE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BT:((nQ.drop 16).take 8).all (Fn gW jk jb gP mE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BS:((nQ.drop 24).take 1).all (Fn gW jk jb gP mE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BR:((nQ.drop 25).take 1).all (Fn gW jk jb gP mE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BQ:(nQ.drop 26).all (Fn gW jk jb gP mE 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:((((((((((chkTr (unpackSw 0x8d07d188e80f85278d1440457566577146956d86132d81d42972152561935d64d7) mB kL aq bI)&&(bI.all (fun a=>ad.contains a)))&&(checkNodeS p4 4850715136 44234441024 g6 32 32 9 ga))&&(chkTr (unpackSw 0x78d7ce80f8508918d2) lG p4 aq dz))&&((((dz.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6de8583d256424c0c679371b89540f5a12891037d4) p0 iN ag aW))&&(checkNodeS hH k7 kM gY hX 41398712612 13 gb))&&(aB.all (fun a=>aq.contains a))))&&((((checkNodeS hH k7 kM gY 32 32 13 gc)&&(chkTr (unpackSw 0x6db8613d554f2490c345861b7a130f495189003417395354) 886259712 iY aw bj))&&(chkTr (unpackSw 0x7de89280684c79814c05c1100840ca01635d3903cb31769c6c861420a195516) 939753472 mk ag bM))&&(checkNodeS 63250345600 2717977216 60532368384 gT kg 2211 8 ge)))&&((((aw.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0xda3dd55925e85b04834b4c765e1cc7c914c4455c18c310b58d88f007795089) 687868480 lB ai a9))&&(checkNodeS j9 r7 pW gQ hX 39268538466 10 gf))&&(aw.all (fun a=>ai.contains a))))&&(((((((chkTr (unpackSw 0x81985c8db89d79a7de69a7592072c71885135d349408114100238d44d30e) j4 kr ai aN)&&(chkTr (unpackSw 0x39069c08480a21652235265e0467cc1d84e444d7591418c72d35df41071c1048962a258a) i1 mR ag ck))&&(checkNodeS 51254397888 7029656192 44224741696 0xffffffffffffff 32 32 8 gg))&&(chkTr (unpackSw 0x39d21909e51a81c71a41729311859489661c31619f0244a07a23541d60527d02620cc4582e4) ml lY ai bs))&&((((chkTr (unpackSw 0x81e85888c7867d26d570960364f2571851d14844d004d) 886046720 jF ag aJ)&&(chkTr (unpackSw 0xdc3da55e6dd25985b05a4d26511cd7cf15e7572d38d511d28188301978909b) 613564416 ji ai aX))&&(checkNodeS hH k7 kM gY kb 0xa28a289249a68a5 13 gh))&&(chkTr (unpackSw 0x7de89880c85278615e05a1140880ce01a35c41638a31c6597136871c72954d3) og kL ag bI)))&&((((chkTr (unpackSw 0x8df82086314708800c0cb10a0495d351455744d38e3d175969a6dd) p5 mn ad bR)&&(chkTr (unpackSw 0x82069a2022442c62851811c351438e) 24702091287 p5 ad dA))&&(dA.all (fun a=>ad.contains a)))&&(checkNodeS p6 6446645380 18255447379 kf iH 9312352 8 gi)))&&((((chkTr (unpackSw 0x81e8588c68927867cc6d574370f6036492152562c42901981d650f5575c55914924d00d214110d04d44d40e) 62159822400 p6 ag dB)&&(dB.all (fun a=>ad.contains a)))&&(checkNodeS ja ni mU hV jm 562960547 8 dC))&&(checkNodeS ja ni mU hV iH 9312419 8 gj))))&&(((((((ag.all (fun a=>a==ie||aw.contains a))&&(ag.all (fun a=>a==m4||ax.contains a)))&&(checkNodeS gW jk jb gP kw 0x249259628a28a2921 11 gk))&&(checkNodeS gW jk jb gP kg 2146 11 gl))&&((((chkTr (unpackSw 0x405c0960e211014a19c1da21426028e2da31035d3973e345d4a24d952255f5a35dc62065e69c6e47e4822) ix iZ af cb)&&(checkNodeS gW jk jb gP kg 2145 11 gm))&&(chkTr (unpackSw 0x8198538cd8877c16d574f7096432572d11c55d04c408f0d015211100d05244e) 22906490880 i1 ar aK))&&(chkTr (unpackSw 0x4cd5075995415df38841a3c246029b2432e16c5763162) km km ar bG)))&&((((checkNodeS p7 6497058944 18591003968 gQ kN 2444449945697 10 gn)&&(chkTr (unpackSw 0x8cc7c888b80a8497870844583544173963d531369c) 29451204288 p7 ar dD))&&(dD.all (fun a=>ar.contains a)))&&(checkNodeS gW jk jb gP 32 32 11 gp)))&&((((checkNodeS gW jk jb gP 32 32 11 gq)&&(checkNodeS gW jk jb gP 32 34 11 gr))&&(checkNodeS gW jk jb gP 32 33 11 dE))&&(chkTr (unpackSw 0x8d07d689c80a78414e05411a0880d601435841e38c31865768b6171d51954d3) og jI ae bd))))&&(((((((checkNodeS gW jk jb gP 32 33 11 gt)&&(checkNodeS gW jk jb gP 32 34 11 c2))&&(checkNodeS gW jk jb gP mE 0x9a69a59659659659659628e38e3 11 gu))&&(hC.all (fun r=>[m4,hY,iw,h6,h5,hX,ie,kO,jW,il].contains r)))&&((((gX.all (fun r=>[kO,hY,iw,h6,h5,hX,ie,jW,il].contains r))&&(gZ.all (fun r=>[h5,hY,iw,h6,hX,ie,jW,il].contains r)))&&(g3.all (fun r=>[jW,hY,iw,h6,hX,ie,il].contains r)))&&(hB.all (fun r=>[ie,hY,iw,h6,hX,il].contains r))))&&((((hZ.all (fun r=>[il,hY,iw,h6,hX].contains r))&&(iq.all (fun r=>[iw,hY,h6,hX].contains r)))&&(iM.all (fun r=>[h6,hY,hX].contains r)))&&(chkTr (unpackSw qU) 1039654720 g2 INP_ALL cc)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Bk:X mB aq 9:=U _ (G (G (G jD))) (Z (H (G (G jD))) tb)
lemma Bi:X p4 ad 9:=O (F (G (G jD))) (E oj J) (by decide +kernel)
lemma Bl:X lG aq 9:=U _ (I (G (G jD))) (Z (G (H (G jD))) Bi)
lemma Bm:X p0 ag 6:=U _ (H (H (G jD))) (Z (F (F (F jt))) o2)
lemma DH:T hH aB 13 iJ:=N (F (H (G jD))) (E (Z (G (H (G jt))) vy) (E (Z (I (H (G jD))) Bj) (E (Z (I (H (G jD))) Bk) (E (Z (I (H (G jD))) Bl) (E (Z (G (H (G jt))) rp) (E (Z (G (H (G jt))) Bm) J)))))) (by decide +kernel)
lemma DF:T hH an 13 k8:=N (G (F (G jD))) (E (Z (H (G (F jr))) ph) J) (by decide +kernel)
lemma Bw:X 886259712 aw 7:=U _ (H (F (G jD))) (Z (G (I (F jC))) vu)
lemma tD:X 939753472 ag 4:=U _ (F (F (G jD))) (Z (I (G (G jr))) tY)
lemma Br:X 63250345600 aw 8:=O (I (F (G jD))) (E (Z (G (I (G jD))) tD) (E (Y 2031 lI) J)) (by decide +kernel)
lemma Bs:X 687868480 ai 4:=U _ (H (I (G jD))) (Z (F (I (F jv))) nD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bx:X j9 aw 10:=O (F (I (G jD))) (E (Z (G (I (G jD))) rX) (E Br (E (Z (G (I (G jD))) tD) (E (Z (I (I (G jD))) Bs) (E (Y 2031 lI) (E (Y 2031 oX) J)))))) (expandR j9 r7 pW gQ hX 7 (Rt j9 r7 gf aw gQ hX 39268538466 10) Bq (all_first qN (Fn j9 r7 pW gQ hX 9) 10 Bp (all_next qN (Fn j9 r7 pW gQ hX 9) 10 11 Bo Bn)))
lemma vA:X j4 ai 6:=U _ (G (G (H jD))) (Z (I (G (F jw))) nt)
lemma vz:X i1 ag 7:=U _ (H (G (H jD))) (Z (I (G (G js))) th)
lemma vB:X 51254397888 ag 8:=O (F (G (H jD))) (E vz J) (by decide +kernel)
lemma By:X ml ai 4:=U _ (I (G (H jD))) (Z (F (G (H jt))) sg)
lemma vC:X 886046720 ag 4:=U _ (G (H (H jD))) (Z (G (F (H jt))) lX)
lemma Bz:X 613564416 ai 4:=U _ (H (H (H jD))) (Z (H (H (G jr))) oG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DD:T hH aw 13 iT:=N (F (H (H jD))) (E Bw (E Bx (E (Z (I (I (G jD))) vq) (E (Z (I (I (G jD))) vA) (E (Z (G (I (G jD))) vB) (E (Y 2031 rJ) (E (Z (I (I (G jD))) By) (E (Z (I (I (G jD))) ui) (E (Z (G (I (G jD))) vC) (E (Z (I (I (G jD))) Bz) J)))))))))) (expandR hH k7 kM gY kb 10 (Rq hH k7 gh aw iT gY kb 0xa28a289249a68a5 13) Bv (all_first tE (Fn hH k7 kM gY kb 12) 13 Bu Bt))
lemma vE:X og ag 9:=U _ (I (H (H jD))) (Z (H (G (G jD))) tb)
lemma vD:X p5 ad 6:=U _ (G (F (H jD))) (Z (I (I (H jr))) sq)
lemma BA:X 24702091287 ad 6:=U _ (H (F (H jD))) (Z (F (F (H jD))) vD)
lemma BB:X p6 ad 8:=O (I (F (H jD))) (E rN (E vD (E BA (E (Y 4063 qG) J)))) (by decide +kernel)
lemma vF:X 62159822400 ag 8:=U _ (G (I (H jD))) (Z (H (I (H jD))) BB)
lemma BE:T ja ax 8 []:=N (F (I (H jD))) (E (Z (H (F (I jC))) qv) (E (Y 2045 lJ) (E (Y 2045 qr) (E (Y 2045 nP) (E vv J))))) (by decide +kernel)
lemma BC:T ja aw 8 lL:=N (F (I (H jD))) (E (Z (G (I (G jD))) qv) (E (Y 2031 lJ) (E (Y 2031 qr) (E (Y 2031 nP) (E (Z (I (I (G jD))) vA) J))))) (by decide +kernel)
lemma BD:T ja ag 8 kc:=N (I (I (H jD))) (E qv (E (Y 2047 lJ) (E (Y 2047 qr) (E (Y 2047 nP) J)))) (by decide +kernel)
lemma BF:T ja ag 8 lL:=B ie (G (G (F jD))) BC BD
lemma BG:T ja ag 8 []:=B m4 (H (G (F jD))) BE BF
lemma vG:X ja ag 8:=subRefuteFrom_of_rootFree BG
lemma vH:X gW ag 11:=O (F (G (F jD))) (E vE (E rl (E (Y 2047 pe) (E sV (E vF (E vG (E (Y 2047 ow) (E (Y 2047 lI) (E (Y 2047 pf) (E t4 (E (Y 2047 rx) J))))))))))) (by decide +kernel)
lemma Ce:T gW ag 11 []:=rootFree_of_subRefuteFrom _ vH
lemma Cc:T gW ao 11 iO:=N (I (G (F jD))) (E uC (E rA J)) (by decide +kernel)
lemma BH:X ix af 9:=U _ (G (H (F jD))) (Z (H (G (H jx))) uG)
lemma Ca:T gW af 11 iA:=N (H (H (F jD))) (E BH (E vr J)) (by decide +kernel)
lemma BL:X 22906490880 ar 8:=U _ (F (H (F jD))) (Z (F (I (H jt))) oj)
lemma BM:X km ar 8:=U _ (I (H (F jD))) (Z (H (I (F jx))) sU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BN:X p7 ar 10:=O (G (F (F jD))) (E BL (E (Y 4031 oA) (E BM (E (Y 4031 nv) (E (Y 4031 nK) (E (Y 4031 rV) (E (Y 4031 oQ) J))))))) (expandR p7 6497058944 18591003968 gQ kN 7 (Rt p7 6497058944 gn ar gQ kN 2444449945697 10) BK (all_first tF (Fn p7 6497058944 18591003968 gQ kN 9) 20 BJ BI))
lemma BO:X 29451204288 ar 10:=U _ (H (F (F jD))) (Z (F (F (F jD))) BN)
lemma B8:T gW ar 11 iM:=N (I (F (F jD))) (E BO J) (by decide +kernel)
lemma B6:T gW ad 11 iq:=N (G (I (F jD))) (E rI J) (by decide +kernel)
lemma B4:T gW ai 11 hZ:=N (H (I (F jD))) (E sw J) (by decide +kernel)
lemma B2:T gW ah 11 hB:=N (F (I (F jD))) (E sQ J) (by decide +kernel)
lemma BP:X og ae 9:=U _ (I (I (F jD))) (Z (H (I (G jw))) qf)
lemma B0:T gW ae 11 g3:=N (G (G (I jD))) (E BP J) (by decide +kernel)
lemma BY:T gW aq 11 gZ:=N (H (G (I jD))) (E rg J) (by decide +kernel)
lemma BW:T gW ak 11 gX:=N (F (I (F jD))) (E uy J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BX:T gW INP_ALL 11 hC:=N (F (G (I jD))) (E qi (E nn (E np (E lS (E ow (E nO (E lI (E lJ (E oX (E rz (E oW (E pl (E oy (E nL (E qk (E nP (E vb (E tx J)))))))))))))))))) (expandR gW jk jb gP mE 8 (Rq gW jk gu INP_ALL hC gP mE 0x9a69a59659659659659628e38e3 11) BV (all_first nQ (Fn gW jk jb gP mE 10) 16 BU (all_next nQ (Fn gW jk jb gP mE 10) 16 8 BT (all_next nQ (Fn gW jk jb gP mE 10) 24 1 BS (all_next nQ (Fn gW jk jb gP mE 10) 25 1 BR BQ)))))
lemma BZ:T gW INP_ALL 11 gX:=B m4 (G (H (F jx))) BW (rootFree_reqMono (I (G (I jD))) BX)
lemma B1:T gW INP_ALL 11 gZ:=B kO (G (G (F jx))) BY (rootFree_reqMono (G (H (I jD))) BZ)
lemma B3:T gW INP_ALL 11 g3:=B h5 (H (I (F jq))) B0 (rootFree_reqMono (H (H (I jD))) B1)
lemma B5:T gW INP_ALL 11 hB:=B jW (F (G (F jx))) B2 (rootFree_reqMono (F (H (I jD))) B3)
lemma B7:T gW INP_ALL 11 hZ:=B ie (F (I (F jq))) B4 (rootFree_reqMono (I (H (I jD))) B5)
lemma B9:T gW INP_ALL 11 iq:=B il (H (F (F jq))) B6 (rootFree_reqMono (G (F (I jD))) B7)
lemma Cb:T gW INP_ALL 11 iM:=B iw (H (I (H jx))) B8 (rootFree_reqMono (H (F (I jD))) B9)
lemma Cd:T gW INP_ALL 11 iA:=B h6 (F (F (H jx))) Ca (rootFree_reqMono (F (F (I jD))) Cb)
lemma Cf:T gW INP_ALL 11 iO:=B hY (I (I (H jx))) Cc Cd
lemma Cg:T gW INP_ALL 11 []:=B hX (G (G (F jC))) Ce Cf
lemma vL:X gW INP_ALL 11:=subRefuteFrom_of_rootFree Cg
lemma vM:X 1039654720 INP_ALL 10:=U _ (I (F (I jD))) (Y 2014 pa)
abbrev nR:List St:=(Rq gS iC gJ INP_ALL hJ gQ kd 0x269a59249249249249249218618a2 10).flatMap (kidsL gS gQ kd 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CO:(Rq gS iC gJ INP_ALL hJ gQ kd 0x269a59249249249249249218618a2 10).all (fun s=>!isGoalW iC s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CN:(nR.take 16).all (Fn gS iC iu gQ kd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CM:((nR.drop 16).take 4).all (Fn gS iC iu gQ kd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CL:((nR.drop 20).take 3).all (Fn gS iC iu gQ kd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CK:((nR.drop 23).take 21).all (Fn gS iC iu gQ kd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CJ:(nR.drop 44).all (Fn gS iC iu gQ kd 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:((((((((((checkNodeS gS iC iu gQ kg 2145 10 gv)&&(checkNodeS se 559942144 479462720 vW 32 32 9 gw))&&(chkTr (unpackSw 0x1420815d451389d8da81985c79b7de44e38d2c8207) 33294124992 se aU dF))&&(dF.all (fun a=>ax.contains a)))&&((((checkNodeS gS iC iu gQ 32 32 10 gx)&&(chkTr (unpackSw 0x8088498cb88778c7ca6946d575771361865620a2482c72875025435c55814864c408e0cf15110d01205038e3ce45140d) lE ib aS a4))&&(checkNodeS gS iC iu gQ 32 33 10 dG))&&(chkTr (unpackSw 0x80a8498c788b78c7c869c7595045435c15854864c20900cf14d11101204e39044d) lE ib aF a4)))&&((((chkTr (unpackSw 0x1031440840c20025a15e25245604a34df89b8dc81e85a79d7d971c75969a40f4503903ce30e2892ca20a248188) mv kl aG bH)&&(checkNodeS gS iC iu gQ 32 33 10 gy))&&(chkTr (unpackSw 0x8558db8897837cf6836d375970760164d2572c71851d15d34844d014105244d) 31146116928 pB al bN))&&(bN.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x5486cb0c93c784c6570553537d811b41989e49561b00318930378608f812152) 528222144 n8 ak cd)&&(checkNodeS m2 2149581440 8590458890 65535 32 32 5 gz))&&(chkTr (unpackSw 0x8c381578f84989b7d514109300d0c711904f2cf21418e24829a1d55ce51649059c44d38e3ce41e75969c6da) 16106128320 m2 al cl))&&(cl.all (fun a=>ad.contains a))))&&(((((((chkTr (unpackSw 0x81b8498d588378f7db69e6cc7587066126552152482d428218e1d85145585844900860c21420113923ce44e) 32212256640 m2 al cl)&&(chkTr (unpackSw 0x85b8d58837897cf75670460a6502d32811cd5864d2051) ko ko al dH))&&(dH.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x85b8c38897957cf6896dd74570b6176512152572c12871931cd5535c44d00c51010523d140d) 22906406208 mr al bU))&&((((chkTr (unpackSw 0x8d07c489c80a85679615205211e08c0d801044e41a3883d431874864c71b6896d560a289257195553) j2 i3 ae bx)&&(chkTr (unpackSw 0x6db8493d554f2610c38cc45878731388b4177c8354) 31632656192 j2 al dI))&&(dI.all (fun a=>ae.contains a)))&&(checkNodeS gS iC iu gQ l7 9163644051265698 10 gA)))&&((((aV.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x30440851891ca20b30f35039149b4dc51d55a5995de61d69d7a17e2823) mb 6817408 ak dJ))&&(dJ.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x80a84c8c988b7877c868c6c974a70b6076485165580840c63903d2) my i5 ak aY)))&&((((checkNodeS gS iC iu gQ nh 0x9249659618a2 10 gB)&&(ak.all (fun a=>a==iI||aV.contains a)))&&(h9.all (fun r=>[h5,hY,iw,h6,jW].contains r)))&&(ak.all (fun a=>a==iw||aF.contains a)))))&&(((((((iv.all (fun r=>[iw,hY,h6,jW].contains r))&&(chkTr (unpackSw 0x81985c8db89d79e7da69e7592072c75135d308114138d44d) ly i6 ai dK))&&(dK.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x81985c8de89d79b7da20751308138d) iy iy ai dL))&&((((dL.all (fun a=>ad.contains a))&&(checkNodeS gS iC iu gQ kg kg 10 gC))&&(checkNodeS gS iC iu gQ kg kg 10 gD))&&(chkTr (unpackSw 0x5576dd0c524b3d1863) ku i7 ao a3)))&&((((checkNodeS gS iC iu gQ 32 33 10 cW)&&(checkNodeS gS iC iu gQ 32 33 10 gE))&&(chkTr (unpackSw kW) ly m0 INP_ALL dr))&&(chkTr (unpackSw 0x6e266072349562100318930f79b764) i6 ly INP_ALL gF)))&&((((chkTr (unpackSw 0x6df8473d354d2590c17648cc45862178931548f19b00372388b4173956607c8354) n2 iN ar aW)&&(chkTr (unpackSw 0x5536c70c12593cd85f64870b68974c) iG iG ar au))&&(checkNodeS gS iC iu gQ 0x20820820820820820820820820820820820820820 0x269a69a59659649249249249249248e38e28a1861 10 gG))&&(checkNodeS gS iC iu gQ 0x820820820820820820820820820820 0x8269a59249249249249249218618a2 10 gH))))&&(((((((checkNodeS gS iC iu gQ iH 9054370 10 gI)&&(checkNodeS gS iC iu gQ kd 0x269a59249249249249249218618a2 10 gJ))&&(hJ.all (fun r=>[h6,iI,hY,iw,h5,ie,m4,jW,il].contains r)))&&(hk.all (fun r=>[iw,hY,h5,ie,m4,jW,il].contains r)))&&((((hQ.all (fun r=>[h5,hY,ie,m4,jW,il].contains r))&&(iF.all (fun r=>[il,ie,m4,jW].contains r)))&&(chkTr (unpackSw 0x54f6db0d52613c38494ce04e1e05911112a348d00d19f50308f5d21522e4) 33806219200 gS INP_ALL gK))&&(chkTr (unpackSw 0x5616d50c324f3db8494e36570451d135d7cb58b7232a342348962100319b31578f50f68920f3a15e47642d2464) 33814343680 g2 INP_ALL cc)))&&((((chkTr (unpackSw 0x6c78533cd55f2590c174c8d870989540f5a129b1036487d4) 903306560 mH ag ce)&&(chkTr (unpackSw 0x4d85983524121cc28c65e71e0461067e48a4) lG lF INP_ALL b9))&&(chkTr (unpackSw 0x80c7868528987de0870cd11305924f2951db5514dd35c) 55848422656 li ag bA))&&(chkTr (unpackSw 0x8f0d215000d04e11180f8508d278d7ce8916956d875661365471724c3d2) 11717376 jh INP_ALL bp)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma C5:T gS ah 10 []:=N (G (G (G jE))) (E sN (E vd J)) (by decide +kernel)
lemma vI:X se ax 9:=O (H (G (G jE))) (E qs J) (by decide +kernel)
lemma Ch:X 33294124992 aU 9:=U _ (F (G (G jE))) (Z (I (G (G jE))) vI)
lemma CC:T gS aU 10 jO:=N (G (H (G jE))) (E Ch J) (by decide +kernel)
lemma Ci:X lE aS 8:=U _ (H (H (G jE))) (Z (F (I (G jz))) qu)
lemma CA:T gS aS 10 la:=N (F (H (G jE))) (E Ci J) (by decide +kernel)
lemma Cj:X lE aF 8:=U _ (I (H (G jE))) (Z (F (I (G jz))) qu)
lemma Cy:T gS aF 10 ka:=N (F (H (G jE))) (E Cj J) (by decide +kernel)
lemma Ck:X mv aG 8:=U _ (G (F (G jE))) (Z (G (H (G jz))) qs)
lemma Cw:T gS aG 10 iv:=N (H (F (G jE))) (E Ck J) (by decide +kernel)
lemma Cm:X 31146116928 al 7:=U _ (F (F (G jE))) (Z (I (F (G jE))) rc)
lemma Cn:X 528222144 ak 8:=U _ (G (I (G jE))) (Z (H (F (F jx))) uH)
lemma vJ:X m2 ad 5:=O (H (I (G jE))) (E oL J) (by decide +kernel)
lemma Co:X 16106128320 al 5:=U _ (F (I (G jE))) (Z (I (I (G jE))) vJ)
lemma Cp:X 32212256640 al 5:=U _ (G (G (H jE))) (Z (I (I (G jE))) vJ)
lemma Cq:X ko al 5:=U _ (H (G (H jE))) (Z (F (G (H jE))) ss)
lemma Cr:X 22906406208 al 6:=U _ (I (G (H jE))) (Z (G (H (I jr))) t7)
lemma Cl:X j2 ae 9:=U _ (G (H (H jE))) (Z (G (I (I jr))) ua)
lemma vK:X 31632656192 al 9:=U _ (H (H (H jE))) (Z (F (H (H jE))) Cl)
lemma Cu:T gS aV 10 h9:=N (I (H (H jE))) (E (Y 3837 nc) (E (Z (G (F (H jE))) Cm) (E (Z (H (G (F jA))) Cn) (E (Y 3837 oz) (E (Z (G (F (H jE))) Co) (E (Z (G (F (H jE))) Cp) (E (Z (G (F (H jE))) Cq) (E (Z (G (F (H jE))) Cr) (E (Z (G (F (H jE))) vK) J))))))))) (by decide +kernel)
lemma Cs:X mb ak 4:=U _ (H (F (H jE))) (Z (F (F (H jE))) sO)
lemma Ct:X my ak 4:=U _ (I (F (H jE))) (Z (G (I (H jv))) ns)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cv:T gS ak 10 j1:=N (G (I (H jE))) (E (Y 4093 nn) (E (Y 4093 nc) (E (Y 4093 oz) (E sO (E Cs (E Ct (E (Y 4093 nE) (E (Y 4093 pg) J)))))))) (by decide +kernel)
lemma Cx:T gS ak 10 h9:=B iI (H (I (H jE))) Cu Cv
lemma Cz:T gS ak 10 iv:=B h5 (H (I (G jx))) Cw (rootFree_reqMono (F (I (H jE))) Cx)
lemma CB:T gS ak 10 ka:=B iw (I (I (H jE))) Cy (rootFree_reqMono (G (G (F jE))) Cz)
lemma CD:T gS ak 10 la:=B hY (I (I (G jx))) CA CB
lemma C3:T gS ak 10 jO:=B h6 (I (F (G jx))) CC CD
lemma CE:X ly ai 9:=U _ (H (G (F jE))) (Z (F (G (F jE))) rG)
lemma CF:X iy ai 9:=U _ (I (G (F jE))) (Z (G (H (F jE))) tw)
lemma C1:T gS ai 10 iJ:=N (H (H (F jE))) (E CE (E CF J)) (by decide +kernel)
lemma CZ:T gS ad 10 ig:=N (F (H (F jE))) (E tw (E rG J)) (by decide +kernel)
lemma CG:X ku ao 8:=U _ (I (H (F jE))) (Z (H (F (H jq))) oP)
lemma CX:T gS ao 10 iF:=N (G (F (F jE))) (E CG J) (by decide +kernel)
lemma CV:T gS ae 10 iU:=N (H (F (F jE))) (E oP J) (by decide +kernel)
lemma pp:X ly INP_ALL 8:=U _ (F (F (F jE))) (Y 1526 oA)
lemma qO:X i6 INP_ALL 8:=U _ (I (F (F jE))) (Y 1786 pp)
lemma CH:X n2 ar 6:=U _ (G (I (F jE))) (Z (F (F (F jt))) o2)
lemma CI:X iG ar 4:=U _ (H (I (F jE))) (Z (I (H (G jr))) me)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CT:T gS ar 10 hQ:=N (F (I (F jE))) (E (Y 4031 qO) (E (Y 4031 oz) (E (Y 4031 pp) (E (Y 4031 nn) (E (Y 4031 nc) (E (Y 4031 uh) (E (Y 4031 rd) (E CH (E (Y 4031 nv) (E (Y 4031 m3) (E (Y 4031 pg) (E (Y 4031 oT) (E (Y 4031 nB) (E (Y 4031 oK) (E (Y 4031 nC) (E (Y 4031 nd) (E (Y 4031 oy) (E (Y 4031 pl) (E (Y 4031 pm) (E (Y 4031 pj) (E (Y 4031 tx) (E CI (E ve (E (Y 4031 qA) (E (Y 4031 qB) (E (Y 4031 os) (E (Y 4031 oM) J))))))))))))))))))))))))))) (by decide +kernel)
lemma CR:T gS al 10 hk:=N (I (I (F jE))) (E (Y 3839 nn) (E (Y 3839 nc) (E (Y 3839 pp) (E (Y 3839 qO) (E (Y 3839 oz) (E (Y 3839 m3) (E (Y 3839 nv) (E (Y 3839 pl) (E (Y 3839 oK) (E (Y 3839 oy) (E (Y 3839 nd) (E (Y 3839 nE) (E (Y 3839 nC) (E (Y 3839 nB) (E (Y 3839 oT) (E (Y 3839 pg) (E (Y 3839 pj) (E (Y 3839 qA) (E (Y 3839 qB) (E vK J)))))))))))))))))))) (by decide +kernel)
lemma CP:T gS af 10 h8:=N (G (G (I jE))) (E (Y 3967 nn) (E (Y 3967 nc) (E ti (E pn J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CQ:T gS INP_ALL 10 hJ:=N (H (G (I jE))) (E nn (E nc (E pp (E qO (E oz (E m3 (E nv (E pl (E oK (E oy (E nd (E nE (E nC (E nB (E oT (E pg (E pj (E qA (E qB J))))))))))))))))))) (expandR gS iC iu gQ kd 7 (Rq gS iC gJ INP_ALL hJ gQ kd 0x269a59249249249249249218618a2 10) CO (all_first nR (Fn gS iC iu gQ kd 9) 16 CN (all_next nR (Fn gS iC iu gQ kd 9) 16 4 CM (all_next nR (Fn gS iC iu gQ kd 9) 20 3 CL (all_next nR (Fn gS iC iu gQ kd 9) 23 21 CK CJ)))))
lemma CS:T gS INP_ALL 10 h8:=B h6 (F (F (H jx))) CP (rootFree_reqMono (F (G (I jE))) CQ)
lemma CU:T gS INP_ALL 10 hk:=B iI (G (I (H jx))) CR CS
lemma CW:T gS INP_ALL 10 hQ:=B iw (H (I (H jx))) CT (rootFree_reqMono (I (G (I jE))) CU)
lemma CY:T gS INP_ALL 10 iU:=B h5 (H (I (F jq))) CV (rootFree_reqMono (G (H (I jE))) CW)
lemma C0:T gS INP_ALL 10 iF:=B hY (I (I (H jx))) CX CY
lemma C2:T gS INP_ALL 10 ig:=B il (H (F (F jq))) CZ (rootFree_reqMono (H (H (I jE))) C0)
lemma C4:T gS INP_ALL 10 iJ:=B ie (F (I (F jq))) C1 C2
lemma C6:T gS INP_ALL 10 jO:=B m4 (G (H (F jx))) C3 C4
lemma C7:T gS INP_ALL 10 []:=B jW (F (G (F jx))) C5 C6
lemma tG:X gS INP_ALL 10:=subRefuteFrom_of_rootFree C7
lemma vN:X 33806219200 INP_ALL 10:=U _ (F (H (I jE))) (Y 2042 tG)
lemma vO:X 33814343680 INP_ALL 10:=U _ (I (H (I jE))) (Y 2014 pa)
lemma Dz:X 903306560 ag 9:=U _ (G (F (I jE))) (Z (H (H (I jx))) rp)
lemma vQ:X lG INP_ALL 8:=U _ (H (F (I jE))) (Y 990 nH)
lemma DA:X 55848422656 ag 8:=U _ (F (F (I jE))) (Z (G (H (F ju))) qc)
lemma DB:X 11717376 INP_ALL 5:=U _ (I (F (I jE))) (Y 2835 nf)
abbrev lc:List St:=(Rq hH k7 gL ag kS gY hE 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13).flatMap (kidsL hH gY hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:(Rq hH k7 gL ag kS gY hE 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
abbrev tH:List St:=(lc.take 1).flatMap (kidsL hH gY hE 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:(lc.take 1).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C9:(tH.take 14).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C8:(tH.drop 14).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:(lc.take 1).all (Fn hH k7 kM gY hE 12)=true:=(expandR hH k7 kM gY hE 9 (lc.take 1) Da (all_first tH (Fn hH k7 kM gY hE 11) 14 C9 C8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dw:((lc.drop 1).take 3).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dv:((lc.drop 4).take 1).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:((lc.drop 5).take 2).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
abbrev tI:List St:=((lc.drop 7).take 1).flatMap (kidsL hH gY hE 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dd:((lc.drop 7).take 1).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dc:(tI.take 7).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:(tI.drop 7).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dt:((lc.drop 7).take 1).all (Fn hH k7 kM gY hE 12)=true:=(expandR hH k7 kM gY hE 9 ((lc.drop 7).take 1) Dd (all_first tI (Fn hH k7 kM gY hE 11) 7 Dc Db))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:((lc.drop 8).take 2).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:((lc.drop 10).take 2).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:((lc.drop 12).take 4).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
abbrev qP:List St:=((lc.drop 16).take 1).flatMap (kidsL hH gY hE 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:((lc.drop 16).take 1).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dg:(qP.take 3).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Df:((qP.drop 3).take 8).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma De:(qP.drop 11).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dp:((lc.drop 16).take 1).all (Fn hH k7 kM gY hE 12)=true:=(expandR hH k7 kM gY hE 9 ((lc.drop 16).take 1) Dh (all_first qP (Fn hH k7 kM gY hE 11) 3 Dg (all_next qP (Fn hH k7 kM gY hE 11) 3 8 Df De)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:((lc.drop 17).take 1).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
abbrev tJ:List St:=((lc.drop 18).take 1).flatMap (kidsL hH gY hE 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dk:((lc.drop 18).take 1).all (fun s=>!isGoalW k7 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dj:(tJ.take 9).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Di:(tJ.drop 9).all (Fn hH k7 kM gY hE 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:((lc.drop 18).take 1).all (Fn hH k7 kM gY hE 12)=true:=(expandR hH k7 kM gY hE 9 ((lc.drop 18).take 1) Dk (all_first tJ (Fn hH k7 kM gY hE 11) 9 Dj Di))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:((lc.drop 19).take 4).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dl:(lc.drop 23).all (Fn hH k7 kM gY hE 12)=true:=by decide +kernel
abbrev ke:List St:=(Rq gR nj gO INP_ALL iB g8 hE 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14).flatMap (kidsL gR g8 hE 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EP:(Rq gR nj gO INP_ALL iB g8 hE 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
abbrev qR:List St:=(ke.take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DT:(ke.take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DS:(qR.take 11).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DR:((qR.drop 11).take 8).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DQ:(qR.drop 19).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EO:(ke.take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 (ke.take 1) DT (all_first qR (Fn gR nj mW g8 hE 12) 11 DS (all_next qR (Fn gR nj mW g8 hE 12) 11 8 DR DQ)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EN:((ke.drop 1).take 2).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EM:((ke.drop 3).take 1).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EL:((ke.drop 4).take 3).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EK:((ke.drop 7).take 1).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
abbrev tK:List St:=((ke.drop 8).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DW:((ke.drop 8).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DV:(tK.take 12).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DU:(tK.drop 12).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EJ:((ke.drop 8).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 8).take 1) DW (all_first tK (Fn gR nj mW g8 hE 12) 12 DV DU))
abbrev qS:List St:=((ke.drop 9).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D0:((ke.drop 9).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DZ:(qS.take 10).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DY:((qS.drop 10).take 6).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DX:(qS.drop 16).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EI:((ke.drop 9).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 9).take 1) D0 (all_first qS (Fn gR nj mW g8 hE 12) 10 DZ (all_next qS (Fn gR nj mW g8 hE 12) 10 6 DY DX)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EH:((ke.drop 10).take 4).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
abbrev oY:List St:=((ke.drop 14).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D5:((ke.drop 14).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D4:(oY.take 9).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D3:((oY.drop 9).take 7).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D2:((oY.drop 16).take 4).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D1:(oY.drop 20).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EG:((ke.drop 14).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 14).take 1) D5 (all_first oY (Fn gR nj mW g8 hE 12) 9 D4 (all_next oY (Fn gR nj mW g8 hE 12) 9 7 D3 (all_next oY (Fn gR nj mW g8 hE 12) 16 4 D2 D1))))
abbrev qT:List St:=((ke.drop 15).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D9:((ke.drop 15).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D8:(qT.take 9).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D7:((qT.drop 9).take 7).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D6:(qT.drop 16).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF:((ke.drop 15).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 15).take 1) D9 (all_first qT (Fn gR nj mW g8 hE 12) 9 D8 (all_next qT (Fn gR nj mW g8 hE 12) 9 7 D7 D6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EE:((ke.drop 16).take 1).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ED:((ke.drop 17).take 3).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EC:((ke.drop 20).take 1).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
abbrev tL:List St:=((ke.drop 21).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:((ke.drop 21).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:(tL.take 9).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:(tL.drop 9).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EB:((ke.drop 21).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 21).take 1) Ec (all_first tL (Fn gR nj mW g8 hE 12) 9 Eb Ea))
abbrev oZ:List St:=((ke.drop 22).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:((ke.drop 22).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:(oZ.take 5).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:((oZ.drop 5).take 12).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((oZ.drop 17).take 4).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:(oZ.drop 21).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EA:((ke.drop 22).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 22).take 1) Eh (all_first oZ (Fn gR nj mW g8 hE 12) 5 Eg (all_next oZ (Fn gR nj mW g8 hE 12) 5 12 Ef (all_next oZ (Fn gR nj mW g8 hE 12) 17 4 Ee Ed))))
abbrev tM:List St:=((ke.drop 23).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:((ke.drop 23).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(tM.take 13).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:(tM.drop 13).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:((ke.drop 23).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 23).take 1) Ek (all_first tM (Fn gR nj mW g8 hE 12) 13 Ej Ei))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:((ke.drop 24).take 4).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
abbrev tN:List St:=((ke.drop 28).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:((ke.drop 28).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:(tN.take 13).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:(tN.drop 13).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ex:((ke.drop 28).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 28).take 1) En (all_first tN (Fn gR nj mW g8 hE 12) 13 Em El))
abbrev tO:List St:=((ke.drop 29).take 1).flatMap (kidsL gR g8 hE 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:((ke.drop 29).take 1).all (fun s=>!isGoalW nj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:(tO.take 14).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:(tO.drop 14).all (Fn gR nj mW g8 hE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ew:((ke.drop 29).take 1).all (Fn gR nj mW g8 hE 13)=true:=(expandR gR nj mW g8 hE 10 ((ke.drop 29).take 1) Er (all_first tO (Fn gR nj mW g8 hE 12) 14 Ep Eo))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:((ke.drop 30).take 1).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:((ke.drop 31).take 3).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:((ke.drop 34).take 8).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:(ke.drop 42).all (Fn gR nj mW g8 hE 13)=true:=by decide +kernel
abbrev FJ:List ℕ:=[4023,4029,4015,4027,4030,3999,4031,3575,3581,3567,3579,3582,3551,3583,3831,3837,3823,3835,3838,3807,3839,3063,3069,3055,3067,3070,3039,3071,3959,3965,3951,3963,3966,3935,3967,2039,2045,2031,2043,2046,2015,2047,4087,4093,4079,4091,4094,4063,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kY:((((((((((chkTr (unpackSw 0x6d285e3e455824c0c67648d261179d32349718b00572389168f80f64e7ce) 203840 iG ag au)&&(checkNodeS hH k7 kM gY hE 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13 gL))&&(ag.all (fun a=>a==il||an.contains a)))&&(iT.all (fun r=>[il,kO,m4,jW].contains r)))&&((((ag.all (fun a=>a==kO||aB.contains a))&&(ag.all (fun a=>a==jW||aH.contains a)))&&(chkKill hH 13 14 aH))&&(checkNodeS 15978240 6375936 9602304 gR 32 32 8 gM)))&&((((chkTr (unpackSw 0x8c780c78b84988a7c81530980170d51160542cb20718a24b5d751349655744d38d3113d175969961d6dd) mZ pY ak dM)&&(dM.all (fun a=>ad.contains a)))&&(checkNodeS gR nj mW g8 kb 0x8269a78a28a4925 14 gN))&&(ax.all (fun a=>ak.contains a))))&&((((chkKill hH 13 14 aw)&&(chkKill hH 13 14 aB))&&(chkKill rZ 10 14 bn))&&(chkKill kA 10 14 an)))&&(((((((chkKill hH 13 14 ag)&&(chkKill i9 11 14 ah))&&(chkKill i9 11 14 ak))&&(chkKill iX 11 14 ai))&&((((chkKill g7 11 14 aq)&&(chkKill hU 11 14 aj))&&(chkKill im 12 14 ad))&&(chkTr (unpackSw 0xd83d46d525785305264f1d17cd16444d5d37612e38df12370988701f6030a1) 511305630 g2 INP_ALL cc)))&&((((chkTr (unpackSw 0x4d85983463833014023c44451cc28c65e71e0451067e48a4) 766774125 lF INP_ALL b9)&&(chkTr (unpackSw 0x8442447598c144d5d32df1477871818852858032037c21c2) 494260253 kJ INP_ALL cj))&&(chkTr (unpackSw 0x6d38413df55924d0c77578c54635dd2d114b78730171488242059a28e1086958033832036547ce3481c2) ll kJ INP_ALL cj))&&(chkTr (unpackSw 0x6d88463e454c25e0d27578c54635cb2dd15161d7a331149718b00571488242058829a10e6958033835096487ce3424c8) 57996217782 kJ INP_ALL cj)))&&((((checkNodeS gR nj mW g8 hE 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14 gO)&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma DC:X 203840 ag 4:=U _ (G (G (G kY))) (Z (I (H (G jr))) me)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DE:T hH ag 13 kS:=N (H (G (G kY))) (E (Y 2047 vL) (E (Y 2047 pa) (E (Y 2047 rH) (E (Y 2047 vM) (E (Y 2047 tG) (E (Y 2047 vN) (E (Y 2047 vO) (E Dz (E rp (E (Y 2047 rF) (E vl (E vE (E (Y 2047 tc) (E vG (E (Y 2047 qL) (E (Y 2047 td) (E (Y 2047 te) (E (Y 2047 vQ) (E (Y 2047 rJ) (E (Y 2047 qO) (E (Y 2047 qm) (E (Y 2047 nH) (E sV (E (Y 2047 pe) (E (Y 2047 ow) (E (Y 2047 ox) (E (Y 2047 oz) (E (Y 2047 oA) (E vF (E (Y 2047 pp) (E vB (E DA (E vs (E vy (E vz (E rX (E (Y 2047 nm) (E (Y 2047 lS) (E (Y 2047 ov) (E (Y 2047 qi) (E (Y 2047 nn) (E (Y 2047 np) (E (Y 2047 o7) (E (Y 2047 qt) (E (Y 2047 rD) (E (Y 2047 nc) (E (Y 2047 rE) (E (Y 2047 rC) (E (Y 2047 s5) (E (Y 2047 qx) (E tC (E (Y 2047 pf) (E (Y 2047 nO) (E (Y 2047 oo) (E (Y 2047 DB) (E (Y 2047 qM) (E q1 (E vC (E tT (E tZ (E DC (E tD (E qv J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR hH k7 kM gY hE 10 (Rq hH k7 gL ag kS gY hE 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13) Dy (all_first lc (Fn hH k7 kM gY hE 12) 1 Dx (all_next lc (Fn hH k7 kM gY hE 12) 1 3 Dw (all_next lc (Fn hH k7 kM gY hE 12) 4 1 Dv (all_next lc (Fn hH k7 kM gY hE 12) 5 2 Du (all_next lc (Fn hH k7 kM gY hE 12) 7 1 Dt (all_next lc (Fn hH k7 kM gY hE 12) 8 2 Ds (all_next lc (Fn hH k7 kM gY hE 12) 10 2 Dr (all_next lc (Fn hH k7 kM gY hE 12) 12 4 Dq (all_next lc (Fn hH k7 kM gY hE 12) 16 1 Dp (all_next lc (Fn hH k7 kM gY hE 12) 17 1 Do (all_next lc (Fn hH k7 kM gY hE 12) 18 1 Dn (all_next lc (Fn hH k7 kM gY hE 12) 19 4 Dm Dl)))))))))))))
lemma DG:T hH ag 13 iT:=B ie (G (G (F jD))) DD DE
lemma DI:T hH ag 13 k8:=B il (F (G (G kY))) DF (rootFree_reqMono (I (G (G kY))) DG)
lemma DK:T hH ag 13 iJ:=B kO (G (H (G kY))) DH DI
lemma DM:T hH ag 13 jO:=B m4 (H (G (F jD))) DJ DK
lemma DN:T hH ag 13 []:=B jW (H (H (G kY))) DL DM
lemma qQ:X hH ag 13:=subRefuteFrom_of_rootFree DN
lemma Fv:T gR aH 14 [63,m4,kO,ie,il,iw,h6,iI,h5,hY]:=killP (F (H (G kY))) (Z (G (H (H jz))) qQ)
lemma DO:X 15978240 ax 8:=O (I (H (G kY))) (E vw J) (by decide +kernel)
lemma DP:X mZ ak 7:=U _ (G (F (G kY))) (Z (H (F (G kY))) tv)
lemma Fw:T gR ax 14 iR:=N (F (F (G kY))) (E DO (E vI (E vx (E (Z (H (F (I jC))) vH) (E (Y 2045 tB) (E (Y 2045 tA) (E (Z (H (F (I jC))) tC) (E (Z (H (F (I jC))) rX) (E (Z (I (F (G kY))) DP) (E (Z (H (F (I jC))) qQ) J)))))))))) (by decide +kernel)
lemma Fx:T gR aw 14 [63,m4,kO,jW,il,iw,h6,iI,h5,hY]:=killP (G (I (G kY))) (Z (G (I (G jD))) qQ)
lemma Fy:T gR aB 14 [63,m4,jW,ie,il,iw,h6,iI,h5,hY]:=killP (H (I (G kY))) (Z (G (H (G jt))) qQ)
lemma Fz:T gR bn 14 [m4,kO,jW,ie,il,iw,h6,iI,h5,hY]:=killP (F (I (G kY))) t1
lemma FA:T gR an 14 [63,m4,kO,jW,ie,iw,h6,iI,h5,hY]:=killP (I (I (G kY))) t0
lemma FB:T gR ag 14 [63,m4,kO,jW,ie,il,iw,h6,iI,h5,hY]:=killP (G (G (H kY))) qQ
lemma FC:T gR ah 14 [63,m4,kO,ie,il,iw,h6,iI,h5,hY,hX]:=killP (H (G (H kY))) u3
lemma FD:T gR ak 14 [63,kO,jW,ie,il,iw,h6,iI,h5,hY,hX]:=killP (F (G (H kY))) qy
lemma FE:T gR ai 14 [63,m4,kO,jW,il,iw,h6,iI,h5,hY,hX]:=killP (I (G (H kY))) oI
lemma FF:T gR aq 14 [63,m4,jW,ie,il,iw,h6,iI,h5,hY,hX]:=killP (G (H (H kY))) rK
lemma FG:T gR aj 14 [m4,kO,jW,ie,il,iw,h6,iI,h5,hY,hX]:=killP (H (H (H kY))) q8
lemma FH:T gR ad 14 [63,m4,kO,jW,ie,iw,h6,iI,h5,hY,hX]:=killP (F (H (H kY))) ph
lemma EQ:X 511305630 INP_ALL 10:=U _ (I (H (H kY))) (Y 2014 pa)
lemma ER:X 766774125 INP_ALL 8:=U _ (G (F (H kY))) (Y 990 nH)
lemma ES:X 494260253 INP_ALL 8:=U _ (H (F (H kY))) (Y 3900 ox)
lemma ET:X ll INP_ALL 8:=U _ (F (F (H kY))) (Y 3900 ox)
lemma EU:X 57996217782 INP_ALL 8:=U _ (I (F (H kY))) (Y 3900 ox)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FI:T gR INP_ALL 14 iB:=N (G (I (H kY))) (E tB (E vL (E tA (E rH (E EQ (E vM (E tG (E vN (E vO (E pa (E rF (E po (E uD (E ER (E rJ (E ES (E nH (E ru (E te (E ET (E EU (E vQ (E qO (E qm (E pe (E ow (E nM (E s4 (E ox (E oz (E qI (E oA (E rS (E qL (E tc (E td (E vf (E pp (E nm (E np (E rD (E rE (E o6 (E uU (E nn (E lS (E ov (E qi (E rU (E qM (E pg (E qK (E nf (E pm (E rW (E nv (E pf (E pl (E pk (E qF (E oX (E s6 (E rL J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR gR nj mW g8 hE 11 (Rq gR nj gO INP_ALL iB g8 hE 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14) EP (all_first ke (Fn gR nj mW g8 hE 13) 1 EO (all_next ke (Fn gR nj mW g8 hE 13) 1 2 EN (all_next ke (Fn gR nj mW g8 hE 13) 3 1 EM (all_next ke (Fn gR nj mW g8 hE 13) 4 3 EL (all_next ke (Fn gR nj mW g8 hE 13) 7 1 EK (all_next ke (Fn gR nj mW g8 hE 13) 8 1 EJ (all_next ke (Fn gR nj mW g8 hE 13) 9 1 EI (all_next ke (Fn gR nj mW g8 hE 13) 10 4 EH (all_next ke (Fn gR nj mW g8 hE 13) 14 1 EG (all_next ke (Fn gR nj mW g8 hE 13) 15 1 EF (all_next ke (Fn gR nj mW g8 hE 13) 16 1 EE (all_next ke (Fn gR nj mW g8 hE 13) 17 3 ED (all_next ke (Fn gR nj mW g8 hE 13) 20 1 EC (all_next ke (Fn gR nj mW g8 hE 13) 21 1 EB (all_next ke (Fn gR nj mW g8 hE 13) 22 1 EA (all_next ke (Fn gR nj mW g8 hE 13) 23 1 Ez (all_next ke (Fn gR nj mW g8 hE 13) 24 4 Ey (all_next ke (Fn gR nj mW g8 hE 13) 28 1 Ex (all_next ke (Fn gR nj mW g8 hE 13) 29 1 Ew (all_next ke (Fn gR nj mW g8 hE 13) 30 1 Ev (all_next ke (Fn gR nj mW g8 hE 13) 31 3 Eu (all_next ke (Fn gR nj mW g8 hE 13) 34 8 Et Es)))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FK:X 68719476735 INP_ALL 14:=coverTop (masks:=FJ) (by decide +kernel) (E EV (E EW (E EX (E EY (E EZ (E E0 (E E1 (E E2 (E E3 (E E4 (E E5 (E E6 (E E7 (E E8 (E E9 (E Fa (E Fb (E Fc (E Fd (E Fe (E Ff (E Fg (E Fh (E Fi (E Fj (E Fk (E Fl (E Fm (E Fo (E Fp (E Fq (E Fr (E Fs (E Ft (E Fu (E Fv (E Fw (E Fx (E Fy (E Fz (E FA (E FB (E FC (E FD (E FE (E FF (E FG (E FH (E FI J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all FK

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (7036029572 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (7036029572 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125343__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [17, 20]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [16, 24]⟩, ⟨.or, [23, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125343__k15_aux

open PEqualNP.Outside.V_meta_125343__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125343__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7036029572 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7036029572 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
