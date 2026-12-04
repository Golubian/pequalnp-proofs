import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125394__k15_aux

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
def TARGET_FULL : ℕ := 11026188092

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
lemma hGOAL_eq : enc (allCells.map (fun p => (11026188092 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev A7:=562298913
abbrev A8:=2145
abbrev A9:=721599168
abbrev Ba:=285605888
abbrev Bb:=221564928
abbrev Bc:=352407573
abbrev Bd:=664694784
abbrev Be:=270663736
abbrev Bf:=973316154
abbrev Bg:=221564941
abbrev Bh:=477216796
abbrev Bi:=939757112
abbrev Bj:=425984025
abbrev Bk:=369190272
abbrev Bl:=738380544
abbrev Bm:=255652800
abbrev Bn:=419534400
abbrev Bo:=886050100
abbrev j1:=44722196521
abbrev j4:=0x4e350554b49d5d180284879a8ce20419c2d038631e01b
abbrev j7:=766955565
abbrev j8:=903089525
abbrev j9:=56922430837
abbrev jB:=0xfffffffffffffffffffffffffffffffffffffff
abbrev jC:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jD:=0xffffffffffffffff
abbrev jE:=46182346795
abbrev jF:=34905131040
abbrev jI:=67612438462
abbrev jJ:=67628691328
abbrev jK:=8726282760
abbrev jN:=0x7ffffffffffffffffffffff
abbrev jP:=1090785345
abbrev jS:=17452565520
abbrev jV:=0x4c850954a58748b5cc89f40d101719
abbrev jW:=0x5167ce81084f89178d8d220a08469c
abbrev jZ:=4363141380
abbrev js:=0x7ffffffffffffffffffffffff
abbrev jt:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev ju:=0x7fffffffffffffff
abbrev jv:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jw:=68719476735
abbrev jx:=33294251968
abbrev jy:=31146235712
abbrev jz:=29451093696
abbrev k5:=0xfffffffffffffffffffffffffffffffffff
abbrev kB:=67662512064
abbrev kC:=42540628416
abbrev kF:=32723558400
abbrev kK:=16515072
abbrev kL:=903306613
abbrev kO:=10740844288
abbrev kP:=22553407680
abbrev kS:=0xffffffffffffff
abbrev kX:=31632774976
abbrev kd:=2181570690
abbrev ke:=31632656192
abbrev kh:=67645734912
abbrev kk:=34359738367
abbrev kl:=0xfffffffffffffff
abbrev kp:=54774205683
abbrev ks:=32723560320
abbrev ku:=67628687360
abbrev kx:=31632773120
abbrev ky:=32715696000
abbrev kz:=971477049
abbrev lA:=0x5554d86db65e84f81078d8917d28ce2491cc0c3046
abbrev lB:=11814043648
abbrev lC:=14180208640
abbrev lD:=30541987840
abbrev lE:=12888096768
abbrev lF:=12884951808
abbrev lG:=10739908648
abbrev lH:=35442438147
abbrev lL:=258048
abbrev lM:=8521760
abbrev lN:=0x4db5495a148f5c37dd84b7918c51dc1902c435a39b3dc41d31a44205909b0dc11d01a15a65e
abbrev ld:=2233928386592
abbrev le:=66572251008
abbrev lg:=15032443776
abbrev li:=56922430784
abbrev lj:=31632654365
abbrev lk:=903303221
abbrev lm:=0x4db54958348f5e17dd80384b8857918c51d920f24728118d2d135a39b3d940231a45d05c09b0da11a01915965e719
abbrev ln:=18258068544
abbrev lr:=11006003004
abbrev lt:=56606435458
abbrev lu:=11009148672
abbrev lv:=56619542656
abbrev lz:=0x820820820820
abbrev m2:=0x7fffffffffffff
abbrev m3:=835132529
abbrev m4:=954433592
abbrev m5:=954437120
abbrev m6:=425985600
abbrev m7:=1048575
abbrev m8:=5505045
abbrev mA:=409042944
abbrev mB:=36516274176
abbrev mC:=24702092736
abbrev mD:=58902183990
abbrev mE:=0x4e350b54549d5d180884279a8ce1c220a24428519c2d03903c631e08401b69c
abbrev mF:=24702186944
abbrev mG:=545392672
abbrev mH:=33806092224
abbrev mI:=425984000
abbrev mJ:=419430425
abbrev mK:=32212379520
abbrev mM:=32715694110
abbrev mN:=22554170688
abbrev mO:=32220243840
abbrev mP:=56920971329
abbrev mQ:=32220120960
abbrev mS:=0x5988a41ce20f25029218d2d110671e
abbrev mT:=0x4da49951d82369720b0853915de55c
abbrev mU:=0x4ce50f5505914925cd7a418c00661e
abbrev mV:=0x4d35164987cd81084f8917928ce1c720a18c35231204108400665969c61e
abbrev mX:=0x7195095cc58748b4c854a38944c40b3073483ca08914c10700b0480ca89f
abbrev mZ:=0x55d59c5de4994da51b24b3d10c5863
abbrev mb:=12848241
abbrev md:=23628088704
abbrev me:=37077647394
abbrev mf:=33814216704
abbrev mg:=7635468736
abbrev mh:=47256354816
abbrev mi:=63250341946
abbrev mj:=1056964608
abbrev ml:=28998219456
abbrev mm:=11026188092
abbrev mn:=57693288643
abbrev mo:=22552875072
abbrev mq:=31632773149
abbrev mr:=954433536
abbrev ms:=9150170671482912
abbrev mt:=357827904
abbrev mu:=85196805
abbrev mx:=0x4c750954b58848a5cc7d981b85d89a79c8de1ca28734d3d140d0410c510165c719
abbrev mz:=8593360640
abbrev n0:=45108338688
abbrev n1:=0x820820820820820
abbrev n2:=0x36438641831e3cc80289479a84850549d54b01b0c96c7
abbrev n3:=44034330665
abbrev n4:=28998108864
abbrev n5:=13962104832
abbrev n6:=30541873152
abbrev n7:=27917289088
abbrev n8:=20724843712
abbrev n9:=11024991744
abbrev nA:=40812306432
abbrev nB:=0x1c22851812032442c6
abbrev nC:=62292471482
abbrev nD:=133152
abbrev nE:=0x8420a39051669c822
abbrev nF:=2080
abbrev nH:=698781737
abbrev nI:=352408896
abbrev nJ:=340788480
abbrev nK:=746622977
abbrev nL:=286524724
abbrev nM:=616564801
abbrev nN:=14913024
abbrev nP:=0x417d37948978d88158561d41932972d821525634d4d3659
abbrev nR:=23628087318
abbrev nS:=40802191782
abbrev nT:=24702091287
abbrev nU:=40812150822
abbrev nV:=23997186070
abbrev nW:=44034330624
abbrev nY:=53687094450
abbrev nZ:=58902405174
abbrev nc:=23628087296
abbrev nd:=13045809
abbrev nf:=13048945
abbrev ng:=21815623680
abbrev nh:=58902183936
abbrev ni:=14176800768
abbrev nj:=59070221815
abbrev nl:=15036112896
abbrev nm:=11998593024
abbrev nn:=15036055552
abbrev np:=42949836840
abbrev nq:=61069295672
abbrev nr:=57982283136
abbrev ns:=32220241920
abbrev nt:=23622411648
abbrev nv:=13897077
abbrev nx:=31146233856
abbrev ny:=53687299250
abbrev nz:=49392315264
abbrev o0:=47244823296
abbrev o1:=45097328682
abbrev o2:=14180156224
abbrev o4:=0x4c850954a58b4875cc
abbrev o5:=29444014107
abbrev o6:=12884951052
abbrev o7:=42540625920
abbrev o8:=31146116928
abbrev o9:=59070443575
abbrev oA:=20332588
abbrev oB:=0x4d35577d981b85d89c79a8de1c724b34d3d10410c5
abbrev oC:=0x2c820a46036442331f3a23e175a69c1420845d4516
abbrev oD:=0x4d85167d281084f89178d8ce1cc20a04608465e69c
abbrev oF:=4457553
abbrev oG:=3272343552
abbrev oH:=5506368
abbrev oJ:=0x20820820820820820820
abbrev oL:=4032
abbrev oM:=21810462720
abbrev oN:=19327427712
abbrev oO:=54525952050
abbrev oP:=52626458819
abbrev oQ:=23997186048
abbrev oR:=10649640
abbrev oS:=36112994305
abbrev oT:=50478379008
abbrev oU:=13045760
abbrev oV:=22754201600
abbrev oW:=11009015808
abbrev oX:=21714542592
abbrev oY:=55848419328
abbrev oZ:=22554084672
abbrev oa:=18426101952
abbrev ob:=49404370944
abbrev oc:=65431392000
abbrev od:=66588503936
abbrev oe:=11009146880
abbrev og:=56619540480
abbrev oh:=0x5e350b54549d4d12e124319b1cf84679e7d26c164d050
abbrev oi:=0x5a15db54948f4c32a22dc1901c48dd7917c561264600e
abbrev ou:=681738240
abbrev ov:=0x39240d82489f4c25065c358148554469e71920c287
abbrev ow:=10915881
abbrev ox:=408946176
abbrev oy:=988520506
abbrev oz:=0x3dc45d41e31b39935a1450035d74952cb1898e37a1
abbrev p0:=0x54a50931100548b7a361d1975cc4c8
abbrev p3:=0x54a50948b5874c85cc61d7a3311005
abbrev p4:=0x75b44f0ca14908c04800710b5d58e1
abbrev p5:=7722816
abbrev p7:=14114112
abbrev pC:=3222012096
abbrev pD:=7633633280
abbrev pE:=7635468288
abbrev pF:=262143
abbrev pG:=2147746864
abbrev pH:=7518027776
abbrev pI:=7518028224
abbrev pJ:=8609202216
abbrev pK:=8878571520
abbrev pO:=2165719296
abbrev pQ:=0x6484957a160919b00330f70b74c6ca
abbrev pR:=0x5136ca68760970b64874c81f38d081
abbrev pS:=11714560
abbrev pT:=9850880
abbrev pU:=0x1068a41ce18d2922d120f25059871e
abbrev pV:=0x3d10c555d5de59c49951b4da24b863
abbrev pW:=0x3cd81b8de89d7da85979c5532470c1
abbrev pX:=11448363
abbrev pY:=0x3543954534173183d68df1417592c7
abbrev pa:=40374909120
abbrev pc:=988520448
abbrev pd:=805503024
abbrev pe:=835129344
abbrev pf:=869216256
abbrev pg:=352321557
abbrev ph:=289669137
abbrev pj:=630607872
abbrev pk:=903086133
abbrev pl:=1459508
abbrev pm:=287703096
abbrev pn:=683773953
abbrev po:=352322880
abbrev pp:=357913920
abbrev ps:=286672180
abbrev pt:=616634433
abbrev pv:=0x20820820820820820
abbrev px:=0x8900710b14c0ca048
abbrev q1:=0x20820820820820820820820820
abbrev q4:=9699365
abbrev q5:=0xfffffffffffffffffffffffff
abbrev q8:=7516193216
abbrev q9:=4294967295
abbrev qA:=44722028585
abbrev qB:=11009017600
abbrev qC:=21714542720
abbrev qD:=61069299200
abbrev qE:=13086277632
abbrev qF:=27269529600
abbrev qG:=64440487680
abbrev qH:=27917287450
abbrev qI:=11995710144
abbrev qJ:=22906406208
abbrev qK:=27262977600
abbrev qL:=49392315310
abbrev qM:=65447116800
abbrev qN:=26172458496
abbrev qO:=14176748352
abbrev qP:=30541874944
abbrev qQ:=22754099264
abbrev qR:=11814044352
abbrev qS:=61069069880
abbrev qT:=13962105664
abbrev qU:=31138633536
abbrev qV:=13958697792
abbrev qX:=41886316992
abbrev qY:=10740975360
abbrev qZ:=56921536704
abbrev qa:=0xc524b3d14994da51b55d59c5de863
abbrev qc:=218157069
abbrev qd:=822284337
abbrev qe:=834928689
abbrev qf:=630456357
abbrev qg:=839065650
abbrev qh:=954207744
abbrev qi:=419432000
abbrev qj:=119275968
abbrev qk:=903306560
abbrev qm:=36516134946
abbrev qn:=13958696960
abbrev qo:=37590138915
abbrev qp:=20406076608
abbrev qq:=35442130977
abbrev qr:=28360310784
abbrev qs:=20724842496
abbrev qt:=23622410240
abbrev qu:=24696156160
abbrev qv:=37077649570
abbrev qw:=33806090271
abbrev qx:=15032386432
abbrev qy:=62174761017
abbrev qz:=37590282240
abbrev rG:=822287424
abbrev rH:=698781696
abbrev rI:=688033833
abbrev rJ:=477216768
abbrev rK:=357826560
abbrev rL:=971476992
abbrev rM:=119275527
abbrev rN:=119304192
abbrev rO:=749912064
abbrev rP:=221565760
abbrev rQ:=477218560
abbrev rR:=766955520
abbrev rS:=903303168
abbrev rU:=357912597
abbrev rV:=286670900
abbrev rW:=616632321
abbrev rX:=340787220
abbrev rY:=494260253
abbrev rZ:=494262080
abbrev ra:=6444024192
abbrev rb:=10747945
abbrev rc:=85217280
abbrev rd:=6444048384
abbrev re:=7635496960
abbrev rf:=11983680
abbrev rg:=15179328
abbrev rh:=8878556928
abbrev ri:=14909496
abbrev sk:=208050
abbrev t0:=49073544000
abbrev t1:=16357847055
abbrev t4:=53435636800
abbrev t5:=53448478720
abbrev t6:=31625170973
abbrev t7:=42540466215
abbrev t8:=58888252800
abbrev t9:=44722196480
abbrev tA:=53687296050
abbrev tB:=44711448576
abbrev tC:=45108338730
abbrev tD:=63366479552
abbrev tE:=21680455680
abbrev tF:=0x5556db8612493cf0c3
abbrev tG:=62159818809
abbrev tH:=0x51682220a39008469c
abbrev tI:=0x5095cc58b4c854a487
abbrev tJ:=62277263418
abbrev tK:=65447120640
abbrev tL:=16106189760
abbrev tM:=22554169344
abbrev tN:=46171074603
abbrev tO:=0x3423834464053013c4
abbrev tP:=27917395584
abbrev tQ:=16110060480
abbrev tR:=53700406450
abbrev tS:=0x1c22032442851812c6
abbrev tT:=22554169365
abbrev tU:=62277029562
abbrev tV:=85197120
abbrev tW:=23991510400
abbrev tX:=0x20a51608482269c390
abbrev tY:=0x820820820820820820
abbrev tZ:=49404370990
abbrev ty:=54761045184
abbrev tz:=21479555200
abbrev ua:=46903590955
abbrev ub:=50466061248
abbrev uc:=30072112896
abbrev ud:=60129771576
abbrev ue:=64356089915
abbrev uf:=30541989632
abbrev ug:=36507361314
abbrev uh:=62159822400
abbrev ui:=59978776000
abbrev uj:=0x14c04808900710b0ca
abbrev v8:=1039650816
abbrev v9:=8593358848
abbrev wc:=0x70480890ca10b14c
abbrev x9:=6553625
abbrev ya:=5591061
abbrev a1:=inpA 3963
abbrev a2:=inpA 3582
abbrev a3:=inpA 3965
abbrev a4:=inpA 2789
abbrev a5:=inpA 2584
abbrev a6:=inpA 1321
abbrev a7:=inpA 3143
abbrev a8:=inpA 1385
abbrev a9:=inpA 3096
abbrev aA:=inpA 2043
abbrev aB:=inpA 3069
abbrev aC:=inpA 3575
abbrev aD:=inpA 3838
abbrev aE:=inpA 2046
abbrev aF:=inpA 3581
abbrev aG:=inpA 3959
abbrev aH:=inpA 3063
abbrev aI:=inpA 3067
abbrev aJ:=inpA 3835
abbrev aK:=inpA 3966
abbrev aL:=inpA 1328
abbrev aM:=inpA 368
abbrev aN:=inpA 3951
abbrev aO:=inpA 1616
abbrev aP:=inpA 1352
abbrev aQ:=inpA 1091
abbrev aR:=inpA 3139
abbrev aS:=inpA 1122
abbrev aT:=inpA 1556
abbrev aU:=inpA 2216
abbrev aV:=inpA 89
abbrev aW:=inpA 1358
abbrev aX:=inpA 2193
abbrev aY:=inpA 1588
abbrev aZ:=inpA 902
abbrev ad:=inpA 4087
abbrev ae:=inpA 3839
abbrev af:=inpA 4063
abbrev ag:=inpA 4094
abbrev ah:=inpA 4091
abbrev ai:=inpA 3967
abbrev aj:=inpA 3071
abbrev ak:=inpA 4079
abbrev al:=inpA 4093
abbrev an:=inpA 3831
abbrev ao:=inpA 2047
abbrev ap:=inpA 3583
abbrev aq:=inpA 3579
abbrev ar:=inpA 4023
abbrev au:=inpA 3551
abbrev aw:=inpA 3837
abbrev ax:=inpA 3807
abbrev ay:=inpA 4031
abbrev az:=inpA 2039
abbrev b2:=inpA 3154
abbrev b3:=inpA 2648
abbrev b4:=inpA 3732
abbrev b5:=inpA 3077
abbrev b6:=inpA 2728
abbrev b7:=inpA 248
abbrev b8:=inpA 2031
abbrev b9:=inpA 736
abbrev bA:=inpA 1896
abbrev bB:=inpA 928
abbrev bC:=inpA 2376
abbrev bD:=inpA 3084
abbrev bE:=inpA 4030
abbrev bF:=inpA 4029
abbrev bG:=inpA 1968
abbrev bH:=inpA 344
abbrev bI:=inpA 332
abbrev bJ:=inpA 2392
abbrev bK:=inpA 802
abbrev bL:=inpA 1346
abbrev bM:=inpA 3462
abbrev bN:=inpA 1554
abbrev bO:=inpA 882
abbrev bP:=inpA 1820
abbrev bQ:=inpA 340
abbrev bR:=inpA 3039
abbrev bS:=inpA 2677
abbrev bT:=inpA 3596
abbrev bU:=inpA 3512
abbrev bV:=inpA 3758
abbrev bW:=inpA 1646
abbrev bX:=inpA 1450
abbrev bY:=inpA 853
abbrev bZ:=inpA 3598
abbrev bd:=inpA 616
abbrev bf:=inpA 1045
abbrev bg:=inpA 2565
abbrev bh:=inpA 1240
abbrev bi:=inpA 1256
abbrev bj:=inpA 808
abbrev bk:=inpA 1105
abbrev bl:=inpA 1414
abbrev bn:=inpA 498
abbrev bo:=inpA 1112
abbrev bp:=inpA 3823
abbrev bq:=inpA 1660
abbrev br:=inpA 3610
abbrev bs:=inpA 4027
abbrev bt:=inpA 226
abbrev bu:=inpA 1192
abbrev bv:=inpA 1158
abbrev bw:=inpA 376
abbrev bx:=inpA 3217
abbrev bz:=inpA 3504
abbrev c2:=inpA 2676
abbrev c3:=inpA 2550
abbrev c4:=inpA 3179
abbrev c5:=inpA 1912
abbrev c6:=[(qo,8)]
abbrev c7:=inpA 2015
abbrev c8:=inpA 488
abbrev c9:=inpA 940
abbrev cA:=inpA 854
abbrev cB:=inpA 1844
abbrev cC:=inpA 500
abbrev cD:=inpA 1464
abbrev cE:=inpA 3332
abbrev cF:=inpA 2468
abbrev cG:=[(nH,9)]
abbrev cH:=inpA 3669
abbrev cI:=inpA 3395
abbrev cJ:=inpA 1942
abbrev cK:=inpA 1298
abbrev cL:=inpA 3070
abbrev cM:=inpA 888
abbrev cN:=inpA 3764
abbrev cO:=inpA 738
abbrev cP:=inpA 1870
abbrev cQ:=inpA 1320
abbrev cR:=inpA 3634
abbrev cS:=inpA 870
abbrev cT:=inpA 1101
abbrev cU:=[(pk,9)]
abbrev cV:=inpA 1117
abbrev cW:=inpA 3163
abbrev cX:=inpA 3238
abbrev cY:=inpA 1906
abbrev cZ:=inpA 3999
abbrev ca:=inpA 2824
abbrev cb:=inpA 2169
abbrev cc:=inpA 1380
abbrev cd:=inpA 2195
abbrev ce:=inpA 356
abbrev cf:=inpA 2045
abbrev cg:=inpA 378
abbrev ch:=inpA 1482
abbrev ci:=[(lD,9)]
abbrev cj:=inpA 868
abbrev ck:=inpA 1601
abbrev cl:=inpA 728
abbrev cm:=inpA 2856
abbrev cn:=inpA 3416
abbrev co:=inpA 1666
abbrev cp:=inpA 632
abbrev cq:=inpA 1717
abbrev cr:=inpA 3672
abbrev cs:=inpA 3207
abbrev ct:=inpA 3854
abbrev cu:=inpA 1696
abbrev cv:=inpA 1978
abbrev cw:=inpA 3733
abbrev cx:=inpA 3374
abbrev cy:=inpA 1892
abbrev cz:=inpA 884
abbrev d0:=inpA 1656
abbrev d1:=inpA 585
abbrev d2:=inpA 874
abbrev d3:=inpA 3740
abbrev d4:=inpA 3246
abbrev d5:=inpA 1357
abbrev d6:=inpA 2585
abbrev d7:=inpA 1722
abbrev d8:=inpA 3676
abbrev d9:=inpA 1602
abbrev dA:=inpA 3481
abbrev dB:=inpA 1390
abbrev dC:=inpA 3299
abbrev dD:=inpA 3435
abbrev dE:=inpA 2467
abbrev dF:=inpA 3235
abbrev dG:=inpA 3149
abbrev dH:=inpA 2217
abbrev dI:=inpA 2139
abbrev dJ:=inpA 2645
abbrev dK:=inpA 1908
abbrev dL:=inpA 2629
abbrev dM:=inpA 1350
abbrev dN:=inpA 1109
abbrev dO:=inpA 3160
abbrev dP:=inpA 3205
abbrev dQ:=[(n3,9)]
abbrev dR:=inpA 2160
abbrev dS:=[(ky,10)]
abbrev dT:=inpA 1566
abbrev dU:=inpA 1854
abbrev dV:=inpA 2757
abbrev dW:=inpA 473
abbrev dX:=inpA 1848
abbrev dY:=inpA 476
abbrev dZ:=inpA 2844
abbrev da:=[(lC,9)]
abbrev db:=[(qz,8)]
abbrev dc:=inpA 3372
abbrev de:=inpA 1964
abbrev df:=inpA 3221
abbrev dg:=inpA 1386
abbrev dh:=[(mr,8)]
abbrev di:=inpA 1777
abbrev dj:=inpA 1430
abbrev dk:=inpA 474
abbrev dl:=inpA 3055
abbrev dm:=[(nr,9)]
abbrev dn:=inpA 2476
abbrev dp:=[(mF,10)]
abbrev dq:=[(mt,8)]
abbrev dr:=inpA 3567
abbrev ds:=inpA 3935
abbrev dt:=inpA 4015
abbrev du:=inpA 2117
abbrev dv:=inpA 2136
abbrev dw:=[(nd,8)]
abbrev dx:=inpA 2772
abbrev dy:=inpA 3298
abbrev dz:=inpA 3736
abbrev e0:=inpA 3437
abbrev e1:=inpA 1510
abbrev e2:=inpA 4020
abbrev e3:=inpA 3572
abbrev e4:=inpA 3354
abbrev e5:=[(553785408,5)]
abbrev e6:=[(8785953,5),(4526097,5)]
abbrev e7:=[(nd,7),(mb,7),(8652897,5),(4526097,5),(8788032,5),(4527168,5)]
abbrev e8:=[(mA,5),(ou,5)]
abbrev e9:=[(me,5),(qm,5),(oO,7),(nU,7),(nV,9),(nh,7)]
abbrev eA:=inpA 549
abbrev eB:=inpA 2285
abbrev eC:=inpA 2297
abbrev eD:=inpA 2532
abbrev eE:=inpA 1838
abbrev eF:=inpA 3620
abbrev eG:=inpA 2022
abbrev eH:=inpA 1006
abbrev eI:=inpA 1356
abbrev eJ:=inpA 2030
abbrev eK:=inpA 3974
abbrev eL:=inpA 3103
abbrev eM:=[(m3,10)]
abbrev eN:=inpA 2137
abbrev eO:=inpA 3413
abbrev eP:=inpA 3411
abbrev eQ:=inpA 1828
abbrev eR:=inpA 1914
abbrev eS:=inpA 3150
abbrev eT:=inpA 1846
abbrev eU:=inpA 982
abbrev eV:=inpA 2684
abbrev eW:=inpA 1102
abbrev eX:=inpA 1620
abbrev eY:=inpA 1354
abbrev eZ:=inpA 3485
abbrev ea:=inpA 774
abbrev eb:=inpA 2988
abbrev ec:=inpA 1402
abbrev ed:=inpA 1778
abbrev ee:=inpA 1370
abbrev ef:=inpA 1786
abbrev eg:=inpA 3589
abbrev eh:=[(rR,9)]
abbrev ei:=inpA 2957
abbrev ej:=inpA 2905
abbrev ek:=inpA 3900
abbrev el:=inpA 3186
abbrev em:=inpA 3192
abbrev en:=inpA 1418
abbrev eo:=[(mM,10),(ky,10)]
abbrev ep:=inpA 2344
abbrev er:=[(ow,8)]
abbrev es:=inpA 420
abbrev et:=inpA 2901
abbrev eu:=inpA 3700
abbrev ev:=inpA 3111
abbrev ew:=[(62277267072,9)]
abbrev ex:=inpA 1974
abbrev ey:=[(ks,11)]
abbrev ez:=inpA 852
abbrev f0:=inpA 2797
abbrev f1:=[(kF,9),(rJ,6),(lF,5),(6543138816,5),(qE,5),(nt,6),(28353603200,7),(mO,9),(ky,9)]
abbrev f2:=[(199728,5)]
abbrev f3:=[(408944664,5),(pc,7),(oR,5)]
abbrev f4:=[(mb,6),(q4,5),(216372,6),(li,9)]
abbrev f5:=[(pI,7)]
abbrev f6:=[(li,9),(nv,8)]
abbrev f7:=[(n5,5)]
abbrev f8:=[(443023386,5),(qg,5),(15441978,6),(m4,8)]
abbrev f9:=[(14180155392,5)]
abbrev fA:=[(pd,5),(tG,10),(qd,7),(971243577,9),(m4,9),(n3,9)]
abbrev fB:=[(46182170667,9)]
abbrev fC:=[(rb,5),(35987128353,5),(qq,5),(A7,5),(698613801,7)]
abbrev fD:=[(ow,7),(nW,6),(n0,6),(8785953,5),(lB,5),(rb,5),(35442266112,5)]
abbrev fE:=[(ky,10),(lD,9)]
abbrev fF:=[(30534647808,8)]
abbrev fG:=[(qD,9),(m5,9)]
abbrev fH:=[(ow,7)]
abbrev fI:=[(ns,8)]
abbrev fJ:=[(nl,6),(30072225792,5),(27924209664,4)]
abbrev fK:=[(rJ,6),(rd,4),(lE,5),(ns,7),(6543138816,5),(qE,5),(oM,5)]
abbrev fL:=[(qr,6),(nn,5),(lD,8)]
abbrev fM:=[(n6,6),(nl,6),(qr,6),(rJ,6),(15270993920,7)]
abbrev fN:=inpA 998
abbrev fO:=inpA 1388
abbrev fP:=[(oZ,5),(tM,4),(22548665664,4)]
abbrev fQ:=inpA 2765
abbrev fR:=inpA 2524
abbrev fS:=inpA 760
abbrev fT:=[(60129775104,6),(55848209664,4),(55848422656,7),(55834791168,5),(lF,5),(64440483840,7),(o0,6)]
abbrev fU:=[(pX,8)]
abbrev fV:=[(nW,6),(lB,5),(o1,7)]
abbrev fW:=[(nW,6),(tN,7),(n0,7)]
abbrev fX:=[(tN,7),(pX,7),(45097156650,5),(qq,5),(qm,5)]
abbrev fY:=inpA 1702
abbrev fZ:=[(n0,6),(nW,6),(11814088704,5)]
abbrev fa:=[(qn,5)]
abbrev fb:=[(qp,8)]
abbrev fc:=[(mb,8)]
abbrev fd:=[(8652897,5),(qq,5),(oF,5),(ln,5),(mb,7),(18258067473,5),(54774205632,7)]
abbrev fe:=[(nR,7),(md,7),(nS,7),(nU,7),(nY,7),(23622321536,5)]
abbrev ff:=[(nc,5),(23622321536,5),(q8,5),(20401095872,5),(40802191744,5),(40802189350,5),(23622320150,5),(md,7),(nR,7),(nS,7),(mC,9),(nT,9),(41886157287,10),(kp,10),(57996217782,10)]
abbrev fg:=[(oQ,8),(qr,7),(oG,4),(11995709440,4),(pD,5),(20719861760,5),(nm,6),(pE,7),(qs,7),(23991418880,5)]
abbrev fh:=inpA 490
abbrev fj:=inpA 3237
abbrev fk:=[(oR,5),(rH,7),(rI,6),(ou,5)]
abbrev fl:=[(n0,7),(np,5),(oR,5),(42960322560,5)]
abbrev fm:=[(nH,9),(ou,5),(np,5),(tB,8),(n3,9)]
abbrev fn:=[(qt,5)]
abbrev fo:=[(me,5)]
abbrev fp:=[(818085888,5),(oU,5)]
abbrev fq:=[(pe,8)]
abbrev fr:=[(51552390144,6),(35442268224,6),(36516276352,6),(62292467712,9),(61218459648,9),(46171077312,9),(61203521088,9),(nN,8),(10918464,8)]
abbrev fs:=[(np,5),(pd,5)]
abbrev ft:=[(pI,7),(pE,7),(pD,5),(oG,4),(q8,5),(ra,4)]
abbrev fu:=[(n5,5),(Bb,5),(14180155392,5)]
abbrev fv:=[(rJ,6),(n6,6)]
abbrev fw:=[(lC,8),(lD,8),(mI,5),(rK,5)]
abbrev fx:=[(oR,5),(rb,5)]
abbrev fy:=[(822083633,5),(pg,5),(ph,5),(mu,5),(q4,5),(m8,5),(qe,7),(qf,7)]
abbrev fz:=[(lg,7),(lF,5),(qx,5),(n7,5),(30064885760,5)]
abbrev g0:=[(ow,7),(q4,5),(pT,5),(pS,5)]
abbrev g1:=[(qf,7),(pj,7),(11980845,8),(Bg,7)]
abbrev g2:=[(pT,5),(rb,5)]
abbrev g3:=[(oc,10),(qL,10)]
abbrev g4:=[(mi,10)]
abbrev g5:=[(63250345658,11)]
abbrev g6:=[(54526156850,9)]
abbrev g7:=inpA 1973
abbrev g8:=inpA 1909
abbrev g9:=inpA 2553
abbrev gA:=inpA 2854
abbrev gB:=[(mh,6),(nl,6),(n0,6),(nA,6)]
abbrev gC:=inpA 2982
abbrev gD:=[(mt,6)]
abbrev gE:=[(29451091968,8),(6555200,5),(lB,5),(mI,5),(qs,6),(289670208,5),(ln,5),(460064448,7)]
abbrev gF:=[(n7,5),(lB,5),(28353496704,7),(nm,7),(n8,9)]
abbrev gG:=[(29451091968,8),(qs,6),(460064448,7),(mI,5),(qp,6),(6555200,5),(lB,5),(289670208,5)]
abbrev gH:=[(29444015808,8),(qK,6),(qF,6),(qr,6),(29451091968,8),(qI,6),(qs,6),(m6,6),(323749056,5),(187433664,5),(443025024,5),(460064448,7)]
abbrev gI:=[(mb,7),(q4,5),(oH,5)]
abbrev gJ:=[(ob,8),(o6,5),(np,5),(nA,7),(15032442894,7),(o1,7),(49404182574,8)]
abbrev gK:=[(rH,7),(pj,7),(rI,6),(qc,6),(pS,5),(pT,5)]
abbrev gL:=inpA 1980
abbrev gM:=inpA 2934
abbrev gN:=inpA 1013
abbrev gO:=[(rG,7)]
abbrev gP:=[(pe,7)]
abbrev gQ:=inpA 2653
abbrev gR:=[(51266715695,11),(j9,10),(jz,10),(qk,10),(qL,10),(29451091995,10),(t1,9),(55616679987,9),(rg,9),(m5,9),(qD,9),(698784320,9),(ml,8),(nH,8),(15445632,8),(11451072,8),(nz,8),(ob,8),(o5,8),(29451091968,8),(29444015808,8),(rS,8),(835129393,8),(qJ,7),(460064448,7),(nv,7),(ns,7),(15270993920,7),(pX,7),(tL,7)]
abbrev gS:=[(n7,5),(28353496704,7),(lg,7),(28353495040,4),(qx,5),(lF,5),(26172555264,5),(qE,5),(tW,9),(mK,9)]
abbrev gT:=[(n7,5),(28353496704,7),(lg,7),(28353495040,4),(qx,5),(lF,5),(26172555264,5),(qE,5),(tW,9)]
abbrev gU:=[(335627520,5),(pp,9),(lD,9),(tV,5),(rc,5),(rK,5),(po,5),(27269531200,9),(nJ,5),(qi,5),(mI,5),(151032384,5),(9817030656,5),(mA,5),(qN,5),(218157888,7),(qO,7),(rJ,7),(n6,7),(14176801600,9),(31625172800,10),(kx,10)]
abbrev gV:=[(mJ,5),(153354249,5),(x9,5)]
abbrev gW:=[(n7,5),(qx,5),(30072111104,4),(nn,5)]
abbrev gX:=[(mt,8),(qK,7),(oH,5),(ln,5),(po,5),(m6,8),(qP,9),(ox,5)]
abbrev gY:=[(mi,10),(qD,9)]
abbrev gZ:=[(pS,5),(42960322560,5),(lE,5)]
abbrev ga:=[(li,9),(nv,7)]
abbrev gb:=[(ny,8)]
abbrev gc:=[(52626398321,9)]
abbrev ge:=[(li,9)]
abbrev gf:=[(27924211328,7),(11814089408,7)]
abbrev gg:=inpA 1774
abbrev gh:=[(li,8)]
abbrev gi:=[(55848209664,4),(55834791168,5),(mb,6),(203889,5),(39738149221,7),(55848422656,7),(tT,7),(oY,4)]
abbrev gj:=[(md,6)]
abbrev gk:=inpA 1962
abbrev gl:=inpA 2894
abbrev gm:=inpA 3607
abbrev gn:=inpA 3747
abbrev gp:=[(203889,5),(nd,6),(nv,7),(li,8)]
abbrev gq:=[(15175737,9)]
abbrev gr:=[(po,5)]
abbrev gt:=[(174720,5),(o0,7),(lg,7)]
abbrev gu:=[(m4,9)]
abbrev gv:=[(oR,5),(ow,7),(rb,5),(x9,5),(nd,7),(pe,6)]
abbrev gw:=[(971243577,9)]
abbrev gx:=[(n8,9)]
abbrev gy:=[(po,5),(rK,5),(rc,5),(tV,5),(335627520,5),(nJ,5),(nI,7),(357912576,7)]
abbrev gz:=[(qI,7),(qr,7),(n8,8),(27269531200,9)]
abbrev h5:=[(ku,11)]
abbrev h6:=[(55834791168,5),(ob,8),(oc,9),(qM,9),(63250345600,9),(t8,9),(ky,9),(kF,9),(nz,8),(rJ,6),(n6,6),(rO,5),(443025024,5),(md,6),(tP,5),(nN,6),(qh,5),(374867328,5),(15270936576,5)]
abbrev h7:=[(pC,5)]
abbrev h8:=[(30064885760,5),(n5,6),(30072111104,4)]
abbrev h9:=[(nx,8)]
abbrev hB:=inpA 3510
abbrev hC:=[(nt,6),(mM,9),(mi,9),(ky,9),(oc,9),(nz,8),(t8,9),(Bk,5),(61069069824,5),(o0,6),(939757056,6),(174762,5),(55834791168,5),(nS,6),(Bl,5),(nY,6),(sk,5),(63250345600,9)]
abbrev hE:=[(tK,11)]
abbrev hG:=[(rb,5),(oR,5),(35442266112,5),(ow,7),(8785953,5),(t9,8),(44722028544,5)]
abbrev hH:=[(886046772,5),(nU,6),(me,5),(nV,8)]
abbrev hI:=[(le,10),(57996438912,9),(15978240,7),(nl,7),(nA,6),(nc,5),(lE,5)]
abbrev hJ:=[(oc,10),(od,11)]
abbrev hO:=[(ky,10),(od,11)]
abbrev hQ:=[(oc,10)]
abbrev hU:=[(oQ,8)]
abbrev hV:=[(32723435520,9)]
abbrev hW:=[(nz,9)]
abbrev hX:=[(66588499968,10)]
abbrev hY:=[(ob,9)]
abbrev hZ:=[(ob,8),(lD,8),(pS,5),(nn,5),(rJ,6),(n6,6),(qr,6),(886259712,6),(pc,7),(nh,7)]
abbrev hk:=inpA 2556
abbrev i0:=[(qF,6),(qO,6),(qK,6),(n6,6),(o8,6),(mt,6),(m6,6),(qJ,7)]
abbrev i1:=[(jI,12),(66521915261,12),(jJ,12),(51266911168,12),(ks,11),(jx,11),(65514495808,11),(kL,11),(1039650877,11),(528347167,11),(33294250015,11),(j9,10),(1056694334,10),(kz,10),(jz,10),(qk,10),(mM,10),(ky,10),(29451091995,10),(lk,10),(j8,10),(rY,10),(jE,9),(mi,9),(kF,9),(li,9),(ml,9),(ke,9),(lj,9),(oc,9),(t6,9),(qM,9),(t7,9),(o7,9),(t8,9),(63250345600,9),(jy,9),(t0,9),(t1,9),(55616679987,9),(lD,9),(1022607360,9),(32723435520,9),(nH,8),(nz,8),(ob,8),(o5,8),(29451091968,8),(29444015808,8),(rS,8),(835129393,8),(956538432,8),(qJ,7),(460064448,7),(nv,7),(ns,7),(15270993920,7),(pX,7),(tL,7),(28353603200,7),(tN,7),(Bd,7),(64440483840,7)]
abbrev i2:=inpA 1913
abbrev i3:=[(lD,8)]
abbrev i4:=[(lj,10),(t6,9),(rY,9),(31146233885,9),(14180208653,9),(rU,9),(30534647836,9),(Bh,7),(Bc,7),(qc,6),(rJ,6),(n6,6),(qF,6),(357826581,6),(31138631680,6),(30072225792,5),(ya,5),(mu,5),(lE,5),(m8,5),(mJ,5),(pg,5),(ph,5),(x9,5),(o6,5),(153354249,5),(rX,5),(5452595205,5),(335626260,5),(tM,4),(mI,4),(340869120,4)]
abbrev i5:=[(187433664,5),(rP,7),(qj,5),(rN,5)]
abbrev i6:=[(qH,5),(ud,5),(tA,6),(45097156650,5),(15441978,6)]
abbrev i7:=[(tA,6),(19332071442,5),(45097156650,5),(36507224226,5),(qH,5),(ud,5),(ny,8),(60129775160,7),(15445690,8),(62292467770,9),(nY,7),(ny,9)]
abbrev i8:=inpA 2213
abbrev i9:=[(62292467770,9),(tR,9),(15445690,8),(ny,8),(tU,7),(60129775160,7),(15441978,6),(nY,6),(n0,6),(tA,6),(nN,6),(o1,6),(60129775104,6),(45097331328,6),(ri,5),(ud,5),(sk,5),(tP,5),(174762,5),(qm,5),(qH,5),(45097156650,5),(19332071442,5),(36507224226,5),(27924209664,4),(6923904,4),(ug,4),(45097328640,4)]
abbrev iA:=[(ml,9),(4981952,5),(nt,6),(md,6),(ns,7),(jy,9),(oH,5)]
abbrev iB:=inpA 2838
abbrev iC:=[(qV,5)]
abbrev iD:=[(qU,6)]
abbrev iE:=[(6657600,5),(oZ,5),(qV,5),(30072225792,5)]
abbrev iF:=[(nl,6),(md,6),(ns,7),(mQ,7),(nt,6),(oZ,5),(tP,5),(11814088704,5),(6657600,5),(ml,8),(7518056448,6),(lg,6),(pI,6),(qV,5),(30072225792,5),(tL,7),(jy,9)]
abbrev iG:=[(64424759040,9)]
abbrev iH:=[(rU,9)]
abbrev iI:=[(rS,9)]
abbrev iJ:=inpA 2725
abbrev iK:=inpA 2637
abbrev iL:=inpA 3157
abbrev iM:=[(nd,7),(q4,5),(qe,6),(m8,5),(rX,5),(rK,5),(4526097,5),(rS,8),(pe,6)]
abbrev iN:=[(qk,10),(lk,10)]
abbrev iO:=[(pp,9),(rU,9)]
abbrev iP:=[(qk,10)]
abbrev iQ:=inpA 3423
abbrev iR:=[(nv,8),(rK,5),(ph,5),(289670208,5),(rX,5),(nJ,5),(q4,5),(8652897,5),(m8,5),(oH,5),(mb,7),(qe,6),(903089472,7)]
abbrev iS:=[(rY,10)]
abbrev iT:=inpA 3439
abbrev iU:=inpA 3422
abbrev iV:=[(qx,5),(n7,5),(23622321536,5),(nt,7)]
abbrev iW:=[(630458725,9)]
abbrev iX:=[(rX,5),(po,5),(mu,5),(tV,5),(620759397,6),(nJ,5),(nv,7)]
abbrev iY:=[(qK,6),(m6,6),(po,5),(ln,5),(qP,7)]
abbrev iZ:=[(qF,6),(n6,6),(m6,6),(oH,5),(ng,5)]
abbrev ia:=[(oZ,5)]
abbrev ib:=[(lF,5),(22548665664,4),(o8,6),(lE,5),(mN,7),(tM,4)]
abbrev ic:=[(mO,9),(nt,6),(ns,7),(ml,9),(jy,9),(20406154432,7)]
abbrev ie:=[(3222024192,5),(oH,5),(ln,5),(pC,5),(md,6)]
abbrev ig:=[(oH,5),(7456512,5)]
abbrev ii:=[(mN,7)]
abbrev ij:=[(lE,5),(oH,5)]
abbrev ik:=[(61069066296,5)]
abbrev il:=[(p5,7),(5592384,5)]
abbrev im:=[(mF,9),(jy,9),(ns,7),(qT,7),(md,6),(7518056448,6),(n5,5),(nn,5),(lB,5),(oH,5),(6555200,5)]
abbrev io:=[(mQ,9)]
abbrev ip:=[(lg,7),(19332072576,5),(lF,5),(rd,5),(ra,5),(nt,7),(mQ,8),(ns,8)]
abbrev iq:=[(mC,9),(mO,10)]
abbrev ir:=[(ns,7),(ml,9),(jy,9),(nt,6),(md,6),(oH,5),(4981952,5)]
abbrev it:=[(ra,4)]
abbrev iu:=[(jy,9),(ml,8),(mQ,7),(nl,6),(n5,6),(lg,6),(tP,5),(11814088704,5),(15036056448,5),(6657600,5),(30064885760,5)]
abbrev iv:=[(jy,9),(ml,9),(nt,6),(ns,7),(mO,9),(20406154432,7)]
abbrev iw:=[(mF,9),(qU,8),(p5,7)]
abbrev ix:=inpA 1898
abbrev iy:=[(mO,9),(jy,9),(16110121920,9),(27924211328,7),(11814089408,7),(p5,6),(nt,6),(7518056448,6),(6657600,5),(lE,5),(lF,5),(2929344,4),(6923904,4)]
abbrev iz:=[(mF,9),(jy,9),(mC,8),(p5,7),(nl,7),(nt,6),(7518056448,6),(q8,5),(qt,5)]
abbrev j0:=[oL,lL,kK,kh,jP,kd,jZ,jK]
abbrev j2:=[jZ,jK,jS,jF]
abbrev j3:=[63,oL,mj,kd,jZ,jK,jS,jF]
abbrev j5:=[jP,kd,jK,jS]
abbrev j6:=[jP,jZ,jK,jF]
abbrev jA:=[jP,jK,jF]
abbrev jG:=[oL,lL,kK,mj,kh,kd,jZ,jK,jS,jF]
abbrev jH:=[jP,jZ,jF]
abbrev jL:=[63,oL,lL,mj,kh,kd,jZ,jK,jS,jF]
abbrev jM:=[kd,jZ,jK,jS,jF]
abbrev jO:=[jF]
abbrev jQ:=[oL,lL,kK,mj,kd,jZ,jK,jS,jF]
abbrev jR:=[63,oL,lL,mj,kd,jZ,jK,jS,jF]
abbrev jT:=[oL,kK,mj,kd,jZ,jK,jS,jF]
abbrev jU:=[jP,jF]
abbrev jX:=[63,jP,jZ,jS,jF]
abbrev jY:=[kd,jS,jF]
abbrev ja:=[(jI,12),(66521915261,12),(jJ,12),(51266911168,12),(jx,11),(65514495808,11),(od,11),(kL,11),(1039650877,11),(67628433470,11),(33294250015,11),(j9,10),(1056694334,10),(kz,10),(jz,10),(qk,10),(qL,10),(jE,10),(29451091995,10),(oc,10),(ua,10),(64340623419,10),(mi,9),(mM,9),(ky,9),(kF,9),(ke,9),(lj,9),(t6,9),(qM,9),(t7,9),(o7,9),(t8,9),(63250345600,9),(jy,9),(j8,9),(rY,9),(t0,9),(t1,9),(55616679987,9),(27269529625,9),(li,8),(ml,8),(nH,8),(rg,8),(nz,8),(ob,8),(o5,8),(29451091968,8),(29444015808,8),(rS,8),(835129393,8),(qJ,7),(460064448,7),(nv,7),(ns,7),(15270993920,7),(pX,7),(tL,7),(28353603200,7),(tN,7),(Bd,7),(64440483840,7)]
abbrev jb:=[(nr,8),(mC,8),(li,9),(57996438912,9),(41886314496,8),(5592384,5),(13847808,5),(9853248,5),(p7,8),(mF,9),(qX,9)]
abbrev jc:=[(qi,5)]
abbrev jd:=[(od,11),(59070447040,11),(jx,11),(65514495808,11),(50478382016,11),(oT,10),(le,10),(66588499968,10),(jy,9),(mF,9),(li,9),(57996438912,9),(qX,9),(p7,9),(ml,8),(mC,8),(41886314496,8),(nr,8),(nz,8),(ob,8),(15978240,7),(p5,7),(rf,7),(54774205632,7),(ns,7),(tL,7),(64440483840,7),(mQ,7),(qT,7),(nl,7),(mN,6),(nx,6),(qU,6),(o8,6),(md,6),(qp,6),(nW,6),(n0,6),(pI,6),(nN,6),(lg,6),(mh,6),(o0,6),(nA,6),(nt,6),(60129775104,6),(qR,6),(qV,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(n5,5),(30072225792,5),(oZ,5),(55834791168,5),(tP,5),(11814088704,5),(15036056448,5),(nc,5),(oH,5),(pS,5),(pT,5)]
abbrev je:=[(50478382016,11),(59070447040,11),(jx,11),(65514495808,11),(od,11),(le,10),(oT,10),(jy,9),(mF,9),(li,9),(57996438912,9),(qX,9),(p7,9),(ml,8),(mC,8),(nr,8),(nz,8),(ob,8),(41886314496,8),(15978240,7),(p5,7),(rf,7),(ns,7),(tL,7),(64440483840,7),(mQ,7),(30072227584,7),(nl,7),(mN,6),(qU,6),(o8,6),(md,6),(nW,6),(n0,6),(pI,6),(nN,6),(lg,6),(mh,6),(o0,6),(nA,6),(nt,6),(60129775104,6),(qV,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oZ,5),(55834791168,5),(tP,5),(11814088704,5),(15036056448,5),(6657600,5),(7456512,5),(5592384,5),(13847808,5),(9853248,5),(q8,5),(oH,5),(183040,5),(216320,5),(nc,5)]
abbrev jf:=[(45097328640,4)]
abbrev jg:=[(jx,11),(65514495808,11),(od,11),(59070447040,11),(50478382016,11),(mO,10),(oT,10),(le,10),(mF,9),(qG,9),(li,9),(jy,9),(57996438912,9),(qX,9),(mC,9),(nr,9),(ml,8),(nz,8),(ob,8),(ns,8),(mQ,8),(41886314496,8),(p7,8),(tL,7),(mN,7),(55848422656,7),(64440483840,7),(rf,7),(p5,7),(15978240,7),(nl,7),(lg,7),(nA,7),(nt,7),(qU,6),(o8,6),(md,6),(nW,6),(n0,6),(pI,6),(nN,6),(mh,6),(o0,6),(60129775104,6),(qV,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oZ,5),(55834791168,5),(tP,5),(11814088704,5),(15036056448,5),(6657600,5),(5592384,5),(13847808,5),(9853248,5),(62277263360,5),(nc,5),(oN,5),(q8,5)]
abbrev jh:=[(jx,11),(65514495808,11),(od,11),(59070447040,11),(50478382016,11),(oT,10),(le,10),(mF,9),(li,9),(jy,9),(57996438912,9),(qX,9),(ml,8),(mC,8),(nr,8),(nz,8),(ob,8),(41886314496,8),(p7,8),(ns,7),(tL,7),(64440483840,7),(mQ,7),(rf,7),(p5,7),(15978240,7),(nl,7),(mN,6),(qU,6),(o8,6),(md,6),(nW,6),(n0,6),(pI,6),(nN,6),(lg,6),(mh,6),(o0,6),(nA,6),(nt,6),(60129775104,6),(qV,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oZ,5),(55834791168,5),(tP,5),(11814088704,5),(15036056448,5),(6657600,5),(5592384,5),(13847808,5),(9853248,5),(nc,5),(q8,5),(qt,5),(lE,5),(lF,5),(oY,4),(27924209664,4)]
abbrev ji:=[(65514495808,11),(pk,9),(jE,9),(51254397935,12)]
abbrev jj:=[(630610240,9)]
abbrev jk:=[(60129775104,6),(939757056,6),(qK,7),(Bn,6),(203840,5),(qD,8),(956538432,8),(51539807232,5),(qN,5)]
abbrev jl:=[(o7,10)]
abbrev jm:=[(nA,6),(Bd,7),(pT,5),(35442266112,5),(3222024192,5),(pC,5),(pI,6),(re,8),(mg,8),(qX,9)]
abbrev jn:=[(jI,12),(66521915261,12),(jJ,12),(51266911168,12),(jx,11),(65514495808,11),(ku,11),(kL,11),(1039650877,11),(kC,11),(42540468711,11),(33294250015,11),(j9,10),(1056694334,10),(kp,10),(kx,10),(kz,10),(jz,10),(qk,10),(j7,10),(jE,10),(29451091995,10),(ke,10),(lk,10),(j8,10),(rZ,10),(j1,10),(mF,9),(mi,9),(mM,9),(ky,9),(kF,9),(oy,9),(lj,9),(oc,9),(t6,9),(qM,9),(t7,9),(o7,9),(t8,9),(63250345600,9),(jy,9),(rY,9),(qX,9),(t0,9),(t1,9),(55616679987,9),(uf,9),(nf,9),(li,8),(ml,8),(Bm,8),(nH,8),(mg,8),(lC,8),(lD,8),(nz,8),(re,8),(ob,8),(o5,8),(29451091968,8),(29444015808,8),(nv,8)]
abbrev jo:=[(rL,9),(qk,10),(j7,10),(jx,11),(62277267072,9),(66521915261,12),(65514495808,11),(m5,9),(j9,10),(ty,7),(63265546240,10),(46892497600,10),(nt,6)]
abbrev jp:=[(jz,10),(65514495808,11),(nz,8),(kL,11),(jx,11),(qP,7),(rQ,7),(66521915261,12),(51266911168,12),(64340868800,11),(ui,11),(ky,10),(23997187456,8),(m5,8),(rZ,10),(ke,10),(183040,5)]
abbrev jq:=[(66521915261,12),(jI,12),(jJ,12),(51266911168,12),(55616683251,11),(jx,11),(65514495808,11),(kL,11),(1039650877,11),(nC,11),(33294250015,11),(j9,10),(1056694334,10),(29451091995,10),(mi,10),(tG,10),(kz,10),(jz,10),(qk,10),(lj,10),(j8,10),(j1,10),(oy,9),(jE,9),(31146233885,9),(mD,9),(mM,9),(ky,9),(kF,9),(ke,9),(oc,9),(t6,9),(qM,9),(t7,9),(o7,9),(t8,9),(63250345600,9),(jy,9),(rY,9),(62292467770,9),(t0,9),(t1,9),(55616679987,9),(tR,9),(52626398321,9),(14180208653,9),(pk,9),(971243577,9),(li,8),(ml,8),(15445690,8),(nV,8),(nH,8),(m4,8),(nz,8),(ob,8),(o5,8),(29451091968,8),(29444015808,8),(ny,8),(954207800,7),(Bh,7),(Bo,7)]
abbrev jr:=[(66521915261,12),(51266911168,12),(jJ,12),(jI,12),(33294250015,11),(65514495808,11),(jx,11),(kL,11),(1039650877,11),(1056694334,10),(j9,10),(qk,10),(jz,10),(kz,10),(29451091995,10),(lj,9),(rY,9),(t7,9),(jE,9),(j8,9),(ke,9),(t1,9),(o7,9),(t0,9),(55616679987,9),(t6,9),(mi,9),(qM,9),(t8,9),(mM,9),(ky,9),(kF,9),(oc,9),(63250345600,9),(jy,9),(ml,8),(li,8),(nH,8),(ob,8),(835129393,8),(nz,8),(o5,8),(29451091968,8),(29444015808,8),(rS,8),(460064448,7),(tU,7),(qJ,7),(nv,7),(ns,7),(15270993920,7),(rJ,6),(n6,6),(o1,6),(nS,6),(357826581,6),(qO,6),(nU,6),(mb,6),(23991418902,6),(qc,6),(sk,5),(6657600,5)]
abbrev k0:=[63,oL,kK,mj,kh,jP,kd,jZ,jK,jS,jF]
abbrev k3:=[kK,kh,jP,jZ,jK]
abbrev k4:=[jP,jZ]
abbrev k6:=[63,oL,lL,mj,kh,jP,kd,jZ,jK,jS,jF]
abbrev k7:=[63,oL,lL,kK,mj,kh,jP,kd,jZ,jS,jF]
abbrev k8:=[63,oL,lL,kK,mj,kh,kd,jZ,jK,jS,jF]
abbrev k9:=[63,oL,lL,kK,mj,kh,jP,kd,jZ,jK,jS]
abbrev kA:=[oL,mj,kd,jZ,jK,jS,jF]
abbrev kD:=[oL,kK,kh,jP,jK]
abbrev kE:=[oL,lL,kh]
abbrev kG:=[kd,jZ,jS,jF]
abbrev kH:=[jP,jZ,jS,jF]
abbrev kI:=[63,lL,kh,jP,jZ,jS,jF]
abbrev kJ:=[mj,kd,jZ,jK,jS,jF]
abbrev kM:=[oL,kK,kh]
abbrev kN:=[jK]
abbrev kQ:=[jS,jF]
abbrev kR:=[63,oL,lL,kK,mj,kh,jP,kd,jZ,jK,jS,jF]
abbrev kT:=[oL,lL,kK,mj,kh,jP,kd,jZ,jK,jS,jF]
abbrev kU:=[kd,jF]
abbrev kV:=[jK,jF]
abbrev kW:=[63,lL,kK,mj,kh,jP,kd,jZ,jK,jS,jF]
abbrev kY:=[oL,kK,kh,jP]
abbrev kZ:=[oL,lL,kK,kh,jP,jK]
abbrev ka:=[oL,mj,kh,jP,kd,jK,jS]
abbrev kb:=[lL,kK,kh,jP,jZ,jK,jS]
abbrev kc:=[oL,kK,kh,jP,kd,jK,jS]
abbrev kf:=[oL,lL,kK,kh,jP,jZ,jK]
abbrev kg:=[63,oL,mj,jZ,jK,jS,jF]
abbrev km:=[63,mj,jZ,jK,jS,jF]
abbrev kn:=[oL,kK,kh,jP,jK,jS]
abbrev ko:=[oL,lL,kK,kh,jP,kd,jZ,jK,jS]
abbrev kq:=[jK,jS,jF]
abbrev kr:=[63,lL,jP,jZ,jS,jF]
abbrev kt:=[oL,kK,mj,kh,jP,kd,jK,jS]
abbrev kv:=[oL,kK,kh,jP,kd,jZ,jK,jS]
abbrev kw:=[oL,lL,kK,kh]
abbrev lI:=[kd]
abbrev lJ:=[oL,lL,kK,kh,jP,jZ,jK,jS]
abbrev lK:=[lL,kK,mj,kh]
abbrev la:=[jP,jS,jF]
abbrev lc:=[63,oL,lL,kK,mj,kh,jP,kd,jZ,jK,jF]
abbrev lf:=[jP,jZ,jS]
abbrev lh:=[kd,jK,jF]
abbrev ll:=[63,jZ,jK,jS,jF]
abbrev lp:=[jP]
abbrev lq:=[jP,jK,jS,jF]
abbrev lw:=[jP,jZ,jK,jS]
abbrev lx:=[jP,kd,jZ,jF]
abbrev ly:=[oL,lL,kK,kh,jP]
abbrev m0:=[lL,kK,kh,jP,jZ,jK]
abbrev m1:=[lL,mj,kh]
abbrev m9:=[mj,jP,kd,jK,jS]
abbrev mL:=[kd,jK]
abbrev mR:=[jP,jK]
abbrev mW:=[kK,kh]
abbrev mY:=[oL,mj,jP,kd,jK,jS]
abbrev mk:=[63,jP,jZ,jF]
abbrev mv:=[jP,jK,jS]
abbrev mw:=[jZ,jF]
abbrev my:=[oL,kK]
abbrev nG:=[jZ]
abbrev nO:=[oL,kK,mj]
abbrev nX:=[jP,kd,jS,jF]
abbrev nu:=[lL,kK,kh]
abbrev o3:=[lL]
abbrev oE:=[kK,jP,jZ,jK]
abbrev oI:=[kK]
abbrev oj:=[jP,kd,jK,jF]
abbrev ol:=[jK,jS]
abbrev om:=[mj,kh]
abbrev on:=[kd,jZ,jK,jS]
abbrev oo:=[jP,jS]
abbrev oq:=[kd,jS]
abbrev os:=[jZ,jP,jK,jF]
abbrev ot:=[oL,lL]
abbrev p6:=[oL,mj]
abbrev pA:=[jZ,jP,jF]
abbrev pB:=[jP,kd,jS]
abbrev pL:=[kK,oL,lL,kh]
abbrev pM:=[oL,kh]
abbrev pN:=[jP,jZ,jK]
abbrev pZ:=[63,lL,kK,kh]
abbrev pu:=[jS,kd,jF]
abbrev py:=[jZ,jK,jS]
abbrev qW:=[63,oL,kK,mj]
abbrev rT:=[jZ,jK]
abbrev rm:=[kh,oL,lL]
abbrev rs:=[jS]
abbrev rt:=[kh]
abbrev sl:=[mj]
abbrev wd:=[oL]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:((((((((((checkNodeS mA 270532608 138510336 255 0 0 4 [])&&(chkTr (unpackSw 0x5535945d34946df7207626236646a12632a42df1a01e22213e042246332435f3a10e411f1600220630a1) pC mA ad aT))&&(aT.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x4ce50f5505914925cd7a41ce20f25029118d2d231200661e) mB pC ah bt))&&((((bt.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x36145540331b3c98d488279a8484c25035d758549d54b14501e0cc75d6c72cb) nc mB ae aU))&&(aU.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x8281452020869a38e8568977938d8) nc nc ai bu)))&&((((bu.all (fun a=>ae.contains a))&&(checkNodeS oF 263184 4194369 511 0 0 4 []))&&(chkTr (unpackSw mS) 8785953 oF ad aQ))&&(aQ.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x4865855c15444c25037a461271174d6d064e68f3014054463c434238318c) A7 8785953 ag du)&&(du.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x808e0d411a16020d2532992df3133543903d641c46251659b5e169c763822) 23622321536 A7 ai dv))&&(dv.all (fun a=>ag.contains a))))&&(((((((chkTr (unpackSw 0x3513914517dd81a8db89e79985c4de51d5da59b49955c05b09e15d11a0190dc1cb20b2cb) oM mB ah aU)&&(chkTr (unpackSw 0x3a04614233643e231f8248e068874970b64c6ca60750c5c858b4c954a487082142) oN oM af aL))&&(aL.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x89a78e8088428d434841b30f3893c34552991892412d361b6c5757003156495) pD oN ai bv))&&((((bv.all (fun a=>af.contains a))&&(chkTr (unpackSw pQ) q8 pD ai aM))&&(aM.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x88878e81a8428d44073993c145321d2452d76c3755156) 20401095872 oN ai bv)))&&((((chkTr (unpackSw 0x6484957a160919b00330f51882468c21e0863925988a470c29e1064126ca) 40802191744 pD ai aM)&&(chkTr (unpackSw 0x50854e5824a05da7ce80a8508847908dc24f28318f2db3423833d140530445d05a09b0dd10601c15e6dd61e) 40802189350 oF ai aQ))&&(chkTr (unpackSw 0x50854e5824a05da7ce80a8508847908dc24f28318f2db3cd4014590c115d6d9) 23622320150 oF ai aQ))&&(chkTr (unpackSw 0x5525905d148d4ce50f6d171275060d64e68f24c28c0c61068648a4) ou mA ah aT)))&&((((chkTr (unpackSw 0x3cd40d0c11015595de59c49d51b4da6c774c70a60b68964885f89f) 553785408 ou ah a5)&&(a5.all (fun a=>ah.contains a)))&&(checkNodeS rG 285344768 536942656 m7 32 33 6 e5))&&(chkTr (unpackSw 0x10100440d3107136166d769565475889f7a22961972532151d42d8) rH rG ah b2))))&&(((((((b2.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x3d84534163173953540d31571180160950545575d75936cc74770a60b6896482472cb8648df89f) mb rH ad b3))&&(b3.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x4c850e5425884a05da7ca8108448827848dc1c920f24328e1902db3913c530245d0450850c115965b69d6d9) pE mb ai aR))&&((((aR.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x4c26421c24837a161519b00930f50582369721d08b39159d70b2855c67462c65446c4244) nR pE ai bw))&&(bw.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x890ca04810b00714c) md nR ai a6)))&&((((a6.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x50954a4c81068a458c29871e4120067a449818c61e3125cc) nS nR ai a6))&&(chkTr (unpackSw 0x5535d36c17057446066426832462852c11841c22033cd44d85f8df) 4526097 mA ad aT))&&(checkNodeS nd 393264 12652545 m7 nF 2210 7 e6)))&&((((ar.all (fun a=>ad.contains a))&&(checkNodeS nf 394288 12654657 kk 32 32 8 dw))&&(chkTr (unpackSw mS) nd mb ad aR))&&(chkTr (unpackSw 0x4d75175937dd81a85c89979b8de1d921d25c29b19a2de35b3993dc41a31d45e05a09b0dc11d01915e65d69d719) ng pC ad bt))))&&(((((((chkTr (unpackSw pR) ln ng ad aL)&&(aL.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x5982862c52032441811c28858c68038447817c27067456836c4601642412) 8652897 ln ad aS))&&(aS.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x5535985d36cd71275061164e68f2512902cd1921ce20f3d240d44d0c110614185f8a48df) 8788032 mA ad aT)&&(chkTr (unpackSw 0x5136ca68760970b64874c85080d78f8917ce8d2081) 4527168 ng ad aL))&&(checkNodeS nf 394288 12654657 kk jF 38177486945 8 e7))&&(ad.all (fun a=>a==jP||ar.contains a))))&&((((chkTr (unpackSw 0x55a5084a05944ce5c268a62271a65074484480c7a48827d28c62442071862921cd2c139230240e445086102) nT nf ai a7)&&(a7.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x955090d654a0544c811389f58728171940d0074871585cc) mC nT ai a8))&&(a8.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sn:X mA ad 4:=O (G (G (G lT))) J (by decide +kernel)
lemma sT:X pC ad 4:=U _ (H (G (G lT))) (Z (F (G (G lT))) sn)
lemma sU:X mB ah 4:=U _ (I (G (G lT))) (Z (G (H (G lT))) sT)
lemma r3:X nc ae 4:=U _ (H (H (G lT))) (Z (F (H (G lT))) sU)
lemma BY:X nc ai 4:=U _ (I (H (G lT))) (Z (G (F (G lT))) r3)
lemma r4:X oF ad 4:=O (H (F (G lT))) J (by decide +kernel)
lemma u9:X 8785953 ad 4:=U _ (F (F (G lT))) (Z (I (F (G lT))) r4)
lemma yb:X A7 ag 4:=U _ (G (I (G lT))) (Z (H (I (G lT))) u9)
lemma wk:X 23622321536 ai 4:=U _ (F (I (G lT))) (Z (I (I (G lT))) yb)
lemma va:X oM ah 4:=U _ (G (G (H lT))) (Z (F (H (G lT))) sU)
lemma vb:X oN af 4:=U _ (H (G (H lT))) (Z (F (G (H lT))) va)
lemma uk:X pD ai 4:=U _ (I (G (H lT))) (Z (G (H (H lT))) vb)
lemma yk:X q8 ai 4:=U _ (H (H (H lT))) (Z (F (H (H lT))) uk)
lemma BZ:X 20401095872 ai 4:=U _ (I (H (H lT))) (Z (G (H (H lT))) vb)
lemma B0:X 40802191744 ai 4:=U _ (G (F (H lT))) (Z (F (H (H lT))) uk)
lemma B1:X 40802189350 ai 4:=U _ (H (F (H lT))) (Z (I (F (G lT))) r4)
lemma B2:X 23622320150 ai 4:=U _ (F (F (H lT))) (Z (I (F (G lT))) r4)
lemma ul:X ou ah 4:=U _ (I (F (H lT))) (Z (F (G (G lT))) sn)
lemma Bp:X 553785408 ah 4:=U _ (G (I (H lT))) (Z (H (I (H lT))) ul)
lemma we:X rG ah 6:=O (F (I (H lT))) (E Bp J) (by decide +kernel)
lemma vc:X rH ah 6:=U _ (I (I (H lT))) (Z (G (G (F lT))) we)
lemma rj:X mb ad 6:=U _ (H (G (F lT))) (Z (F (G (F lT))) vc)
lemma um:X pE ai 6:=U _ (I (G (F lT))) (Z (G (H (F lT))) rj)
lemma sV:X nR ai 6:=U _ (H (H (F lT))) (Z (F (H (F lT))) um)
lemma yh:X md ai 6:=U _ (I (H (F lT))) (Z (G (F (F lT))) sV)
lemma yi:X nS ai 6:=U _ (H (F (F lT))) (Z (G (F (F lT))) sV)
lemma wf:X 4526097 ad 4:=U _ (F (F (F lT))) (Z (F (G (G lT))) sn)
lemma vd:X nd ar 7:=O (I (F (F lT))) (E (Z (G (I (F lT))) u9) (E (Z (G (I (F lT))) wf) J)) (by decide +kernel)
lemma Bs:T nf ar 8 []:=N (H (I (F lT))) (E vd J) (by decide +kernel)
lemma wg:X nd ad 6:=U _ (F (I (F lT))) (Z (G (H (F lT))) rj)
lemma sW:X ng ad 4:=U _ (I (I (F lT))) (Z (G (H (G lT))) sT)
lemma rn:X ln ad 4:=U _ (G (G (I lT))) (Z (H (G (I lT))) sW)
lemma wh:X 8652897 ad 4:=U _ (F (G (I lT))) (Z (I (G (I lT))) rn)
lemma Bq:X 8788032 ad 4:=U _ (G (H (I lT))) (Z (F (G (G lT))) sn)
lemma Br:X 4527168 ad 4:=U _ (H (H (I lT))) (Z (H (G (I lT))) sW)
lemma Bt:T nf ad 8 lp:=N (F (H (I lT))) (E wg (E rj (E wh (E wf (E Bq (E Br J)))))) (by decide +kernel)
lemma Bu:T nf ad 8 []:=B jP (I (H (I lT))) Bs Bt
lemma un:X nf ad 8:=subRefuteFrom_of_rootFree Bu
lemma uo:X nT ai 8:=U _ (G (F (I lT))) (Z (H (F (I lT))) un)
lemma B3:X mC ai 8:=U _ (F (F (I lT))) (Z (I (F (I lT))) uo)
abbrev ru:List St:=(Rt nj 2148795700 ff ai 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11).flatMap (kidsL nj 0xffffffffffffffffffffffff 0x20820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BX:(Rt nj 2148795700 ff ai 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11).all (fun s=>!isGoalW 2148795700 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BW:(ru.take 15).all (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BV:((ru.drop 15).take 11).all (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BU:((ru.drop 26).take 12).all (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BT:((ru.drop 38).take 13).all (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BS:(ru.drop 51).all (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:((((((((((chkTr (unpackSw 0x3643a146042331f3e27c68038c28857818444de51b5da59d49955c0461cc) me mB af aU)&&(chkTr (unpackSw 0x7586546956137176d62d81d4215193297256) qm me af aX))&&(aX.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x5a35e45215624a04df29d2de21b25c19a1d900230e) oO mb af aR))&&((((chkTr (unpackSw 0x81f7a30810057586546936177156d62d81d421719529325638d311) nU oO af bx)&&(bx.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x80250520468138684854b6c73cc4e365f36471341831e) nV nT af a8))&&(chkTr (unpackSw 0x5986d071275160d64e68f28c1068a4) ou mA ad aT)))&&((((checkNodeS pc 270663680 717856768 134217727 nF A8 6 e8)&&(chkTr (unpackSw 0x54a58c5c748b4c85096d071274d61164e68f2872c740d44d1061418a48df) A9 pc al b4))&&(b4.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x2ce1cd28f19121025246035f4213233a23e47636617246226a06df8e17e28a27a11420411030030845d44d3595495516) ty A9 ah dx)))&&((((dx.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x20c230e3ce7236206df6a16627648977948538157d68d82971932562151d42d8494554) pc ty ah dy))&&(dy.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x3964554173583d43138148d68977d585879369c75c65c5185d44d620a2ca1ca084144044) nh pc ad dz)))&&(((((((dz.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x49f5a35e45624e152065b34f0431c9) nh nh af bz))&&(bz.all (fun a=>ad.contains a)))&&(checkNodeS mD 2416967732 56485216258 kl jF 37053147428 9 e9))&&((((chkTr (unpackSw mE) mF mD ai dA)&&(dA.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x1c204e18100d20308f5988a471e28611240c2d21522440d0) 41886157287 mF ai dB))&&(dB.all (fun a=>ai.contains a))))&&((((checkNodeS qn 8589950976 5368745984 255 0 0 4 [])&&(checkNodeS ni 8606728192 5570072576 pF 32 34 7 fa))&&(aq.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x55e51949a59c4db5dd6e469f6207226617638468017828847c38c524c20718828c3c63813024043434450c5082002106) qo ni az aM)))&&((((aM.all (fun a=>aq.contains a))&&(checkNodeS kp pG oP m2 32 33 9 c6))&&(chkTr (unpackSw 0x56239208652481869e20c3110054a379761d18b4121065988a471e28c4e0) mr ni aq aM))&&(chkTr (unpackSw 0x3570511cb4e36457dd45314d2c75df7418d941f11328759970d8813c10d924754d6df8533950955216a1) qo mr aG a9))))&&(((((((a9.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0x55d51949a59c4db5de6e369f62072266176484b80778888a7c98cc25120d18e2901cf2d23d138e30e0c5081002) qp ni aH aM))&&(checkNodeS kp pG oP m2 32 33 9 fb))&&(chkTr (unpackSw 0x75c71961c65c50f5d058d4924d154e3a146241f3243633e00a11631220200640df2212df2a01a31e2264) nW nd aA b5))&&((((b5.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0x5455044865834c25c16dd69d61e84b80a78c8897c88c724920b3c3385301404342446006) mb nW ar bd))&&(bd.all (fun a=>aA.contains a)))&&(checkNodeS kp pG oP m2 32 33 9 fc)))&&((((chkTr (unpackSw 0x5982862c52032441811c28a47057466836c4601642106412) qq ln ad aS)&&(chkTr (unpackSw 0x2852c62032441811c27057466836c4601642) 18258067473 ln ad aS))&&(chkTr (unpackSw pR) 54774205632 nh ad bz))&&(checkNodeS kp pG oP m2 ld 2375696927012 9 fd)))&&((((ad.all (fun a=>a==jS||aH.contains a))&&(jY.all (fun r=>pu.contains r)))&&(ad.all (fun a=>a==kd||aG.contains a)))&&(ad.all (fun a=>a==jF||az.contains a)))))&&(((((((chkTr (unpackSw 0x50e55a5824a05c880d8598818c721225e2863db4030dd) kp kp ai dC)&&(dC.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x1068a459828c71e4120067a449818c61e312) nU nR ai a6))&&(chkTr (unpackSw 0x8c881a79488284e14b09d0170d174c64868c61870b6d22c919524f5d554d44f) nY oO ai bx))&&((((checkNodeS 57996217782 2148533556 55847684226 ju jF 39234185378 9 fe)&&(checkNodeS nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11 ff))&&(chkTr (unpackSw 0x4e365f1e406136249d19e01b31c5052063845918a271c2921044105d08e275c2d0144456250) nZ nj af dD))&&(dD.all (fun a=>ai.contains a))))&&((((chkKill nZ 11 14 c7)&&(c7.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x49f61f31f01f19f5606d43da0ce2428485a171541b10f2838895c976145515b2cf8c34c86603480605036893a1) oQ mr aN a9))&&(chkTr (unpackSw 0x8ce7d280f78d89085115204e08f00d1110d07546586956137166d72ce1d220f18d290251) n0 oO ah bx)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma so:X me af 4:=U _ (G (G (G lU))) (Z (F (H (G lT))) sU)
lemma By:X qm af 4:=U _ (H (G (G lU))) (Z (F (G (G lU))) so)
lemma ve:X oO af 6:=U _ (I (G (G lU))) (Z (G (H (F lT))) rj)
lemma Bz:X nU af 6:=U _ (G (H (G lU))) (Z (H (H (G lU))) ve)
lemma BA:X nV af 8:=U _ (F (H (G lU))) (Z (I (F (I lT))) uo)
lemma Bv:X ou ad 4:=U _ (I (H (G lU))) (Z (F (G (G lT))) sn)
lemma wi:X pc ad 6:=O (G (F (G lU))) (E sn (E Bv J)) (by decide +kernel)
lemma Bw:X A9 al 6:=U _ (H (F (G lU))) (Z (F (F (G lU))) wi)
lemma yc:X ty ah 6:=U _ (I (F (G lU))) (Z (G (I (G lU))) Bw)
lemma Bx:X pc ah 6:=U _ (H (I (G lU))) (Z (F (I (G lU))) yc)
lemma vf:X nh ad 6:=U _ (I (I (G lU))) (Z (G (G (H lU))) Bx)
lemma BB:X nh af 6:=U _ (H (G (H lU))) (Z (F (G (H lU))) vf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BC:X mD af 9:=O (I (G (H lU))) (E so (E By (E ve (E Bz (E BA (E BB J)))))) (by decide +kernel)
lemma vg:X mF ai 9:=U _ (G (H (H lU))) (Z (H (H (H lU))) BC)
lemma B4:X 41886157287 ai 9:=U _ (F (H (H lU))) (Z (I (H (H lU))) vg)
lemma wj:X qn ap 4:=O (G (F (H lU))) J (by decide +kernel)
lemma up:X ni aq 7:=O (H (F (H lU))) (E (Z (F (F (H lU))) wj) J) (by decide +kernel)
lemma BD:X qo az 7:=U _ (I (F (H lU))) (Z (G (I (H lU))) up)
lemma BO:T kp az 9 []:=N (H (I (H lU))) (E BD J) (by decide +kernel)
lemma vh:X mr aq 7:=U _ (F (I (H lU))) (Z (G (I (H lU))) up)
lemma yd:X qo aG 7:=U _ (I (I (H lU))) (Z (G (G (F lU))) vh)
lemma BM:T kp aG 9 jO:=N (H (I (H lU))) (E yd J) (by decide +kernel)
lemma BE:X qp aH 7:=U _ (H (G (F lU))) (Z (G (I (H lU))) up)
lemma BK:T kp aH 9 kU:=N (F (G (F lU))) (E BE J) (by decide +kernel)
lemma ye:X nW aA 7:=U _ (I (G (F lU))) (Z (G (H (F lU))) vd)
lemma BF:X mb ar 7:=U _ (H (H (F lU))) (Z (F (H (F lU))) ye)
lemma BI:T kp ar 9 jY:=N (I (H (F lU))) (E BF J) (by decide +kernel)
lemma BG:X qq ad 4:=U _ (G (F (F lU))) (Z (I (G (I lT))) rn)
lemma BH:X 18258067473 ad 4:=U _ (H (F (F lU))) (Z (I (G (I lT))) rn)
lemma yf:X 54774205632 ad 6:=U _ (F (F (F lU))) (Z (F (G (H lU))) vf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BJ:T kp ad 9 nX:=N (I (F (F lU))) (E wh (E BG (E r4 (E rn (E rj (E BH (E yf J))))))) (by decide +kernel)
lemma BL:T kp ad 9 jY:=B jP (I (H (I lT))) BI BJ
lemma BN:T kp ad 9 kU:=B jS (G (I (F lU))) BK (rootFree_reqMono (H (I (F lU))) BL)
lemma BP:T kp ad 9 jO:=B kd (F (I (F lU))) BM BN
lemma BQ:T kp ad 9 []:=B jF (I (I (F lU))) BO BP
lemma yg:X kp ad 9:=subRefuteFrom_of_rootFree BQ
lemma wl:X kp ai 9:=U _ (G (G (I lU))) (Z (H (G (I lU))) yg)
lemma BR:X nU ai 6:=U _ (F (G (I lU))) (Z (G (F (F lT))) sV)
lemma yj:X nY ai 6:=U _ (I (G (I lU))) (Z (H (H (G lU))) ve)
lemma B5:X 57996217782 ai 9:=O (G (H (I lU))) (E sV (E yh (E yi (E BR (E yj (E wk J)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uq:X nj ai 11:=O (H (H (I lU))) (E BY (E wk (E yk (E BZ (E B0 (E B1 (E B2 (E yh (E sV (E yi (E B3 (E uo (E B4 (E wl (E B5 J))))))))))))))) (expandR nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 8 (Rt nj 2148795700 ff ai 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11) BX (all_first ru (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 15 BW (all_next ru (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 15 11 BV (all_next ru (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 26 12 BU (all_next ru (Fn nj 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 38 13 BT BS)))))
lemma vi:X nZ af 11:=U _ (F (H (I lU))) (Z (I (H (I lU))) uq)
lemma L4:T jw c7 14 [63,oL,lL,kK,mj,jP,kd,jZ,jK,jS]:=killP (G (F (I lU))) (Z (H (F (I lU))) vi)
lemma yl:X oQ aN 7:=U _ (F (F (I lU))) (Z (G (G (F lU))) vh)
lemma vj:X n0 ah 6:=U _ (I (F (I lU))) (Z (H (H (G lU))) ve)
abbrev ur:List St:=(Rt mf 11026038784 fg aN kS n1 0x9638e49659a68e2 10).flatMap (kidsL mf kS n1 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B9:(Rt mf 11026038784 fg aN kS n1 0x9638e49659a68e2 10).all (fun s=>!isGoalW 11026038784 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B8:(ur.take 11).all (Fn mf 11026038784 22788177920 kS n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B7:((ur.drop 11).take 5).all (Fn mf 11026038784 22788177920 kS n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B6:(ur.drop 16).all (Fn mf 11026038784 22788177920 kS n1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:((((((((((chkTr (unpackSw 0x35a39b45d41e3193dc8e35d705a09b15e11d0190dc75d2cb) qr n0 ak b6)&&(b6.all (fun a=>ah.contains a)))&&(checkNodeS pH 2148794368 5369233408 511 0 0 3 []))&&(chkTr (unpackSw 0x4df51354758d4995c181f84888e79a8c21da21925928f19b2c335a39b3d941931c44405a09c0db11901d15969d61e) oG pH INP_ALL c8))&&((((chkTr (unpackSw 0x1a14a00246223231db4da05e7e265c35d51b08c68a38b55c0d83d75de44559d) 11995709440 oG INP_ALL b7)&&(chkTr (unpackSw 0x50854e59a4a05c27c880984f89b7898c31da20b25129d19b2c539141c31c44405a09b0dc11901d15d69971e) 20719861760 oF ai aQ))&&(checkNodeS nl 10740580352 4295532544 m7 0 0 5 []))&&(chkTr (unpackSw 0x51359381f89f20728735a3993dc41b31d45e05a09d0dc11901b15e) nm nl INP_ALL c9)))&&((((chkTr (unpackSw mT) qs pE ai bw)&&(chkTr (unpackSw 0x4977a361d18b005311) 23991418880 pD ai aM))&&(checkNodeS mf 11026038784 22788177920 kS n1 0x9638e49659a68e2 10 fg))&&(aN.all (fun a=>ak.contains a))))&&((((aN.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x4d85167d281084f89178d8ce1ce20f25029118d2d235239004608465e69c) v8 mf b8 bA))&&(bA.all (fun a=>aN.contains a)))&&(chkKill v8 10 14 b8)))&&(((((((checkNodeS mu 18087940 67108865 255 0 0 4 [])&&(chkTr (unpackSw 0x9521369439781851601819f6203237a44a21162987024168865841622e47484585ca0d42606da3c284855a05464e) nn mu ad aV))&&(aV.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x51359381f89f20728738d40d081101699719) lB nn ad bB))&&((((bB.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x49258d5d154f4d050e7918928cd84e7cf81060d7117526d064e68f3124123cf34f0061060c304318c28c2491c9) pS lB ah b9))&&(b9.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x3cd85f6d95532470c1) pT pS ah ca)))&&((((ca.all (fun a=>ah.contains a))&&(chkTr (unpackSw n2) pd pT ao bC))&&(bC.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x4565dc1447502ca8e241c59010471628a8a23134993544da39551b) oR pd ap bf)))&&((((bf.all (fun a=>ao.contains a))&&(checkNodeS md 2148533504 tz m7 0 0 5 []))&&(chkTr (unpackSw jV) pI md INP_ALL bX))&&(chkTr (unpackSw 0x18c4860187a461e3124c250324c5580c68646de3d25c6585) nS pI INP_ALL fh))))&&(((((((chkTr (unpackSw 0x82308520b51769d391) nY nS INP_ALL dE)&&(chkTr (unpackSw pU) tA nY INP_ALL dF))&&(chkTr (unpackSw 0x34d0411c74d965f7d35de76459d7233cd0c124755f6d385951b6a1) nd tA INP_ALL fj))&&(chkTr (unpackSw pV) rI nd INP_ALL dG))&&((((checkNodeS nH 19267624 679514113 jw lM 9316451 8 fk)&&(aq.all (fun a=>ah.contains a)))&&(checkNodeS oR 2228264 8421376 255 0 0 4 []))&&(chkTr (unpackSw 0x4e05215625a349f5e4) np oR af bg)))&&((((bg.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x8d08918527ce78d80f1442ca75c5d6) np np ah bg))&&(bg.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x39208651882469e20c4121065988a471e28c) tB ni aq aM)))&&((((chkTr (unpackSw 0x54f50d4925904d15ce6db69961e71e65e84980778c88a7cb8c824d21218e28f1d02d13c33813064043454420c5085005102046) 42960322560 oF ah aQ)&&(checkNodeS tC 10739646504 34368692226 jw lM 9320673 8 fl))&&(chkTr (unpackSw 0x4df5205625a14a35e47e381f1c720728734d38d40d041081101659699719) n3 tC aq dH))&&(dH.all (fun a=>aq.contains a)))))&&(((((((checkNodeS j1 pJ oS kS mG 562714977 10 fm)&&(chkTr (unpackSw 0x4ca50459c4a25d07c78018998cd1cb20525c29d1992d135138641e04511b65d) oT j1 az cb))&&(cb.all (fun a=>aq.contains a)))&&(chkKill oT 10 14 az))&&((((chkTr (unpackSw 0x88e78881a8428d430b39d3c54571da29d18921b2432d561b6c1753003156495) qt oN ai bv)&&(checkNodeS qu 2147500032 22548656128 4095 32 32 5 fn))&&(chkTr (unpackSw 0x4ce7d264d1cf05035149179861119501631750f80c68f08a38b5928a471828c1224245d28de15c55085c6d0) 51552390144 qu ah cc))&&(cc.all (fun a=>ai.contains a))))&&((((checkNodeS qv 2147483680 34930165890 4095 32 32 5 fo)&&(chkTr (unpackSw 0x8cd7d280e78f8918501530580940151170d674f64d69260e7116d02c71c72075d54d344e34f38d) 35442268224 qv ah cd))&&(cd.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x4cd7d264f1d10507986151970165188246a42230a239288c70c10a8de15c85c) 36516276352 qu ah cc)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ym:X qr ak 6:=U _ (G (G (G lV))) (Z (H (G (G lV))) vj)
lemma wm:X pH INP_ALL 3:=O (F (G (G lV))) J (by decide +kernel)
lemma sX:X oG INP_ALL 3:=U _ (I (G (G lV))) (Y 488 wm)
lemma Ca:X 11995709440 INP_ALL 3:=U _ (G (H (G lV))) (Y 248 sX)
lemma Cb:X 20719861760 ai 4:=U _ (H (H (G lV))) (Z (I (F (G lT))) r4)
lemma r5:X nl INP_ALL 5:=O (F (H (G lV))) J (by decide +kernel)
lemma yn:X nm INP_ALL 5:=U _ (I (H (G lV))) (Y 940 r5)
lemma Cc:X qs ai 6:=U _ (G (F (G lV))) (Z (F (H (F lT))) um)
lemma Cd:X 23991418880 ai 4:=U _ (H (F (G lV))) (Z (F (H (H lT))) uk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk:X mf aN 10:=O (F (F (G lV))) (E yl (E (Z (I (F (G lV))) ym) (E (Y 3951 sX) (E (Y 3951 Ca) (E (Z (G (I (G lV))) uk) (E (Z (G (I (G lV))) Cb) (E (Y 3951 yn) (E (Z (G (I (G lV))) um) (E (Z (G (I (G lV))) Cc) (E (Z (G (I (G lV))) Cd) J)))))))))) (expandR mf 11026038784 22788177920 kS n1 7 (Rt mf 11026038784 fg aN kS n1 0x9638e49659a68e2 10) B9 (all_first ur (Fn mf 11026038784 22788177920 kS n1 9) 11 B8 (all_next ur (Fn mf 11026038784 22788177920 kS n1 9) 11 5 B7 B6)))
lemma Ce:X v8 b8 10:=U _ (H (I (G lV))) (Z (F (I (G lV))) vk)
lemma L5:T jw b8 14 [63,oL,lL,kK,kh,jP,kd,jZ,jK,jS]:=killP (I (I (G lV))) Ce
lemma r6:X mu ae 4:=O (G (G (H lV))) J (by decide +kernel)
lemma sY:X nn ad 4:=U _ (H (G (H lV))) (Z (F (G (H lV))) r6)
lemma sZ:X lB ad 4:=U _ (I (G (H lV))) (Z (G (H (H lV))) sY)
lemma vl:X pS ah 4:=U _ (H (H (H lV))) (Z (F (H (H lV))) sZ)
lemma vm:X pT ah 4:=U _ (I (H (H lV))) (Z (G (F (H lV))) vl)
lemma s3:X pd ao 4:=U _ (H (F (H lV))) (Z (F (F (H lV))) vm)
lemma yo:X oR ap 4:=U _ (I (F (H lV))) (Z (G (I (H lV))) s3)
lemma qb:X md INP_ALL 5:=O (H (I (H lV))) J (by decide +kernel)
lemma sp:X pI INP_ALL 5:=U _ (F (I (H lV))) (Y 1450 qb)
lemma vn:X nS INP_ALL 5:=U _ (I (I (H lV))) (Y 490 sp)
lemma vo:X nY INP_ALL 5:=U _ (G (G (F lV))) (Y 2467 vn)
lemma vp:X tA INP_ALL 5:=U _ (H (G (F lV))) (Y 3235 vo)
lemma wn:X nd INP_ALL 5:=U _ (F (G (F lV))) (Y 3237 vp)
lemma vq:X rI INP_ALL 5:=U _ (I (G (F lV))) (Y 3149 wn)
lemma wo:X nH aq 8:=O (G (H (F lV))) (E (Z (F (F (H lU))) yo) (E (Z (H (H (F lV))) vc) (E (Y 3579 vq) (E (Z (H (H (F lV))) ul) J)))) (by decide +kernel)
lemma sq:X oR ad 4:=O (F (H (F lV))) J (by decide +kernel)
lemma yp:X np af 4:=U _ (I (H (F lV))) (Z (G (F (F lV))) sq)
lemma yq:X np ah 4:=U _ (H (F (F lV))) (Z (F (F (F lV))) yp)
lemma yu:X tB aq 7:=U _ (I (F (F lV))) (Z (G (I (H lU))) up)
lemma yr:X 42960322560 ah 4:=U _ (G (I (F lV))) (Z (I (F (G lT))) r4)
lemma Cf:X tC aq 8:=O (H (I (F lV))) (E (Z (H (H (F lV))) vj) (E (Z (H (H (F lV))) yq) (E (Z (F (F (H lU))) yo) (E (Z (H (H (F lV))) yr) J)))) (by decide +kernel)
lemma Cg:X n3 aq 8:=U _ (F (I (F lV))) (Z (I (I (F lV))) Cf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wp:X j1 aq 10:=O (G (G (I lV))) (E wo (E (Z (H (H (F lV))) ul) (E (Z (H (H (F lV))) yq) (E yu (E Cg J))))) (by decide +kernel)
lemma Ch:X oT az 10:=U _ (H (G (I lV))) (Z (F (G (I lV))) wp)
lemma L6:T jw az 14 [63,oL,lL,mj,kh,jP,kd,jZ,jK,jS]:=killP (I (G (I lV))) Ch
lemma Ci:X qt ai 4:=U _ (G (H (I lV))) (Z (G (H (H lT))) vb)
lemma yv:X qu ai 5:=O (H (H (I lV))) (E Ci J) (by decide +kernel)
lemma Cm:X 51552390144 ah 5:=U _ (F (H (I lV))) (Z (I (H (I lV))) yv)
lemma yw:X qv af 5:=O (G (F (I lV))) (E so J) (by decide +kernel)
lemma Cn:X 35442268224 ah 5:=U _ (H (F (I lV))) (Z (F (F (I lV))) yw)
lemma Co:X 36516276352 ah 5:=U _ (I (F (I lV))) (Z (I (H (I lV))) yv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:((((((((((chkTr (unpackSw pV) 818085888 ou ah a5)&&(chkTr (unpackSw 0x3cd0c155f8536d924739208652481869e20c3110054a379761d18b5a34e0) oU qn ay ce))&&(ce.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x3187a418c61e4920064173953543d6) oU oU ao bD))&&((((bD.all (fun a=>ay.contains a))&&(checkNodeS pe Ba 549523456 m7 nF 2210 7 fp))&&(aA.all (fun a=>ah.contains a)))&&(aA.all (fun a=>ao.contains a))))&&((((checkNodeS pf Ba 583610368 q9 32 32 8 fq)&&(chkTr (unpackSw 0x4d77dd6631cb04535149679c62218a00431051682269c20a0843908de85c) 62292467712 pf aA bh))&&(bh.all (fun a=>aA.contains a)))&&(chkTr (unpackSw 0x4e37dd6571cb0453514a279c61618a00431051d8176a320b08539159c89672228a1044105e48de55c85c) 61218459648 pf aA bh)))&&((((chkTr (unpackSw 0x4c77d365f1d904134d48a79662219c0043105098096895a289c70a2961044105cc8cc74c) 46171077312 pf aA bh)&&(chkTr (unpackSw 0x4df7d36471d904134d4a279660a19c00431052281668a21c0843905a370b5e474c) 61203521088 pf aA bh))&&(chkTr (unpackSw 0x75c61c65c50f5d05914924cd54e44e31008914a10b00c0470c82c818a8e27a27e2) nN nd aA b5))&&(chkTr (unpackSw 0x84a80978788b7c88cc) 10918464 nW aA bd)))&&(((((((checkNodeS tD 10739910144 52626569408 jN ms 0x238e28a28a5965 11 fr)&&(chkKill tD 11 14 aA))&&(chkTr (unpackSw 0x4da51b55d59c4995de7c880984b88a7878cc3d10c5) m3 j1 aI cb))&&(chkTr (unpackSw 0x7d28867a480c8588de34d40131e3873d34591c728318c2552db6537046186956d67560410060d71574d6498) qw m3 bE dI))&&((((dI.all (fun a=>aI.contains a))&&(chkTr (unpackSw 0x4808900714c10b0ca) mH qw bF bG))&&(bG.all (fun a=>bE.contains a)))&&(chkTr (unpackSw 0x8582351720b69139d6d064e0067a449818c61231e) le mH cf bG)))&&((((bG.all (fun a=>bF.contains a))&&(chkKill le 10 14 cf))&&(chkTr (unpackSw 0x7642e441059610472229c88a6ca26261f19f6601e06a1221) np pd ao bf))&&(checkNodeS nq 8858501176 52210794496 jw nF 2275 8 fs)))&&((((aE.all (fun a=>ao.contains a))&&(chkTr (unpackSw ov) lC nq an aY))&&(aY.all (fun a=>aE.contains a)))&&(checkNodeS kx pK oV ju 32 32 9 da))))&&(((((((chkTr (unpackSw 0x39144b41735d3e330581d8c88947da85a7826857477136596c26015175c94c555348320b1c72471860850c1) n4 nq aF aY)&&(chkTr (unpackSw 0x50a4a259c4d05c468b62365174584a80978988b7cf8c32071cd2c138d442081) lC n4 ar bi))&&(bi.all (fun a=>aF.contains a)))&&(chkTr (unpackSw pQ) pI pE ai bw))&&((((chkTr (unpackSw 0x18348901b7a161530f1c24c205a21b5032445440dc2c65c615e28558511d) ra oG INP_ALL b7)&&(checkNodeS mg 2165571840 5469896896 kk jF 39251490913 8 ft))&&(chkTr (unpackSw 0x4e165f1e30643624957a161519701831650982369720b08c38a70b11e41c5cc74c44454a6ca) mC mg af cg))&&(cg.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw lN) lD mC aj ch)&&(ch.all (fun a=>af.contains a)))&&(checkNodeS kx pK oV ju 32 32 9 ci))&&(aH.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x55550948f5a14db5c36e168b61172366374584f80778d88d7d18c124919028f1d02c43cf30e4420c3002102) lC n4 aC bi)&&(checkNodeS n5 v9 5368745984 m7 0 0 4 []))&&(chkTr (unpackSw pW) Bb n5 ad cj))&&(cj.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x35a39945e41d31b3dc81f51305a09b15e11d0190dc699207) 14180155392 n5 ad cj)&&(checkNodeS lC 8610136064 5570072576 jw nD 141474 7 fu))&&(chkTr (unpackSw 0x75b44f1432c95d58e1) qc rI INP_ALL dJ))&&(chkTr (unpackSw 0xd60953110174857a361d18b158054) rJ qc INP_ALL bY))&&((((chkTr (unpackSw 0x3e10d554f8436db24938352132301749178561d18b4055a34641585e43600544e0) n6 qc INP_ALL bY)&&(checkNodeS lD 8861532160 tE kk nF A8 7 fv))&&(chkTr (unpackSw 0x4561537572d48d541c11929a89b0cd24e84f1827837c9) mI pd ad bf))&&(chkTr (unpackSw tF) rK mI ad aO)))&&((((aO.all (fun a=>ad.contains a))&&(checkNodeS kx pK oV ju lM 9586785 9 fw))&&(ad.all (fun a=>a==jK||aC.contains a)))&&(lw.all (fun r=>[jK,jP,jZ,jS].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cj:X 818085888 ah 4:=U _ (G (G (G lW))) (Z (H (I (H lT))) ul)
lemma wq:X oU ay 4:=U _ (H (G (G lW))) (Z (F (G (G lW))) wj)
lemma Ck:X oU ao 4:=U _ (I (G (G lW))) (Z (G (H (G lW))) wq)
lemma Cl:X pe aA 7:=O (H (H (G lW))) (E (Z (F (H (G lW))) Cj) (E (Z (I (H (G lW))) Ck) J)) (by decide +kernel)
lemma vr:X pf aA 8:=O (G (F (G lW))) (E Cl J) (by decide +kernel)
lemma Cp:X 62292467712 aA 8:=U _ (H (F (G lW))) (Z (F (F (G lW))) vr)
lemma Cq:X 61218459648 aA 8:=U _ (I (F (G lW))) (Z (F (F (G lW))) vr)
lemma Cr:X 46171077312 aA 8:=U _ (G (I (G lW))) (Z (F (F (G lW))) vr)
lemma Cs:X 61203521088 aA 8:=U _ (H (I (G lW))) (Z (F (F (G lW))) vr)
lemma Ct:X nN aA 7:=U _ (F (I (G lW))) (Z (G (H (F lU))) vd)
lemma Cu:X 10918464 aA 7:=U _ (I (I (G lW))) (Z (F (H (F lU))) ye)
lemma Cv:X tD aA 11:=O (G (G (H lW))) (E (Z (F (H (G lW))) Cm) (E (Z (F (H (G lW))) Cn) (E (Z (F (H (G lW))) Co) (E Cp (E Cq (E Cr (E Cs (E Ct (E Cu J))))))))) (by decide +kernel)
lemma L7:T jw aA 14 [63,oL,kK,mj,kh,jP,kd,jZ,jK,jS]:=killP (H (G (H lW))) Cv
lemma yx:X m3 aI 10:=U _ (F (G (H lW))) (Z (F (G (I lV))) wp)
lemma yy:X qw bE 10:=U _ (I (G (H lW))) (Z (G (H (H lW))) yx)
lemma wr:X mH bF 10:=U _ (H (H (H lW))) (Z (F (H (H lW))) yy)
lemma Cw:X le cf 10:=U _ (I (H (H lW))) (Z (G (F (H lW))) wr)
lemma L8:T jw cf 14 [63,lL,kK,mj,kh,jP,kd,jZ,jK,jS]:=killP (H (F (H lW))) Cw
lemma Cx:X np ao 4:=U _ (F (F (H lW))) (Z (G (I (H lV))) s3)
lemma ut:X nq aE 8:=O (I (F (H lW))) (E (Z (G (I (H lW))) Cx) (E (Z (G (I (H lW))) s3) J)) (by decide +kernel)
lemma Cy:X lC an 8:=U _ (H (I (H lW))) (Z (F (I (H lW))) ut)
lemma CH:T kx an 9 []:=N (I (I (H lW))) (E Cy J) (by decide +kernel)
lemma vs:X n4 aF 8:=U _ (G (G (F lW))) (Z (F (I (H lW))) ut)
lemma Cz:X lC ar 8:=U _ (H (G (F lW))) (Z (F (G (F lW))) vs)
lemma CF:T kx ar 9 nG:=N (I (I (H lW))) (E Cz J) (by decide +kernel)
lemma yz:X pI ai 6:=U _ (I (G (F lW))) (Z (F (H (F lT))) um)
lemma yA:X ra INP_ALL 3:=U _ (G (H (F lW))) (Y 248 sX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yB:X mg ai 8:=O (H (H (F lW))) (E yz (E um (E uk (E (Y 3967 sX) (E yk (E (Y 3967 yA) J)))))) (by decide +kernel)
lemma vt:X mC af 8:=U _ (F (H (F lW))) (Z (I (H (F lW))) yB)
lemma wt:X lD aj 8:=U _ (G (F (F lW))) (Z (H (F (F lW))) vt)
lemma CD:T kx aH 9 k4:=N (F (F (F lW))) (E (Z (I (F (F lW))) wt) J) (by decide +kernel)
lemma CA:X lC aC 8:=U _ (G (I (F lW))) (Z (F (G (F lW))) vs)
lemma CB:T kx aC 9 lf:=N (I (I (H lW))) (E CA J) (by decide +kernel)
lemma s4:X n5 ad 4:=O (H (I (F lW))) J (by decide +kernel)
lemma yC:X Bb ad 4:=U _ (F (I (F lW))) (Z (I (I (F lW))) s4)
lemma yD:X 14180155392 ad 4:=U _ (G (G (I lW))) (Z (I (I (F lW))) s4)
lemma vu:X lC ad 7:=O (H (G (I lW))) (E s4 (E yC (E yD J))) (by decide +kernel)
lemma s5:X qc INP_ALL 5:=U _ (F (G (I lW))) (Y 2645 vq)
lemma r7:X rJ INP_ALL 5:=U _ (I (G (I lW))) (Y 853 s5)
lemma ro:X n6 INP_ALL 5:=U _ (G (H (I lW))) (Y 853 s5)
lemma ss:X lD ad 7:=O (H (H (I lW))) (E (Y 4087 r7) (E (Y 4087 ro) J)) (by decide +kernel)
lemma sr:X mI ad 4:=U _ (F (H (I lW))) (Z (G (I (H lV))) s3)
lemma wu:X rK ad 4:=U _ (I (H (I lW))) (Z (G (F (I lW))) sr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CC:T kx ad 9 lw:=N (H (F (I lW))) (E vu (E ss (E sr (E wu J)))) (by decide +kernel)
lemma CE:T kx ad 9 lf:=B jK (F (F (I lW))) CB (rootFree_reqMono (I (F (I lW))) CC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:((((((((((lf.all (fun r=>[jS,jP,jZ].contains r))&&(ad.all (fun a=>a==jZ||an.contains a)))&&(chkTr (unpackSw 0x5445815c24854c350671975a65b2442852c31811c620240d44e34f10189f8e07e1) tG kx ag dK))&&(dK.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x3423834454063013c47c28038c68857818445d714575d2cb) m8 pT ag bC)&&(chkTr (unpackSw 0x180540960d511315718c20a28c31239041249759861e69c71e7a48228a4) rb m8 ad aP))&&(aP.all (fun a=>ag.contains a)))&&(checkNodeS ow 2490408 8425473 m7 nF A8 6 fx)))&&((((chkTr (unpackSw 0x4e351f5625a44a05e17e48248a47a41c52012442861822c335138d41231204608610600665d69971e61e) lg ow af dL)&&(dL.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x7d989a79c81b85d8de34d40d3101c728718a65c7190411010044d3593496) nI lg ak aZ))&&(aZ.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x70374960f6e16552852c51912631d72034014413df3531060e40588a47d6598) Bc nI ae dM)&&(dM.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x8620c69e392824518) qd Bc ao dN))&&(dN.all (fun a=>ae.contains a))))&&(((((((chkTr (unpackSw 0x850c520b24b3913d14994da51d55b59c5de69c6dd823863) mJ m8 ag aP)&&(chkTr (unpackSw 0x11d01c0d909b05a15e3107a218a496) mJ mJ ak aO))&&(aO.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x6c17446836426067053cd44d0c61412472c75535d385f8df) 822083633 mJ ag ck))&&((((ck.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0xc33cf6db861249555) pg mJ ag aO))&&(chkTr (unpackSw 0x4c25045435854865c18227a420a18c35a39c3db41d31e459) mu oR ag bg))&&(chkTr (unpackSw 0x1004d08f0ce11115218e1d020f24d2912d24964d662265f6a16e07237647a07e2) lE mu ah bH)))&&((((bH.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x39945e41d35a3db31c81c8de89d7da85979b5135532072470810c1) rc lE ak bj))&&(bj.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x6977557186136546d65185d73854434063013423c408614520b2cb8238e3) ph rc ad bI)))&&((((bI.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x4855815c65444c25037a361d31118b) ph ph ag bk))&&(bk.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x10628c41259871e8a4) q4 m8 ag aP))))&&(((((((chkTr (unpackSw 0x7a135a41d31b3993dc45e1d42971952132562d80541170130950d6158495) nm lg af aZ)&&(chkTr (unpackSw 0x7907d284f80d88e8d10040460c310618a1cc24928c4964d855559860f6516cd69071274e) mh nm ah cl))&&(cl.all (fun a=>af.contains a)))&&(chkTr (unpackSw pW) pj mh ah cm))&&((((cm.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x3c444640330138534255c5de59b49951d4da2898a1) qe pj ag bJ))&&(bJ.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x1038a128940f4da49959b5de51d55c) qf qe ag dO)))&&((((dO.all (fun a=>ag.contains a))&&(checkNodeS pk 286523444 616562689 kk lz 0x8618e38e38e3 8 fy))&&(chkTr (unpackSw tH) 971243577 pk ag cn))&&(cn.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x7d48158d8897793856) m4 nq aE aY)&&(chkTr (unpackSw tI) lF lE ah bj))&&(chkTr (unpackSw 0x4643603e13a231f4236db2490c3555) lF lF af bK))&&(bK.all (fun a=>ah.contains a)))))&&(((((((chkTr (unpackSw 0x170540950d61131581931d42152562972d831149761d7a3) oH m8 ad aP)&&(chkTr (unpackSw 0x5a35e45225614a04df20a18869c61a08400239030e) n7 oH af bL))&&(bL.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8a17a140f30f28918971b61b103003595495) qx n7 af co))&&((((co.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x3110054977a361d18b) 30064885760 qn ap ce))&&(checkNodeS mK 10737436416 21474943104 jw mG 596523233 8 fz))&&(au.all (fun a=>af.contains a))))&&((((au.all (fun a=>ap.contains a))&&(chkTr (unpackSw 0x5184988247a41c22062442851832c139231208100669e61e) tJ mK au bl))&&(bl.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x3c145341f31938735915612201c08a05c5625d75a349d50b4df6ca74b72161b6896472df2a02088e37a0820) n3 tJ aE dP)))&&((((dP.all (fun a=>au.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma CG:T kx ad 9 k4:=B jS (G (I (F lU))) CD (rootFree_reqMono (G (G (G lO))) CE)
lemma CI:T kx ad 9 nG:=B jP (I (H (I lT))) CF CG
lemma CJ:T kx ad 9 []:=B jZ (H (G (G lO))) CH CI
lemma yE:X kx ad 9:=subRefuteFrom_of_rootFree CJ
lemma wB:X tG ag 9:=U _ (F (G (G lO))) (Z (I (G (G lO))) yE)
lemma rp:X m8 ag 4:=U _ (G (H (G lO))) (Z (F (F (H lV))) vm)
lemma uu:X rb ad 4:=U _ (H (H (G lO))) (Z (F (H (G lO))) rp)
lemma s6:X ow ad 6:=O (I (H (G lO))) (E sq (E uu J)) (by decide +kernel)
lemma rq:X lg af 6:=U _ (G (F (G lO))) (Z (H (F (G lO))) s6)
lemma yF:X nI ak 6:=U _ (F (F (G lO))) (Z (I (F (G lO))) rq)
lemma yG:X Bc ae 6:=U _ (G (I (G lO))) (Z (H (I (G lO))) yF)
lemma CN:X qd ao 6:=U _ (F (I (G lO))) (Z (I (I (G lO))) yG)
lemma s7:X mJ ag 4:=U _ (G (G (H lO))) (Z (F (H (G lO))) rp)
lemma yH:X mJ ak 4:=U _ (H (G (H lO))) (Z (F (G (H lO))) s7)
lemma CK:X 822083633 ag 4:=U _ (I (G (H lO))) (Z (G (H (H lO))) yH)
lemma yK:X pg ag 4:=U _ (H (H (H lO))) (Z (F (G (H lO))) s7)
lemma wv:X mu ag 4:=U _ (F (H (H lO))) (Z (G (F (F lV))) sq)
lemma su:X lE ah 4:=U _ (I (H (H lO))) (Z (G (F (H lO))) wv)
lemma uv:X rc ak 4:=U _ (H (F (H lO))) (Z (F (F (H lO))) su)
lemma ww:X ph ad 4:=U _ (I (F (H lO))) (Z (G (I (H lO))) uv)
lemma yL:X ph ag 4:=U _ (H (I (H lO))) (Z (F (I (H lO))) ww)
lemma CL:X q4 ag 4:=U _ (I (I (H lO))) (Z (F (H (G lO))) rp)
lemma wx:X nm af 6:=U _ (G (G (F lO))) (Z (I (F (G lO))) rq)
lemma yI:X mh ah 6:=U _ (H (G (F lO))) (Z (F (G (F lO))) wx)
lemma wy:X pj ah 6:=U _ (I (G (F lO))) (Z (G (H (F lO))) yI)
lemma yJ:X qe ag 6:=U _ (H (H (F lO))) (Z (F (H (F lO))) wy)
lemma yM:X qf ag 6:=U _ (I (H (F lO))) (Z (G (F (F lO))) yJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uw:X pk ag 8:=O (H (F (F lO))) (E CK (E yK (E yL (E wv (E CL (E rp (E yJ (E yM J)))))))) (by decide +kernel)
lemma wC:X 971243577 ag 8:=U _ (F (F (F lO))) (Z (I (F (F lO))) uw)
lemma CO:X m4 aE 8:=U _ (G (I (F lO))) (Z (F (I (H lW))) ut)
lemma ux:X lF ah 4:=U _ (H (I (F lO))) (Z (F (F (H lO))) su)
lemma sw:X lF af 4:=U _ (F (I (F lO))) (Z (I (I (F lO))) ux)
lemma rr:X oH ad 4:=U _ (G (G (I lO))) (Z (F (H (G lO))) rp)
lemma sv:X n7 af 4:=U _ (H (G (I lO))) (Z (F (G (I lO))) rr)
lemma vv:X qx af 4:=U _ (I (G (I lO))) (Z (G (H (I lO))) sv)
lemma wz:X 30064885760 ap 4:=U _ (H (H (I lO))) (Z (F (G (G lW))) wj)
lemma vw:X mK au 8:=O (F (H (I lO))) (E (Z (I (H (I lO))) rq) (E (Z (I (H (I lO))) sw) (E (Z (I (H (I lO))) vv) (E (Z (I (H (I lO))) sv) (E (Z (G (F (I lO))) wz) J))))) (by decide +kernel)
lemma CM:X tJ au 8:=U _ (H (F (I lO))) (Z (F (F (I lO))) vw)
lemma CP:X n3 aE 8:=U _ (I (F (I lO))) (Z (G (I (I lO))) CM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:((((((((((checkNodeS qy 8877637688 53297123329 js jF 37086709862 11 fA)&&(aE.all (fun a=>ag.contains a)))&&(chkKill qy 11 14 aE))&&(checkNodeS jE lG lH ju 32 33 9 c6))&&((((chkTr (unpackSw 0x19848600c7a461e3121d44c22155032565442d75c514b8e375d451) 46182170667 n4 aC bi)&&(checkNodeS jE lG lH ju 32 32 9 fB))&&(chkTr (unpackSw 0x4da5de41010428a59c7168a249951b) mr mr aI a9))&&(chkTr (unpackSw 0x5a45df5235604a14e228c2c720724889e8d981d85a79b7dc71274d6916ce60f6501061410810c2) qz mr az a5)))&&((((a5.all (fun a=>aI.contains a))&&(checkNodeS jE lG lH ju 32 33 9 db))&&(checkNodeS lB 10739777536 1074266112 255 0 0 4 []))&&(chkTr (unpackSw 0x4db7c36551e104934f49978118180920359e8867182a410c4125dc8c47562e214a45055c) pg lB ae bd)))&&((((bd.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x8620c69839e81252461331379310428a71641c8905a27644586e23d66543547d4) rb pg ao bk))&&(bk.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5815c55035444864c22992dd21b25c19e1da89f8df7067416836c460564210114140d44d) 35987128353 ln ag aS)))&&(((((((chkTr (unpackSw 0x3413824464033053c47d38148d88957978564d75130450816596997191c7207287) qq mB ag aU)&&(chkTr (unpackSw nE) 698613801 qf ag bJ))&&(bJ.all (fun a=>ag.contains a)))&&(checkNodeS qA 8609071144 36112957441 jw mG 562968803 8 fC))&&((((chkTr (unpackSw 0x4865855c15444c25037a461271174d6d064e68f18c) n3 qA ar cp)&&(cp.all (fun a=>aE.contains a)))&&(checkNodeS jE lG lH ju 32 32 9 dQ))&&(chkTr (unpackSw 0x3d34564173183953540c714a10b00c0890485585d36cc74770b60a68964885f8df) nN nd INP_ALL dG)))&&((((chkTr (unpackSw 0x5e42e440d59f10171929388756226248719f4e01e0521221) nW nN INP_ALL bZ)&&(chkTr (unpackSw 0x59449471a61a2622a02e41a31df22140e30e0e211f1640200630a1) n0 nN INP_ALL bZ))&&(chkTr (unpackSw 0x5982922d120f25018d1ce8a471175268f6d060d64e11215108f0d000d04e) 35442266112 ln ad aS))&&(checkNodeS jE lG lH ju ld 2513169430754 9 fD)))&&((((lh.all (fun r=>[jF,kd,jK].contains r))&&(mL.all (fun r=>[jK,kd].contains r)))&&(chkTr (unpackSw 0x4de51854658c4925e47dd80c84588b7918cb1db20b24318f35a39e3c241b31a45d05c08610601c65969d71e) mi jE ao a4))&&(a4.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x44f1432c95d575b8e130f00318949561b7a1) mM mi ae cq)&&(cq.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x8b82350521769139d0ca54a6d00484c864e11758b00748760d14c5cc752) ky mM aj cq))&&(cq.all (fun a=>ae.contains a)))&&((((checkNodeS ks qB qC js nF 2144 10 fE)&&(aI.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x3117a318b61d49700544f8e12c975b5d5143) 30534647808 tB aq dR))&&(dR.all (fun a=>aq.contains a))))&&((((checkNodeS lD 8861532160 tE kk 32 32 8 fF)&&(checkNodeS ks qB qC js 32 33 10 ci))&&(chkTr (unpackSw lm) ky jE ae a4))&&(checkNodeS ks qB qC js 32 32 10 dS)))&&((((aJ.all (fun a=>ae.contains a))&&(chkTr (unpackSw mU) nr mC af ch))&&(chkTr (unpackSw 0x8d189084e7d278f80d15010e0d205100d08f45d41c3da35e31b3992d72962541d81952135d6594) rL nr ah bM))&&(bM.all (fun a=>af.contains a)))))&&(((((((chkTr (unpackSw 0x3d841e30c3863640d314c11900708705f59c48a50a4e260b68b6631891e17a1) m5 rL ao cr)&&(cr.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x5de15e76441059c11672228a8845620dc49901961f4da05a66051b09b6a1) qD m5 ao dT))&&(dT.all (fun a=>ao.contains a)))&&((((checkNodeS tK 8861665024 56585455616 js nF A8 10 fG)&&(chkTr (unpackSw mV) ks tK ai dU))&&(dU.all (fun a=>ao.contains a)))&&(a1.all (fun a=>ai.contains a))))&&((((checkNodeS pX 2490408 8957955 kk 32 32 7 fH)&&(chkTr (unpackSw 0x4e351f5625a44a05e17cb80784a88c7888c91c52012442861822c335138d41231204108610100665d69971e61e) ns pX af dV))&&(dV.all (fun a=>ad.contains a)))&&(checkNodeS kF oW oX kl 32 32 8 fI)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yN:X qy aE 11:=O (G (G (G lX))) (E (Z (G (I (H lW))) s3) (E (Z (H (G (G lX))) wB) (E (Z (G (I (H lW))) CN) (E (Z (H (G (G lX))) wC) (E CO (E CP J)))))) (by decide +kernel)
lemma L9:T jw aE 14 [oL,lL,kK,mj,kh,jP,kd,jZ,jK,jS]:=killP (F (G (G lX))) yN
lemma CZ:T jE aG 9 []:=N (I (G (G lX))) (E yd J) (by decide +kernel)
lemma CQ:X 46182170667 aC 8:=U _ (G (H (G lX))) (Z (F (G (F lW))) vs)
lemma CX:T jE aC 9 lI:=N (H (H (G lX))) (E CQ J) (by decide +kernel)
lemma yO:X mr aI 7:=U _ (F (H (G lX))) (Z (G (G (F lU))) vh)
lemma yP:X qz az 7:=U _ (I (H (G lX))) (Z (G (F (G lX))) yO)
lemma CV:T jE az 9 mL:=N (H (F (G lX))) (E yP J) (by decide +kernel)
lemma yQ:X lB ai 4:=O (F (F (G lX))) J (by decide +kernel)
lemma yR:X pg ae 4:=U _ (I (F (G lX))) (Z (G (I (G lX))) yQ)
lemma yS:X rb ao 4:=U _ (H (I (G lX))) (Z (F (I (G lX))) yR)
lemma CR:X 35987128353 ag 4:=U _ (I (I (G lX))) (Z (I (G (I lT))) rn)
lemma yT:X qq ag 4:=U _ (G (G (H lX))) (Z (F (H (G lT))) sU)
lemma CS:X 698613801 ag 6:=U _ (H (G (H lX))) (Z (F (G (H lX))) yM)
lemma yU:X qA aE 8:=O (I (G (H lX))) (E (Z (G (I (H lW))) yS) (E (Z (H (G (G lX))) CR) (E (Z (H (G (G lX))) yT) (E (Z (H (G (G lX))) yb) (E (Z (H (G (G lX))) CS) J))))) (by decide +kernel)
lemma yV:X n3 ar 8:=U _ (G (H (H lX))) (Z (H (H (H lX))) yU)
lemma CT:T jE ar 9 lh:=N (F (H (H lX))) (E yV J) (by decide +kernel)
lemma rk:X nN INP_ALL 5:=U _ (I (H (H lX))) (Y 3149 wn)
lemma r8:X nW INP_ALL 5:=U _ (G (F (H lX))) (Y 3598 rk)
lemma r9:X n0 INP_ALL 5:=U _ (H (F (H lX))) (Y 3598 rk)
lemma wD:X 35442266112 ad 4:=U _ (F (F (H lX))) (Z (I (G (I lT))) rn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CU:T jE ad 9 oj:=N (I (F (H lX))) (E s6 (E (Y 4087 r8) (E (Y 4087 r9) (E u9 (E sZ (E uu (E wD J))))))) (by decide +kernel)
lemma CW:T jE ad 9 lh:=B jP (I (H (I lT))) CT CU
lemma CY:T jE ad 9 mL:=B jF (I (I (F lU))) CV (rootFree_reqMono (G (I (H lX))) CW)
lemma C0:T jE ad 9 lI:=B jK (F (F (I lW))) CX (rootFree_reqMono (H (I (H lX))) CY)
lemma C1:T jE ad 9 []:=B kd (F (I (F lU))) CZ C0
lemma uy:X jE ad 9:=subRefuteFrom_of_rootFree C1
lemma yW:X mi ao 9:=U _ (F (I (H lX))) (Z (I (I (H lX))) uy)
lemma yX:X mM ae 9:=U _ (G (G (F lX))) (Z (H (G (F lX))) yW)
lemma wE:X ky aj 9:=U _ (F (G (F lX))) (Z (I (G (F lX))) yX)
lemma wF:X ks aj 10:=O (G (H (F lX))) (E wE (E wt J)) (by decide +kernel)
lemma Dt:T ks aI 10 []:=rootFree_of_subRefuteFrom _ (Z (H (H (F lX))) wF)
lemma C2:X 30534647808 aq 7:=U _ (F (H (F lX))) (Z (I (H (F lX))) yu)
lemma C3:X lD aq 8:=O (G (F (F lX))) (E C2 J) (by decide +kernel)
lemma Dr:T ks aq 10 rs:=N (H (F (F lX))) (E C3 J) (by decide +kernel)
lemma wG:X ky ae 9:=U _ (F (F (F lX))) (Z (I (I (H lX))) uy)
lemma Dp:T ks aJ 10 ol:=N (I (F (F lX))) (E (Z (G (I (F lX))) wG) J) (by decide +kernel)
lemma sx:X nr af 8:=U _ (H (I (F lX))) (Z (H (F (F lW))) vt)
lemma wH:X rL ah 8:=U _ (F (I (F lX))) (Z (I (I (F lX))) sx)
lemma wI:X m5 ao 8:=U _ (G (G (I lX))) (Z (H (G (I lX))) wH)
lemma wJ:X qD ao 8:=U _ (F (G (I lX))) (Z (I (G (I lX))) wI)
lemma yY:X tK ao 10:=O (G (H (I lX))) (E wJ (E wI J)) (by decide +kernel)
lemma yZ:X ks ai 10:=U _ (H (H (I lX))) (Z (F (H (I lX))) yY)
lemma Dn:T ks a1 10 py:=rootFree_of_subRefuteFrom _ (Z (I (H (I lX))) yZ)
lemma y0:X pX ad 7:=O (G (F (I lX))) (E s6 J) (by decide +kernel)
lemma wK:X ns af 7:=U _ (H (F (I lX))) (Z (F (F (I lX))) y0)
lemma Db:T kF af 8 []:=N (I (F (I lX))) (E wK J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:((((((((((chkTr (unpackSw 0x968172146933988452426c13c60417dd4d31da65935e29d71f4240067a449819e60d3122d2) lD nT ak a8)&&(checkNodeS kF oW oX kl 32 31 8 ci))&&(chkTr (unpackSw 0x64e1ce04e4957a160f19b00930368320f7112911117522d21526d02500d0) rd oG INP_ALL b7))&&(checkNodeS rM 18087940 101187587 m7 0 0 4 []))&&((((chkTr (unpackSw 0x1018430a49662279c0511c534b4d76637dd08f20f6a10ca25010b2911522d2764) 30072225792 rM INP_ALL dW)&&(checkNodeS oY 1196032 55847223296 pF 0 0 3 []))&&(chkTr (unpackSw 0x3a24604233613e431f8247e269c75a65c5165d44d620a2c81ca084142044) 27924209664 oY INP_ALL dc))&&(checkNodeS ns 10740580352 21479661568 kk nD 141408 6 fJ)))&&((((chkTr (unpackSw 0x40e81b8de89a7dd85c799594288102) 6543138816 oM ah aL)&&(chkTr (unpackSw 0x41035081b8de89c7dd85a79971a65c5964d628a1ca104044) qE oM ah aL))&&(checkNodeS kF oW oX kl ld 2443358648610 8 fK))&&(chkTr (unpackSw 0x5625204a15a34df5e469a61a81f7a020818838e30e082002) qr n6 INP_ALL dX)))&&((((checkNodeS kF oW oX kl nD 133346 8 fL)&&(chkTr (unpackSw 0x4d052259c48a5c47cf89b7898c31d121b25c29d19d2c541a31a44205a09b0dc11901d15d71e) 15270993920 ns INP_ALL de))&&(checkNodeS kF oW oX kl mG 562702498 8 fM))&&(INP_ALL.all (fun a=>a==kK||ad.contains a))))&&(((((((lK.all (fun r=>[kK,lL,mj,kh].contains r))&&(INP_ALL.all (fun a=>a==lL||ah.contains a)))&&(INP_ALL.all (fun a=>a==mj||ak.contains a)))&&(INP_ALL.all (fun a=>a==kh||af.contains a)))&&((((chkTr (unpackSw 0x4ce50f55059148d5d2) nt md INP_ALL bX)&&(chkTr (unpackSw jV) tL ns INP_ALL de))&&(chkTr (unpackSw 0x7dd88579180584b8d735a40231a39d3c84541dc28419c2042d66597016827531031554d3595) 28353603200 tL INP_ALL fN))&&(chkTr (unpackSw 0x5625a35e449f4e05216e272376461f6606a10e212316401f0600a1) 60129775104 nN INP_ALL bZ)))&&((((chkTr (unpackSw 0x38944b40c3483ca3078e368974c70b6486ca6075d72cb145) 55848209664 oY INP_ALL dc)&&(chkTr (unpackSw 0xd18d04e1ce08f20f0d02501112911522d2) rN rM INP_ALL dW))&&(chkTr (unpackSw 0x69e7195065c35814854c254439240d20c28782489f) qg rN INP_ALL dY))&&(chkTr (unpackSw 0x6ca74c68964860770b) sk qg INP_ALL df)))&&((((chkTr (unpackSw 0x35804c1de4d26467e445614a2dc5d07448e241710b29d3d631300719939508921b) qh sk INP_ALL cs)&&(chkTr (unpackSw 0x45d5dc1592db8da59010d28f88e0d325585418378234f4d504365b1c97c9221) rO qh INP_ALL br))&&(chkTr (unpackSw 0x38944b40c3483c730a8098cc88b7c884a78768974b70c6486c760a5d75531450c1) oZ rO INP_ALL dZ))&&(chkTr (unpackSw pY) tM oY INP_ALL dc))))&&(((((((chkTr (unpackSw 0x4c864848b7a361719d00531150968959d70b5cc74c54a6ca) 22548665664 tM INP_ALL fO)&&(checkNodeS mN 1328384 22552842304 kk nD 141473 6 fP))&&(chkTr (unpackSw mU) 55848422656 mN af aW))&&(aW.all (fun a=>af.contains a)))&&((((chkTr (unpackSw mU) 55834791168 oZ INP_ALL dg)&&(chkTr (unpackSw ov) tN ns INP_ALL de))&&(chkTr (unpackSw nP) pX tN INP_ALL a4))&&(chkTr (unpackSw 0x180540960d51171531931d42152562972d831e35a39c3db41d4594994da51b55c59d5de61e69c7a4822) Bd pX INP_ALL fQ)))&&((((chkTr (unpackSw 0x6a176471f6226636e05934964d640d3103500a116412202005f0e32212e42a01a31e225f) 64440483840 Bd INP_ALL fR)&&(chkTr (unpackSw 0x79c7dd85981a89b8de00404508518a1cb20b4964d751765b69d310351391) qF nm INP_ALL fS))&&(chkTr (unpackSw 0x58c5cb50754a4894c88a481f71275168d6d060f64e11115208f0d000d04e41238d) o0 qF INP_ALL d0))&&(checkNodeS qG 8593229568 55847258112 jD ld 2372492204322 8 fT)))&&((((chkTr (unpackSw mV) mO qG ah ct)&&(ct.all (fun a=>af.contains a)))&&(checkNodeS jE lG lH ju 32 32 8 fU))&&(chkTr (unpackSw 0x4a05a35e45624df52161a30e002188) lB lB af b9))))&&(((((((chkTr (unpackSw 0x8243921c22851812062442c36427056016836c4746086518) o1 lg af aZ)&&(checkNodeS jE lG lH ju nD 137442 8 fV))&&(checkNodeS jE lG lH ju nD 137314 8 fW))&&(chkTr (unpackSw 0x4c25055445834815c68231c22032442851812c63423853c440330144669d) qH nn ag bB))&&((((chkTr (unpackSw 0x1068a428c41259871e) 45097156650 qH ag cu)&&(cu.all (fun a=>ag.contains a)))&&(chkTr (unpackSw tO) qm mB ag aU))&&(checkNodeS jE lG lH ju mG 596523105 8 fX)))&&((((chkTr (unpackSw 0x54b5a35d14a34dd5056c872074e6206822a22d01a22044243243860e211f1640230600a38a1) tP qh INP_ALL br)&&(chkTr (unpackSw 0x89f40d1d42931972152562d86547176136956d67580541130170950d6158) 11814088704 tP INP_ALL fY))&&(checkNodeS jE lG lH ju nD 145570 8 fZ))&&(INP_ALL.all (fun a=>a==63||ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wL:X lD ak 8:=U _ (G (G (G lY))) (Z (I (F (I lT))) uo)
lemma C9:T kF ak 8 rt:=N (H (G (G lY))) (E wL J) (by decide +kernel)
lemma C4:X rd INP_ALL 3:=U _ (F (G (G lY))) (Y 248 sX)
lemma y1:X rM INP_ALL 4:=O (I (G (G lY))) J (by decide +kernel)
lemma sc:X 30072225792 INP_ALL 4:=U _ (G (H (G lY))) (Y 473 y1)
lemma uz:X oY INP_ALL 3:=O (H (H (G lY))) J (by decide +kernel)
lemma wM:X 27924209664 INP_ALL 3:=U _ (F (H (G lY))) (Y 3372 uz)
lemma p8:X ns INP_ALL 6:=O (I (H (G lY))) (E r5 (E sc (E wM J))) (by decide +kernel)
lemma y2:X 6543138816 ah 4:=U _ (G (F (G lY))) (Z (F (G (H lT))) va)
lemma y3:X qE ah 4:=U _ (H (F (G lY))) (Z (F (G (H lT))) va)
lemma C7:T kF ah 8 om:=N (F (F (G lY))) (E (Y 4091 r7) (E (Y 4091 C4) (E su (E (Y 4091 p8) (E y2 (E y3 (E va J))))))) (by decide +kernel)
lemma vx:X qr INP_ALL 5:=U _ (I (F (G lY))) (Y 1848 ro)
lemma C5:T kF ad 8 m1:=N (G (I (G lY))) (E (Y 4087 vx) (E sY (E ss J))) (by decide +kernel)
lemma uA:X 15270993920 INP_ALL 6:=U _ (H (I (G lY))) (Y 1964 p8)
lemma C6:T kF INP_ALL 8 lK:=N (F (I (G lY))) (E ro (E r5 (E vx (E r7 (E uA J))))) (by decide +kernel)
lemma C8:T kF INP_ALL 8 m1:=B kK (I (I (G lY))) C5 (rootFree_reqMono (G (G (H lY))) C6)
lemma Da:T kF INP_ALL 8 om:=B lL (H (G (H lY))) C7 C8
lemma Dc:T kF INP_ALL 8 rt:=B mj (F (G (H lY))) C9 Da
lemma Dd:T kF INP_ALL 8 []:=B kh (I (G (H lY))) Db Dc
lemma se:X kF INP_ALL 8:=subRefuteFrom_of_rootFree Dd
lemma q2:X nt INP_ALL 5:=U _ (G (H (H lY))) (Y 1450 qb)
lemma rx:X tL INP_ALL 6:=U _ (H (H (H lY))) (Y 1964 p8)
lemma wR:X 28353603200 INP_ALL 6:=U _ (F (H (H lY))) (Y 998 rx)
lemma sC:X 60129775104 INP_ALL 5:=U _ (I (H (H lY))) (Y 3598 rk)
lemma y5:X 55848209664 INP_ALL 3:=U _ (G (F (H lY))) (Y 3372 uz)
lemma wN:X rN INP_ALL 4:=U _ (H (F (H lY))) (Y 473 y1)
lemma vy:X qg INP_ALL 4:=U _ (F (F (H lY))) (Y 476 wN)
lemma sy:X sk INP_ALL 4:=U _ (I (F (H lY))) (Y 3221 vy)
lemma vz:X qh INP_ALL 4:=U _ (G (I (H lY))) (Y 3207 sy)
lemma wO:X rO INP_ALL 4:=U _ (H (I (H lY))) (Y 3610 vz)
lemma rl:X oZ INP_ALL 4:=U _ (F (I (H lY))) (Y 2844 wO)
lemma vA:X tM INP_ALL 3:=U _ (I (I (H lY))) (Y 3372 uz)
lemma y4:X 22548665664 INP_ALL 3:=U _ (G (G (F lY))) (Y 1388 vA)
lemma sB:X mN af 6:=O (H (G (F lY))) (E (Y 4063 rl) (E (Y 4063 vA) (E (Y 4063 y4) J))) (by decide +kernel)
lemma wP:X 55848422656 af 6:=U _ (F (G (F lY))) (Z (I (G (F lY))) sB)
lemma sd:X 55834791168 INP_ALL 4:=U _ (G (H (F lY))) (Y 1386 rl)
lemma uB:X tN INP_ALL 6:=U _ (H (H (F lY))) (Y 1964 p8)
lemma uC:X pX INP_ALL 6:=U _ (F (H (F lY))) (Y 2789 uB)
lemma vB:X Bd INP_ALL 6:=U _ (I (H (F lY))) (Y 2765 uC)
lemma sD:X 64440483840 INP_ALL 6:=U _ (G (F (F lY))) (Y 2524 vB)
lemma s8:X qF INP_ALL 5:=U _ (H (F (F lY))) (Y 760 yn)
lemma sE:X o0 INP_ALL 5:=U _ (F (F (F lY))) (Y 1656 s8)
lemma wQ:X qG af 8:=O (I (F (F lY))) (E (Y 4063 sC) (E (Y 4063 y5) (E wP (E (Y 4063 sd) (E sw (E (Y 4063 sD) (E (Y 4063 sE) J))))))) (by decide +kernel)
lemma vD:X mO ah 8:=U _ (G (I (F lY))) (Z (H (I (F lY))) wQ)
lemma Dk:T jE ad 8 []:=N (F (I (F lY))) (E y0 J) (by decide +kernel)
lemma y6:X lB af 4:=U _ (I (I (F lY))) (Z (F (H (H lV))) sZ)
lemma y7:X o1 af 6:=U _ (G (G (I lY))) (Z (I (F (G lO))) rq)
lemma Di:T jE af 8 oI:=N (H (G (I lY))) (E (Y 4063 r8) (E y6 (E y7 J))) (by decide +kernel)
lemma Dg:T jE ah 8 mW:=N (F (G (I lY))) (E (Y 4091 r8) (E (Y 4091 uB) (E vj J))) (by decide +kernel)
lemma uD:X qH ag 4:=U _ (I (G (I lY))) (Z (G (H (H lV))) sY)
lemma vC:X 45097156650 ag 4:=U _ (G (H (I lY))) (Z (H (H (I lY))) uD)
lemma y8:X qm ag 4:=U _ (F (H (I lY))) (Z (F (H (G lT))) sU)
lemma De:T jE ag 8 nu:=N (I (H (I lY))) (E (Y 4094 uB) (E (Y 4094 uC) (E vC (E yT (E y8 J))))) (by decide +kernel)
lemma ry:X tP INP_ALL 4:=U _ (G (F (I lY))) (Y 3610 vz)
lemma sF:X 11814088704 INP_ALL 4:=U _ (H (F (I lY))) (Y 1702 ry)
lemma Df:T jE INP_ALL 8 pZ:=N (F (F (I lY))) (E r9 (E r8 (E sF J))) (by decide +kernel)
lemma Dh:T jE INP_ALL 8 nu:=B 63 (I (F (I lY))) De Df
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:((((((((((mW.all (fun r=>[kh,kK].contains r))&&(chkTr (unpackSw lm) ky jE INP_ALL f0))&&(checkNodeS ks qB qC js ms 9436254233319713 10 f1))&&(ah.all (fun a=>a==kd||a1.contains a)))&&((((ah.all (fun a=>a==jZ||aJ.contains a))&&(ah.all (fun a=>a==jK||aq.contains a)))&&(ah.all (fun a=>a==jS||aI.contains a)))&&(chkTr (unpackSw 0x4db5035435a14895cf7d980184989f7878cd1dc2042432841832d035e3863c640d30605d0850c169d6dd719) 51266715695 ks ao cv)))&&((((cv.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x7947d38568178958d800208518820b61a69d30e391) mb nS INP_ALL dE))&&(chkTr (unpackSw 0x3cf5550c36db24986134f4d504365b1c97e1) q4 rb ao d1))&&(d1.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x74c70b6ca607648689) 199728 pd ao bf)&&(checkNodeS 216372 148788 67584 16383 32 32 5 f2))&&(chkTr (unpackSw 0x59349889f7a41ce20f25028d1922d135a39b3dc41931e45d05a09b0dc11d01915e71961e) ox oR ad bg))&&(chkTr (unpackSw 0x2442852c61811c22033c4405446301342383) 408944664 ox ad bN)))&&(((((((bN.all (fun a=>ad.contains a))&&(checkNodeS oy Be 717856770 kl nD 145507 8 f3))&&(chkTr (unpackSw 0x4df50155358d4995c780285f88e79a8c81da20425929019c2d93853cd31d45d0c101b15b61e) li oy ay cw))&&(cw.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x3d63953180064927a461e18c417354) li li ao cx)&&(cx.all (fun a=>ay.contains a)))&&(checkNodeS j9 pl mP js lM 8534307 9 f4))&&(checkNodeS tQ 10740826880 5369233600 kk 32 32 7 f5)))&&((((chkTr (unpackSw 0x4c17d365f1c705934d48679862418c01e3125058176a320b09d3915a489e70628c1184125c48d67622ca15c45055c844) nv tQ ay d2)&&(d2.all (fun a=>ai.contains a)))&&(checkNodeS j9 pl mP js nF 2144 9 f6))&&(chkTr (unpackSw 0x3541da4561442dc5d074a8e241729d31319939521b) 443023386 sk INP_ALL cs)))&&((((checkNodeS nx v9 22552875008 kk 32 32 5 f7)&&(chkTr (unpackSw 0x4c35055465824845c17cf81185288e7908cd1c52022412831862c435b39d3de41a31c45905a09b0dc11d01915e) Bf nx ag cy))&&(cy.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x7586547166136d76954108d87d48977938568151042d81d4296193257215) 15441978 Bf ag b4))))&&(((((((b4.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x39240d7d48188d58937978564c25065c358148554408610169e71920c287) m4 lC ag cz))&&(cz.all (fun a=>ad.contains a)))&&(checkNodeS oy Be 717856770 kl lM 8530147 8 f8))&&((((chkTr (unpackSw 0x68174d65f6c771314f0610c91158ce8488943cc418296) li oy ae d3)&&(d3.all (fun a=>ag.contains a)))&&(checkNodeS o2 8610120448 5570035776 kk 32 33 6 f9))&&(chkTr (unpackSw jW) rP o2 ad bO)))&&((((bO.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x2442852c61811c2203) Bg rP ad cA))&&(cA.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x40d89f4c25035c6581485544719287) Bh Bg ag bY)))&&((((bY.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0xca14c10b007089048) rQ Bh al bP))&&(bP.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x71375960d6c765f6812952c118f2491e120341844d3c13643861160c30628948df8615d3555) nv rQ ae bP))))&&(((((((bP.all (fun a=>al.contains a))&&(checkNodeS j9 pl mP js nF 2208 9 ga))&&(chkTr (unpackSw 0x4d65535937dc81b85989a79d8de1ca2472873503cd40d0440c11016596dd) re lD ad cB))&&(cB.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x3543954584133173d689f4c25035c6581485544101719287) nV re ag cC)&&(cC.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8e114374964868c60770b6ca5cf4ce51248d591550) ny nV ag cD))&&(cD.all (fun a=>ag.contains a))))&&((((checkNodeS tR 2147615792 51552790658 0x3ffffffffffff 32 32 8 gb)&&(chkTr (unpackSw 0x4df5205615a34a25e47e281f1c720724734d38d3cd0410810c16596996d9) 52626398321 tR ag d4))&&(d4.all (fun a=>ag.contains a)))&&(checkNodeS j9 pl mP js 32 32 9 gc)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Dj:T jE INP_ALL 8 mW:=B lL (H (G (H lY))) Dg Dh
lemma Dl:T jE INP_ALL 8 oI:=B kh (I (G (H lY))) Di (rootFree_reqMono (G (G (G lZ))) Dj)
lemma Dm:T jE INP_ALL 8 []:=B kK (I (I (G lY))) Dk Dl
lemma uE:X jE INP_ALL 8:=subRefuteFrom_of_rootFree Dm
lemma rz:X ky INP_ALL 8:=U _ (H (G (G lZ))) (Y 2797 uE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:T ks ah 10 on:=N (F (G (G lZ))) (E (Y 4091 se) (E (Y 4091 r7) (E ux (E y2 (E y3 (E (Y 4091 q2) (E (Y 4091 wR) (E vD (E (Y 4091 rz) J))))))))) (by decide +kernel)
lemma Dq:T ks ah 10 py:=B kd (I (G (G lZ))) Dn Do
lemma Ds:T ks ah 10 ol:=B jZ (G (H (G lZ))) Dp Dq
lemma Du:T ks ah 10 rs:=B jK (H (H (G lZ))) Dr Ds
lemma Dv:T ks ah 10 []:=B jS (F (H (G lZ))) Dt Du
lemma y9:X ks ah 10:=subRefuteFrom_of_rootFree Dv
lemma E8:X 51266715695 ao 10:=U _ (I (H (G lZ))) (Z (G (F (G lZ))) y9)
lemma wV:X mb INP_ALL 5:=U _ (H (F (G lZ))) (Y 2467 vn)
lemma Dy:X q4 ao 4:=U _ (F (F (G lZ))) (Z (I (F (G lZ))) yS)
lemma Dw:X 199728 ao 4:=U _ (G (I (G lZ))) (Z (G (I (H lV))) s3)
lemma Dz:X 216372 ao 5:=O (H (I (G lZ))) (E Dw J) (by decide +kernel)
lemma wS:X ox ad 4:=U _ (F (I (G lZ))) (Z (G (F (F lV))) sq)
lemma Dx:X 408944664 ad 4:=U _ (I (I (G lZ))) (Z (G (G (H lZ))) wS)
lemma wT:X oy ad 8:=O (H (G (H lZ))) (E Dx (E wi (E sq J))) (by decide +kernel)
lemma wU:X li ay 8:=U _ (F (G (H lZ))) (Z (I (G (H lZ))) wT)
lemma DA:X li ao 8:=U _ (G (H (H lZ))) (Z (H (H (H lZ))) wU)
lemma DW:T j9 ao 9 []:=N (F (H (H lZ))) (E (Y 2047 wV) (E Dy (E Dz (E DA J)))) (by decide +kernel)
lemma DB:X tQ ai 7:=O (I (H (H lZ))) (E yz J) (by decide +kernel)
lemma DC:X nv ay 7:=U _ (G (F (H lZ))) (Z (H (F (H lZ))) DB)
lemma DU:T j9 ay 9 jO:=N (F (F (H lZ))) (E wU (E DC J)) (by decide +kernel)
lemma DE:X 443023386 INP_ALL 4:=U _ (I (F (H lZ))) (Y 3207 sy)
lemma wW:X nx ad 5:=O (G (I (H lZ))) (E s4 J) (by decide +kernel)
lemma DD:X Bf ag 5:=U _ (H (I (H lZ))) (Z (F (I (H lZ))) wW)
lemma wX:X 15441978 ag 5:=U _ (I (I (H lZ))) (Z (G (G (F lZ))) DD)
lemma zd:X m4 ag 7:=U _ (H (G (F lZ))) (Z (F (G (F lZ))) vu)
lemma ze:X oy ag 8:=O (I (G (F lZ))) (E (Y 4094 DE) (E (Y 4094 vy) (E wX (E zd J)))) (by decide +kernel)
lemma s9:X li ae 8:=U _ (G (H (F lZ))) (Z (H (H (F lZ))) ze)
lemma wY:X o2 ad 6:=O (F (H (F lZ))) (E yD J) (by decide +kernel)
lemma wZ:X rP ad 6:=U _ (I (H (F lZ))) (Z (G (F (F lZ))) wY)
lemma zf:X Bg ad 6:=U _ (H (F (F lZ))) (Z (F (F (F lZ))) wZ)
lemma w1:X Bh ag 6:=U _ (I (F (F lZ))) (Z (G (I (F lZ))) zf)
lemma w2:X rQ al 6:=U _ (H (I (F lZ))) (Z (F (I (F lZ))) w1)
lemma zg:X nv ae 6:=U _ (I (I (F lZ))) (Z (G (G (I lZ))) w2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DS:T j9 ae 9 jU:=N (H (G (I lZ))) (E s9 (E zg J)) (by decide +kernel)
lemma vE:X re ad 7:=U _ (F (G (I lZ))) (Z (I (G (I lZ))) ss)
lemma vF:X nV ag 7:=U _ (G (H (I lZ))) (Z (H (H (I lZ))) vE)
lemma ta:X ny ag 7:=U _ (F (H (I lZ))) (Z (I (H (I lZ))) vF)
lemma w3:X tR ag 8:=O (G (F (I lZ))) (E ta J) (by decide +kernel)
lemma zh:X 52626398321 ag 8:=U _ (H (F (I lZ))) (Z (F (F (I lZ))) w3)
lemma DQ:T j9 ag 9 jH:=N (I (F (I lZ))) (E zh J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:((((((((((chkTr (unpackSw p0) li li aj cx)&&(checkNodeS j9 pl mP js 32 32 9 ge))&&(chkTr (unpackSw 0x4c950a54758848b5cc7cf81084d88e7918d21d020d25128f18e2d23513913d140d0430840c110165b69c6d9719) 27924211328 mN ah aW))&&(chkTr (unpackSw 0x4d55165577cf81085188e78d8d21d021124e28f18d2d23513913d10430840c565b69c6dd) 11814089408 mN ah aW))&&((((checkNodeS ml 10739779072 18258440384 kl nF nF 7 gf)&&(checkNodeS ml 10739779072 18258440384 kl 0 0 7 []))&&(chkTr (unpackSw lA) li ml INP_ALL gg))&&(checkNodeS j9 pl mP js 32 33 9 gh)))&&((((chkTr (unpackSw 0x417df1c734d4d3659) 203889 sk INP_ALL cs)&&(chkTr (unpackSw tS) tT mN af aW))&&(chkTr (unpackSw pU) 39738149221 tT af d5))&&(d5.all (fun a=>af.contains a))))&&((((checkNodeS j9 pl mP js lz 0x9628a2923925 9 gi)&&(checkNodeS mQ 10740565760 tz kk 32 32 6 gj))&&(chkTr (unpackSw 0x5875cb50a5494884cc2882c788d8d181084f78e7d270e74d68f6d061265111214e0900cf01104d) rf mQ INP_ALL gk))&&(chkTr (unpackSw 0x190530990c711f14d19c1d621c2a22d031e35839e42449d4d751f5625a35e461a66369d6e27207647a0823) Bi rf INP_ALL gl)))&&(((((((chkTr (unpackSw 0x1040100ca09c05616241630e3c839a3544607226206cc69e6587648887948478207d38d428a1962161d72d7498514) tU Bi INP_ALL gm)&&(chkTr (unpackSw 0x410847d37948978d88168551c720a3543134174583953d64d351665969c) nv tU INP_ALL gn))&&(checkNodeS j9 pl mP js lM 8792292 9 gp))&&(kI.all (fun r=>[kh,63,lL,jP,jZ,jS,jF].contains r)))&&((((kr.all (fun r=>[lL,63,jP,jZ,jS,jF].contains r))&&(INP_ALL.all (fun a=>a==jS||aj.contains a)))&&(jX.all (fun r=>[jS,63,jP,jZ,jF].contains r)))&&(INP_ALL.all (fun a=>a==jZ||ae.contains a))))&&((((jH.all (fun r=>pA.contains r))&&(INP_ALL.all (fun a=>a==jP||ay.contains a)))&&(INP_ALL.all (fun a=>a==jF||ao.contains a)))&&(checkNodeS 15175737 2490424 12685313 jw 32 32 8 dw)))&&((((checkNodeS kz pm pn jD 32 32 9 gq)&&(chkTr (unpackSw 0x50a49c5904e25c46c468c61e7126647468087a488e8c218c28f2c33c4383306406342441106) 174720 ng ap aL))&&(chkTr (unpackSw 0x38a46241c35630480c89e7d878668b6576055095cc58b4c954a483208182082) o0 mh ap cm))&&(chkTr (unpackSw 0x4c00810b14708a0c97d278e8918cd81084f1c718c34d3124d849851665e61e69c) 216320 qH al cu))))&&(((((((chkTr (unpackSw 0x2c71c728945935e41b31a39d3dc75a6598df7df8a11410411035d34d3595) po 216320 al cE)&&(cE.all (fun a=>al.contains a)))&&(checkNodeS nI 285230336 67178560 m7 32 33 6 gr))&&(aB.all (fun a=>al.contains a)))&&((((chkTr (unpackSw 0x65f6a16207647226e334d4100411041c728a4d3596) lg nI aF bQ)&&(bQ.all (fun a=>aB.contains a)))&&(checkNodeS nz 10737566464 38654748800 jw nD 137315 8 gt))&&(aF.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw 0x35e3d838632440c7d98538018876d46827082d81d42562041932960d5115557) nH nz aC cF)&&(cF.all (fun a=>aF.contains a)))&&(checkNodeS kz pm pn jD 32 32 9 cG))&&(chkTr (unpackSw 0x4565d014475c2ca8e2417313354395) mr mr az a9)))&&((((checkNodeS kz pm pn jD 32 33 9 dh)&&(checkNodeS m4 Be 683769856 jw 32 32 8 dh))&&(chkTr (unpackSw 0x5915d050f55248d4ce2ca8e275c144) m4 m4 aH d6))&&(d6.all (fun a=>aI.contains a)))))&&(((((((checkNodeS kz pm pn jD 32 32 9 gu)&&(chkTr (unpackSw 0x170540960d511315818b20a31139061d69c7a3822) x9 m8 ad aP))&&(chkTr (unpackSw 0x5536c770b74c60a6486893cd0c185f) pe nN INP_ALL bZ))&&(checkNodeS kz pm pn jD jF 38160976036 9 gv))&&((((lq.all (fun r=>[jS,jP,jK,jF].contains r))&&(jA.all (fun r=>[jF,jP,jK].contains r)))&&(mR.all (fun r=>[jK,jP].contains r)))&&(chkTr (unpackSw 0x4cd5015535874995df7cf80384188979b8c31d220625b28c19e2c33823cd41231a44205a0840d911b01c15c6de719) jz kz ay cH)))&&((((cH.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x19748b0057a361d3111d42152562d8) jz jz aj d7))&&(d7.all (fun a=>ay.contains a)))&&(checkNodeS kz pm pn jD 32 32 9 gw)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma zi:X li aj 8:=U _ (G (G (G l3))) (Z (H (H (H lZ))) wU)
lemma DO:T j9 aj 9 mk:=N (H (G (G l3))) (E zi J) (by decide +kernel)
lemma zj:X 27924211328 ah 6:=U _ (F (G (G l3))) (Z (I (G (F lY))) sB)
lemma zk:X 11814089408 ah 6:=U _ (I (G (G l3))) (Z (I (G (F lY))) sB)
lemma DF:T ml ah 7 []:=N (G (H (G l3))) (E zj (E zk J)) (by decide +kernel)
lemma DG:T ml INP_ALL 7 o3:=N (H (H (G l3))) J (by decide +kernel)
lemma DH:T ml INP_ALL 7 []:=B lL (H (G (H lY))) DF DG
lemma q6:X ml INP_ALL 7:=subRefuteFrom_of_rootFree DH
lemma tb:X li INP_ALL 7:=U _ (F (H (G l3))) (Y 1774 q6)
lemma DM:T j9 ah 9 jX:=N (I (H (G l3))) (E (Y 4091 tb) J) (by decide +kernel)
lemma zm:X 203889 INP_ALL 4:=U _ (G (F (G l3))) (Y 3207 sy)
lemma zl:X tT af 6:=U _ (H (F (G l3))) (Z (I (G (F lY))) sB)
lemma DI:X 39738149221 af 6:=U _ (F (F (G l3))) (Z (I (F (G l3))) zl)
lemma DK:T j9 af 9 kr:=N (G (I (G l3))) (E (Y 4063 y5) (E (Y 4063 sd) (E (Y 4063 wV) (E (Y 4063 zm) (E DI (E wP (E zl (E (Y 4063 uz) J)))))))) (by decide +kernel)
lemma tc:X mQ INP_ALL 6:=O (H (I (G l3))) (E qb J) (by decide +kernel)
lemma w4:X rf INP_ALL 6:=U _ (F (I (G l3))) (Y 1962 tc)
lemma DJ:X Bi INP_ALL 6:=U _ (I (I (G l3))) (Y 2894 w4)
lemma w5:X tU INP_ALL 6:=U _ (G (G (H l3))) (Y 3607 DJ)
lemma uF:X nv INP_ALL 6:=U _ (H (G (H l3))) (Y 3747 w5)
lemma DL:T j9 INP_ALL 9 kI:=N (F (G (H l3))) (E zm (E wn (E uF (E tb J)))) (by decide +kernel)
lemma DN:T j9 INP_ALL 9 kr:=B kh (I (G (H lY))) DK (rootFree_reqMono (I (G (H l3))) DL)
lemma DP:T j9 INP_ALL 9 jX:=B lL (H (G (H lY))) DM (rootFree_reqMono (G (H (H l3))) DN)
lemma DR:T j9 INP_ALL 9 mk:=B jS (H (H (H l3))) DO (rootFree_reqMono (F (H (H l3))) DP)
lemma DT:T j9 INP_ALL 9 jH:=B 63 (I (F (I lY))) DQ DR
lemma DV:T j9 INP_ALL 9 jU:=B jZ (I (H (H l3))) DS (rootFree_reqMono (G (F (H l3))) DT)
lemma DX:T j9 INP_ALL 9 jO:=B jP (H (F (H l3))) DU DV
lemma DY:T j9 INP_ALL 9 []:=B jF (F (F (H l3))) DW DX
lemma sg:X j9 INP_ALL 9:=subRefuteFrom_of_rootFree DY
lemma zn:X 15175737 ar 8:=O (I (F (H l3))) (E vd J) (by decide +kernel)
lemma Ea:T kz ar 9 []:=N (G (I (H l3))) (E zn J) (by decide +kernel)
lemma DZ:X 174720 ap 4:=U _ (H (I (H l3))) (Z (H (G (I lT))) sW)
lemma D0:X o0 ap 6:=U _ (F (I (H l3))) (Z (G (H (F lO))) yI)
lemma w6:X 216320 al 4:=U _ (I (I (H l3))) (Z (H (H (I lY))) uD)
lemma w7:X po al 4:=U _ (G (G (F l3))) (Z (H (G (F l3))) w6)
lemma w8:X nI aB 6:=O (F (G (F l3))) (E (Z (I (G (F l3))) w7) J) (by decide +kernel)
lemma zo:X lg aF 6:=U _ (G (H (F l3))) (Z (H (H (F l3))) w8)
lemma w9:X nz aF 8:=O (F (H (F l3))) (E (Z (I (H (F l3))) DZ) (E (Z (I (H (F l3))) D0) (E zo J))) (by decide +kernel)
lemma xc:X nH aC 8:=U _ (G (F (F l3))) (Z (H (F (F l3))) w9)
lemma D8:T kz aC 9 lp:=N (F (F (F l3))) (E xc J) (by decide +kernel)
lemma zp:X mr az 7:=U _ (I (F (F l3))) (Z (G (G (F lU))) vh)
lemma D6:T kz az 9 mR:=N (G (I (F l3))) (E zp J) (by decide +kernel)
lemma D1:X m4 aI 8:=O (H (I (F l3))) (E yO J) (by decide +kernel)
lemma D2:X m4 aH 8:=U _ (F (I (F l3))) (Z (I (I (F l3))) D1)
lemma D4:T kz aH 9 jA:=N (G (G (I l3))) (E D2 J) (by decide +kernel)
lemma D3:X x9 ad 4:=U _ (H (G (I l3))) (Z (F (H (G lO))) rp)
lemma zq:X pe INP_ALL 5:=U _ (F (G (I l3))) (Y 3598 rk)
lemma D5:T kz ad 9 lq:=N (I (G (I l3))) (E sq (E s6 (E uu (E D3 (E wg (E (Y 4087 zq) J)))))) (by decide +kernel)
lemma D7:T kz ad 9 jA:=B jS (G (I (F lU))) D4 (rootFree_reqMono (G (H (I l3))) D5)
lemma D9:T kz ad 9 mR:=B jF (I (I (F lU))) D6 (rootFree_reqMono (H (H (I l3))) D7)
lemma Eb:T kz ad 9 lp:=B jK (F (F (I lW))) D8 (rootFree_reqMono (F (H (I l3))) D9)
lemma Ec:T kz ad 9 []:=B jP (I (H (I lT))) Ea Eb
lemma xd:X kz ad 9:=subRefuteFrom_of_rootFree Ec
lemma xe:X jz ay 9:=U _ (I (H (I l3))) (Z (G (F (I l3))) xd)
lemma EN:T jz ay 9 []:=rootFree_of_subRefuteFrom _ xe
lemma xf:X jz aj 9:=U _ (H (F (I l3))) (Z (F (F (I l3))) xe)
lemma EL:T jz aj 9 lp:=rootFree_of_subRefuteFrom _ xf
lemma zr:X kz ag 9:=O (I (F (I l3))) (E wC J) (by decide +kernel)
abbrev xn:List St:=(Rq jz n9 gH INP_ALL kt jD tY 0x8a49248e38e18e38e1 9).flatMap (kidsL jz jD tY 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ew:(Rq jz n9 gH INP_ALL kt jD tY 0x8a49248e38e18e38e1 9).all (fun s=>!isGoalW n9 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:(xn.take 28).all (Fn jz n9 oa jD tY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:(xn.drop 28).all (Fn jz n9 oa jD tY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:((((((((((chkTr (unpackSw 0x4603c838231a41484c80679e8986c76817132c61c22492031812950c3116555) jz kz ap d8)&&(d8.all (fun a=>ag.contains a)))&&(chkTr (unpackSw mT) n8 mg ai cg))&&(checkNodeS jz n9 oa jD 32 32 9 gx))&&((((chkTr (unpackSw 0x55b51d49959c4de5da6dd69d84f81178d8907d28ce24920b1cc3c3385301404346442046) qI mb ak aR)&&(chkTr (unpackSw 0x34838944c40b3073ca04808914c10b0070ca) mg re ad cC))&&(chkTr (unpackSw 0x59e5db51d55c4994da28c2c98a48e171b75b10614341244f) n8 mg ak bn))&&(bn.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0xca14c08904800710b) qi mJ ak ck)&&(chkTr (unpackSw 0x6db65b2491c93cf34f0c30438617e15554d5) po qi ak d9))&&(d9.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x9d21e39c81a51901719831679428640488244a8c884e) rK mu ak aV)))&&((((chkTr (unpackSw 0x38944c40b3073483ca08914c10b0070480ca) tV rc ak bI)&&(chkTr (unpackSw 0x7da89979c81b85d8de40d31028718a71c61c101004593496) 335627520 lF ak ea))&&(ea.all (fun a=>af.contains a)))&&(chkTr (unpackSw mX) nJ rc ak bI)))&&(((((((chkTr (unpackSw oz) 357912576 pj ak bJ)&&(checkNodeS pp 286541056 71372864 kk lz 0x8618e38e38e3 8 gy))&&(chkTr (unpackSw jW) 27269531200 pp ak aW))&&(aW.all (fun a=>ak.contains a)))&&((((checkNodeS jz n9 oa jD lM 8525986 9 gz)&&(aG.all (fun a=>ai.contains a)))&&(ar.all (fun a=>ay.contains a)))&&(aC.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw 0x2d81d42562151932971580540d6095013117) mh o0 INP_ALL gA)&&(chkTr (unpackSw 0x5984988a47a41ce20f2502921912cd40d31210600671e61e) nA md INP_ALL bX))&&(checkNodeS ob 10740711424 38663659520 jw lM 8788065 7 gB))&&(chkTr (unpackSw o4) nz ob INP_ALL eb)))&&((((chkTr (unpackSw 0x8a17a435a41b31e39d3dc4591c22831862052442c1595498) o5 nz INP_ALL gC)&&(chkTr (unpackSw 0x950d605411389f58128771940d158) 29451091968 o5 INP_ALL di))&&(chkTr (unpackSw 0x51620a82269c084390) 6555200 oH ad bL))&&(chkTr (unpackSw 0x51355329d2de21925b19c1da81f85f69c6d90810c138d3cd) qs md INP_ALL bX))))&&(((((((chkTr (unpackSw 0x710b14c0ca048089) 289670208 ph ad bk)&&(checkNodeS mt 286524672 71303232 pF 0 0 5 []))&&(checkNodeS qJ 286524672 22619881536 jw 32 32 6 gD))&&(chkTr (unpackSw 0x4e250a55059c4905c480884e89a78e8c21da20b25129d19c2c535a39d3dd41b31b4430850c511e01e69c719) 460064448 qJ INP_ALL ec))&&((((checkNodeS jz n9 oa jD lz 0x8a4923924921 9 gE)&&(j5.all (fun r=>[jK,jP,kd,jS].contains r)))&&(oq.all (fun r=>[jS,kd].contains r)))&&(chkTr (unpackSw jV) jz jz al ed)))&&((((ed.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x89f7a135a41931b39d3dc45e28718971b61b101003593495) 28353496704 lg af aZ))&&(chkTr (unpackSw 0x4e251f5645a14a05e37e482486389f1d020d25228f18e2d135c3993de41b31a45d05d09c0db11a01e15965b69e6d9719) tW nf af a7))&&(chkTr (unpackSw 0x7a13544173153933d64581da29d19b21925c2de0541170130950d6158495) n8 tW af dj)))&&((((dj.all (fun a=>af.contains a))&&(checkNodeS jz n9 oa jD mG 545925412 9 gF))&&(checkNodeS qp 2147746816 18258329792 pF 0 0 5 []))&&(checkNodeS jz n9 oa jD lz 0x9249239228e1 9 gG))))&&(((((((chkTr (unpackSw wc) 29444015808 o5 INP_ALL di)&&(chkTr (unpackSw p3) qK qF INP_ALL d0))&&(chkTr (unpackSw 0x12301f0e00a206116440b3073c838a34944c6da69a861820249208554514) qI qc INP_ALL bY))&&(chkTr (unpackSw tH) m6 mt INP_ALL ee))&&((((chkTr (unpackSw 0x75b61d3ca44938c34830b4070d61550980540171138e17a3) qj qg INP_ALL df)&&(chkTr (unpackSw 0x4994da20b51d08582369739124b5570c58636dd3d12cb5dd1458e3757451) 323749056 qj INP_ALL dk))&&(chkTr (unpackSw tX) 187433664 qj INP_ALL dk))&&(chkTr (unpackSw 0x5d449475a61a2c818844e30e1420028e07a0) 443025024 qh INP_ALL br)))&&((((checkNodeS jz n9 oa jD tY 0x8a49248e38e18e38e1 9 gH)&&(kt.all (fun r=>[kK,oL,mj,kh,jP,kd,jK,jS].contains r)))&&(ka.all (fun r=>[kh,oL,mj,jP,kd,jK,jS].contains r)))&&(INP_ALL.all (fun a=>a==oL||al.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma xg:X jz ap 9:=U _ (G (G (G l5))) (Z (H (G (G l5))) zr)
lemma EJ:T jz ap 9 oo:=rootFree_of_subRefuteFrom _ xg
lemma Ed:X n8 ai 8:=U _ (F (G (G l5))) (Z (I (H (F lW))) yB)
lemma zt:X jz ai 9:=O (I (G (G l5))) (E Ed J) (by decide +kernel)
lemma EH:T jz ai 9 mv:=rootFree_of_subRefuteFrom _ zt
lemma Ef:X qI ak 6:=U _ (G (H (G l5))) (Z (G (H (F lT))) rj)
lemma td:X mg ad 7:=U _ (H (H (G l5))) (Z (H (H (I lZ))) vE)
lemma Eg:X n8 ak 7:=U _ (F (H (G l5))) (Z (I (H (G l5))) td)
lemma zu:X qi ak 4:=U _ (G (F (G l5))) (Z (G (H (H lO))) yH)
lemma zv:X po ak 4:=U _ (H (F (G l5))) (Z (F (F (G l5))) zu)
lemma zw:X rK ak 4:=U _ (I (F (G l5))) (Z (F (G (H lV))) r6)
lemma zx:X tV ak 4:=U _ (G (I (G l5))) (Z (G (I (H lO))) uv)
lemma zy:X 335627520 ak 4:=U _ (H (I (G l5))) (Z (F (I (G l5))) sw)
lemma zz:X nJ ak 4:=U _ (I (I (G l5))) (Z (G (I (H lO))) uv)
lemma Ee:X 357912576 ak 6:=U _ (G (G (H l5))) (Z (F (H (F lO))) wy)
lemma xh:X pp ak 8:=O (H (G (H l5))) (E zv (E zw (E uv (E zx (E zy (E zz (E yF (E Ee J)))))))) (by decide +kernel)
lemma zA:X 27269531200 ak 8:=U _ (F (G (H l5))) (Z (I (G (H l5))) xh)
lemma Eh:X jz ak 9:=O (G (H (H l5))) (E Ef (E ym (E Eg (E zA J)))) (by decide +kernel)
lemma EF:T jz ak 9 j5:=rootFree_of_subRefuteFrom _ Eh
lemma Eo:T jz aG 9 []:=rootFree_of_subRefuteFrom _ (Z (H (H (H l5))) zt)
lemma Em:T jz aH 9 lI:=rootFree_of_subRefuteFrom _ (Z (I (F (F lW))) xf)
lemma Ek:T jz ar 9 oq:=rootFree_of_subRefuteFrom _ (Z (F (H (H l5))) xe)
lemma Ei:T jz aC 9 pB:=rootFree_of_subRefuteFrom _ (Z (I (H (H l5))) xg)
lemma uG:X mh INP_ALL 5:=U _ (G (F (H l5))) (Y 2854 sE)
lemma rA:X nA INP_ALL 5:=U _ (H (F (H l5))) (Y 1450 qb)
lemma ql:X ob INP_ALL 7:=O (F (F (H l5))) (E uG (E r5 (E r9 (E rA J)))) (by decide +kernel)
lemma q0:X nz INP_ALL 7:=U _ (I (F (H l5))) (Y 2988 ql)
lemma rB:X o5 INP_ALL 7:=U _ (G (I (H l5))) (Y 2982 q0)
lemma rC:X 29451091968 INP_ALL 7:=U _ (H (I (H l5))) (Y 1777 rB)
lemma xi:X 6555200 ad 4:=U _ (F (I (H l5))) (Z (F (G (I lO))) rr)
lemma xj:X qs INP_ALL 5:=U _ (I (I (H l5))) (Y 1450 qb)
lemma xk:X 289670208 ad 4:=U _ (G (G (F l5))) (Z (F (I (H lO))) ww)
lemma vG:X mt INP_ALL 5:=O (H (G (F l5))) J (by decide +kernel)
lemma sG:X qJ INP_ALL 6:=O (F (G (F l5))) (E vG J) (by decide +kernel)
lemma sH:X 460064448 INP_ALL 6:=U _ (I (G (F l5))) (Y 1402 sG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:T jz ad 9 j5:=N (G (H (F l5))) (E (Y 4087 rC) (E xi (E sZ (E sr (E (Y 4087 xj) (E xk (E rn (E (Y 4087 sH) J)))))))) (by decide +kernel)
lemma El:T jz ad 9 pB:=B jK (F (F (I lW))) Ei (rootFree_reqMono (H (H (F l5))) Ej)
lemma En:T jz ad 9 oq:=B jP (I (H (I lT))) Ek El
lemma Ep:T jz ad 9 lI:=B jS (G (I (F lU))) Em (rootFree_reqMono (F (H (F l5))) En)
lemma Er:T jz ad 9 []:=B kd (F (I (F lU))) Eo Ep
lemma zB:X jz ad 9:=subRefuteFrom_of_rootFree Er
lemma zC:X jz al 9:=U _ (I (H (F l5))) (Z (G (F (F l5))) zB)
lemma ED:T jz al 9 m9:=rootFree_of_subRefuteFrom _ zC
lemma xm:X 28353496704 af 6:=U _ (H (F (F l5))) (Z (I (F (G lO))) rq)
lemma xl:X tW af 8:=U _ (F (F (F l5))) (Z (H (F (I lT))) un)
lemma Es:X n8 af 8:=U _ (I (F (F l5))) (Z (G (I (F l5))) xl)
lemma Et:X jz af 9:=O (H (I (F l5))) (E sv (E y6 (E xm (E wx (E Es J))))) (by decide +kernel)
lemma EB:T jz af 9 mY:=rootFree_of_subRefuteFrom _ Et
lemma zD:X qp ad 5:=O (F (I (F l5))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:T jz ad 9 ka:=N (I (I (F l5))) (E (Y 4087 rC) (E (Y 4087 xj) (E (Y 4087 sH) (E sr (E zD (E xi (E sZ (E xk J)))))))) (by decide +kernel)
lemma sI:X 29444015808 INP_ALL 7:=U _ (G (G (I l5))) (Y 1777 rB)
lemma xo:X qK INP_ALL 5:=U _ (H (G (I l5))) (Y 1656 s8)
lemma Ex:X qI INP_ALL 5:=U _ (F (G (I l5))) (Y 853 s5)
lemma vI:X m6 INP_ALL 5:=U _ (I (G (I l5))) (Y 1370 vG)
lemma vH:X qj INP_ALL 4:=U _ (G (H (I l5))) (Y 3221 vy)
lemma Ey:X 323749056 INP_ALL 4:=U _ (H (H (I l5))) (Y 474 vH)
lemma zE:X 187433664 INP_ALL 4:=U _ (F (H (I l5))) (Y 474 vH)
lemma zF:X 443025024 INP_ALL 4:=U _ (I (H (I l5))) (Y 3610 vz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EA:T jz INP_ALL 9 kt:=N (G (F (I l5))) (E sI (E xo (E s8 (E vx (E rC (E Ex (E xj (E vI (E Ey (E zE (E zF (E sH J)))))))))))) (expandR jz n9 oa jD tY 6 (Rq jz n9 gH INP_ALL kt jD tY 0x8a49248e38e18e38e1 9) Ew (all_first xn (Fn jz n9 oa jD tY 8) 28 Ev Eu))
lemma EC:T jz INP_ALL 9 ka:=B kK (I (I (G lY))) Ez (rootFree_reqMono (H (F (I l5))) EA)
lemma EE:T jz INP_ALL 9 mY:=B kh (I (G (H lY))) EB (rootFree_reqMono (F (F (I l5))) EC)
lemma EG:T jz INP_ALL 9 m9:=B oL (I (F (I l5))) ED EE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:((((((((((INP_ALL.all (fun a=>a==kd||ai.contains a))&&(j5.all (fun r=>[kd,jP,jK,jS].contains r)))&&(INP_ALL.all (fun a=>a==jK||ap.contains a)))&&(mv.all (fun r=>[jK,jP,jS].contains r)))&&((((oo.all (fun r=>[jS,jP].contains r))&&(chkTr (unpackSw lA) qk jz INP_ALL ef))&&(chkTr (unpackSw 0x6c37416826456067043c24463853443014030d51530940570181162492c72081cb8618df8207e3) rR 15175737 aA eg))&&(eg.all (fun a=>ar.contains a))))&&((((checkNodeS j7 oA nK ju 32 32 9 eh)&&(chkTr (unpackSw 0x4643603e13a231f4236db2c61c2243204181285555) o6 lF af bK))&&(chkTr (unpackSw 0x3a34604223643e131f8228a269d75a71c5175d459620b2c828a085142104) nA n0 af b6))&&(chkTr (unpackSw 0x1c22851812032442c66427056016836c4746) 15032442894 lg af aZ)))&&((((chkTr (unpackSw 0x180540950d611315718c28c31241249759861e71e7a48a4) q4 m8 ad aP)&&(checkNodeS nv 1312052 12585025 kk nD 141472 7 gI))&&(chkTr (unpackSw 0x4e352255f5a14a05e47cb80a8478897888cc1ca20a24b2873513903cd40d0450840c110165d69c6d9719) 49404182574 nv af cI))&&(cI.all (fun a=>ad.contains a))))&&(((((((checkNodeS tZ 10740711468 38663659522 ju ld 2304829442337 9 gJ)&&(chkTr (unpackSw 0x4dc5045a248a5d07d980184a89f7878cd1da20225c29919a2ce35e38640d31e05b10101b65d) j7 tZ ay ei))&&(ei.all (fun a=>af.contains a)))&&(bs.all (fun a=>ay.contains a)))&&((((checkNodeS j7 oA nK ju 32 32 9 cG)&&(chkTr (unpackSw 0x4e451f5615a24a05e37d280d84f89078e8d11d021224e28d1912cf35e3993db41c31a45d05909c0dd11e01b15a) rR mK aJ bl))&&(checkNodeS j7 oA nK ju jF 39268006050 9 gK))&&(j6.all (fun r=>os.contains r))))&&((((jA.all (fun r=>[jK,jP,jF].contains r))&&(ah.all (fun a=>a==jP||bs.contains a)))&&(ah.all (fun a=>a==jF||aA.contains a)))&&(chkTr (unpackSw 0x2d11dd2971a320525735e4183243863d87146206826d48938018531150d5596) qL j7 ao ej)))&&((((ej.all (fun a=>ah.contains a))&&(chkTr (unpackSw nB) 29451091995 jz INP_ALL ef))&&(chkTr (unpackSw 0x4d85164987d281084f89178e8cd1cc20a18c34d31204608400665e69c61e) qM kF INP_ALL gL))&&(chkTr (unpackSw p0) t0 qM INP_ALL ek))))&&(((((((chkTr (unpackSw 0x6db75a3e14603a236431f4230c914808a04c00710b5555d4) t1 t0 INP_ALL gM)&&(chkTr (unpackSw 0x6206a476165f6e37220020860c530e3923d118820c24b494518557) 55616679987 t1 INP_ALL gN))&&(chkTr (unpackSw 0x4e450655e58c49280285a88878e20525d1913813d905a0840dc11d01915e69c) rg nf ao a7))&&(chkTr (unpackSw 0x3a440c3463de3188897c385b79570a6446165874c11c5) 698784320 rL ao cr))&&((((chkTr (unpackSw 0x1c19a31b49d79e0501ce34f4d165b7d208a20f50b80c2505458462918982d2) nH o5 INP_ALL di)&&(checkNodeS t4 285344768 53150292032 q9 32 32 7 gO))&&(chkTr (unpackSw 0x2d11dd19722324535e3183a43c674665c7056166a26c48c67c48857948048421580561170130940d34d6495) 15445632 t4 ao el))&&(el.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x10140d71989f2931972562151d42d8) pe rG ah b2)&&(checkNodeS t5 Ba 53162872832 q9 32 32 7 gP))&&(chkTr (unpackSw 0x36438640c3183de80288879485a5015875591090db70a) 11451072 t5 ao em))&&(em.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x40e3cd81b8de89a7dd85979c5945532882471020c1) rS ob INP_ALL eb)&&(chkTr (unpackSw qa) 835129393 nH INP_ALL gQ))&&(checkNodeS jw mm mn jv 0x820820820820820820820820820820820820820820820 0x9e79e79e79e69a69a69a69a69a6965965965924924923 14 gR))&&(chkKill nZ 11 14 bR))))&&(((((((bR.all (fun a=>af.contains a))&&(chkTr (unpackSw mZ) mI mI ak aO))&&(chkTr (unpackSw 0x59c5dd51e55b4994da28a2ca20a8908d181284f78d7ce71b75c10f1500910d200d04e41244f390) 151032384 ln ak aS))&&(chkTr (unpackSw 0x45e35a3dc39931b41d81f2d81d42562131952971580540d6095013117513) 9817030656 lF ak bK))&&((((chkTr (unpackSw mZ) mA mA ak aT)&&(chkTr (unpackSw 0x55d51b49959c4da5de6e36a161f72266076486324b3d10c5) qN ox ak bN))&&(chkTr (unpackSw 0x4da51d55e59b4995dc7da81b85c89d7998de1ce21125228f18d2d035a39d3de41b31945c05a09d0de11b01915c) 218157888 mb ak aR))&&(chkTr (unpackSw 0x55d59c5db4994de51a75a65b2632a22e119f1e42203d144f34f0e212316001f0610a4863) qO mb ak aR)))&&((((chkTr (unpackSw oz) rJ rH ak b3)&&(chkTr (unpackSw 0x968172146933988452426c13c60417dd4d31da65935e29d71f42419930c2de) n6 nR ak a6))&&(chkTr (unpackSw 0x8a80c50b6883878465456c23c10417d24d11c764e34d89871141379e60d752) m5 nT ah a8))&&(chkTr (unpackSw 0x3dc45941b31e39d35a1411035625df5a14a45234e02c7289) 14176801600 m5 ak br)))&&((((br.all (fun a=>ah.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma EI:T jz INP_ALL 9 j5:=B mj (F (G (H lY))) EF EG
lemma EK:T jz INP_ALL 9 mv:=B kd (G (G (G lP))) EH (rootFree_reqMono (H (G (G lP))) EI)
lemma EM:T jz INP_ALL 9 oo:=B jK (F (G (G lP))) EJ (rootFree_reqMono (I (G (G lP))) EK)
lemma EO:T jz INP_ALL 9 lp:=B jS (H (H (H l3))) EL (rootFree_reqMono (G (H (G lP))) EM)
lemma EP:T jz INP_ALL 9 []:=B jP (H (F (H l3))) EN EO
lemma uH:X jz INP_ALL 9:=subRefuteFrom_of_rootFree EP
lemma rD:X qk INP_ALL 9:=U _ (H (H (G lP))) (Y 1786 uH)
lemma EQ:X rR aA 8:=U _ (F (H (G lP))) (Z (I (H (G lP))) zn)
lemma E2:T j7 aA 9 []:=N (G (F (G lP))) (E EQ J) (by decide +kernel)
lemma ER:X o6 af 4:=U _ (H (F (G lP))) (Z (I (I (F lO))) ux)
lemma zG:X nA af 6:=U _ (F (F (G lP))) (Z (H (G (G lV))) vj)
lemma ES:X 15032442894 af 6:=U _ (I (F (G lP))) (Z (I (F (G lO))) rq)
lemma vJ:X q4 ad 4:=U _ (G (I (G lP))) (Z (F (H (G lO))) rp)
lemma vK:X nv ad 7:=O (H (I (G lP))) (E rj (E vJ (E rr J))) (by decide +kernel)
lemma ET:X 49404182574 af 7:=U _ (F (I (G lP))) (Z (I (I (G lP))) vK)
lemma EU:X tZ af 9:=O (G (G (H lP))) (E (Y 4063 ql) (E ER (E yp (E zG (E ES (E y7 (E ET J))))))) (by decide +kernel)
lemma zH:X j7 ay 9:=U _ (H (G (H lP))) (Z (F (G (H lP))) EU)
lemma E0:T j7 bs 9 jO:=rootFree_of_subRefuteFrom _ (Z (I (G (H lP))) zH)
lemma EY:T j7 aq 9 jU:=N (G (H (H lP))) (E wo J) (by decide +kernel)
lemma EV:X rR aJ 8:=U _ (H (H (H lP))) (Z (F (F (I lO))) vw)
lemma EW:T j7 aJ 9 jA:=N (G (F (G lP))) (E EV J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EX:T j7 ah 9 j6:=N (F (H (H lP))) (E vc (E wy (E (Y 4091 vq) (E (Y 4091 s5) (E vl (E vm J)))))) (by decide +kernel)
lemma EZ:T j7 ah 9 jA:=B jZ (G (H (G lZ))) EW (rootFree_reqMono (I (H (H lP))) EX)
lemma E1:T j7 ah 9 jU:=B jK (H (H (G lZ))) EY (rootFree_reqMono (G (F (H lP))) EZ)
lemma E3:T j7 ah 9 jO:=B jP (H (F (H lP))) E0 E1
lemma E4:T j7 ah 9 []:=B jF (F (F (H lP))) E2 E3
lemma zI:X j7 ah 9:=subRefuteFrom_of_rootFree E4
lemma E9:X qL ao 9:=U _ (I (F (H lP))) (Z (G (I (H lP))) zI)
lemma tf:X 29451091995 INP_ALL 9:=U _ (H (I (H lP))) (Y 1786 uH)
lemma sf:X qM INP_ALL 8:=U _ (F (I (H lP))) (Y 1980 se)
lemma te:X t0 INP_ALL 8:=U _ (I (I (H lP))) (Y 3900 sf)
lemma sJ:X t1 INP_ALL 8:=U _ (G (G (F lP))) (Y 2934 te)
lemma tg:X 55616679987 INP_ALL 8:=U _ (H (G (F lP))) (Y 1013 sJ)
lemma Fa:X rg ao 8:=U _ (F (G (F lP))) (Z (H (F (I lT))) un)
lemma Fb:X 698784320 ao 8:=U _ (I (G (F lP))) (Z (H (G (I lX))) wH)
lemma sK:X nH INP_ALL 7:=U _ (G (H (F lP))) (Y 1777 rB)
lemma E5:X t4 ah 7:=O (H (H (F lP))) (E we J) (by decide +kernel)
lemma Fc:X 15445632 ao 7:=U _ (F (H (F lP))) (Z (I (H (F lP))) E5)
lemma E6:X pe ah 6:=U _ (G (F (F lP))) (Z (G (G (F lT))) we)
lemma E7:X t5 ah 7:=O (H (F (F lP))) (E E6 J) (by decide +kernel)
lemma Fd:X 11451072 ao 7:=U _ (F (F (F lP))) (Z (I (F (F lP))) E7)
lemma uI:X rS INP_ALL 7:=U _ (G (I (F lP))) (Y 2988 ql)
lemma vL:X 835129393 INP_ALL 7:=U _ (H (I (F lP))) (Y 2653 sK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:T jw ao 14 k9:=N (F (I (F lP))) (E E8 (E (Y 2047 sg) (E (Y 2047 uH) (E (Y 2047 rD) (E E9 (E (Y 2047 tf) (E (Y 2047 sJ) (E (Y 2047 tg) (E Fa (E wI (E wJ (E Fb (E (Y 2047 q6) (E (Y 2047 sK) (E Fc (E Fd (E (Y 2047 q0) (E (Y 2047 ql) (E (Y 2047 rB) (E (Y 2047 rC) (E (Y 2047 sI) (E (Y 2047 uI) (E (Y 2047 vL) (E (Y 2047 sG) (E (Y 2047 sH) (E (Y 2047 uF) (E (Y 2047 p8) (E (Y 2047 uA) (E (Y 2047 uC) (E (Y 2047 rx) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma Mb:T jw bR 14 [63,oL,lL,kK,mj,jP,kd,jZ,jK,jF]:=killP (I (I (F lP))) (Z (G (G (I lP))) vi)
lemma Fk:X mI ak 4:=U _ (H (G (I lP))) (Z (G (F (I lW))) sr)
lemma Fl:X 151032384 ak 4:=U _ (F (G (I lP))) (Z (I (G (I lT))) rn)
lemma Fm:X 9817030656 ak 4:=U _ (I (G (I lP))) (Z (I (I (F lO))) ux)
lemma Fo:X mA ak 4:=U _ (G (H (I lP))) (Z (F (G (G lT))) sn)
lemma Fp:X qN ak 4:=U _ (H (H (I lP))) (Z (G (G (H lZ))) wS)
lemma Fq:X 218157888 ak 6:=U _ (F (H (I lP))) (Z (G (H (F lT))) rj)
lemma Fr:X qO ak 6:=U _ (I (H (I lP))) (Z (G (H (F lT))) rj)
lemma Fs:X rJ ak 6:=U _ (G (F (I lP))) (Z (F (G (F lT))) vc)
lemma Ft:X n6 ak 6:=U _ (H (F (I lP))) (Z (G (F (F lT))) sV)
lemma xp:X m5 ah 8:=U _ (F (F (I lP))) (Z (I (F (I lT))) uo)
lemma Fu:X 14176801600 ak 8:=U _ (I (F (I lP))) (Z (G (I (I lP))) xp)
abbrev xq:List St:=(Rt kX 8878573312 gU ak q5 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11).flatMap (kidsL kX q5 0x820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fj:(Rt kX 8878573312 gU ak q5 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11).all (fun s=>!isGoalW 8878573312 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fi:(xq.take 16).all (Fn kX 8878573312 22754201664 q5 0x820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fh:(xq.drop 16).all (Fn kX 8878573312 22754201664 q5 0x820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:((((((((((chkTr (unpackSw 0x4a259f5e45614e352079c8998de85b7dd81a61a71b6db65b3104103cf34f0041040c304318a28a2491c9) 28353495040 pH INP_ALL c8)&&(chkTr (unpackSw 0x3231a46214a202045d8e12de75b5dc15a29d70f59010e21b50a0883507e21dc64a4d6056544) 26172555264 oU af bD))&&(chkTr (unpackSw 0x49f5a15e35644e052279989b8dd85e7da81c60d70f7516d264e6901031430c32892c9249) qE ng af aL))&&(checkNodeS ky 11005871872 21709824128 ju n1 0x8209249249628a4 9 gS))&&((((checkNodeS ky 11005871872 21709824128 ju ms 9168042098829476 9 gT)&&(af.all (fun a=>a==jK||au.contains a)))&&(chkTr (unpackSw oB) 31625172800 ky ak cJ))&&(cJ.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x4cb50954758a4885cc7dd81b85989c79a8de1ca2873513cd40d0450c110165c719) kx ky ak cJ)&&(checkNodeS kX 8878573312 22754201664 q5 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11 gU))&&(chkKill kX 11 14 dl))&&(dl.all (fun a=>ak.contains a))))&&((((chkTr (unpackSw 0x7a30051971d42562152932d861d311) mf mH aH bG)&&(chkKill mf 10 14 aH))&&(chkKill m3 10 14 aI))&&(chkTr (unpackSw nE) 153354249 mu ag bH)))&&(((((((chkTr (unpackSw nE) x9 m8 ag aP)&&(checkNodeS Bj 287571992 138412033 pF nD 141474 7 gV))&&(a2.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x70ca10b14c048089) m6 Bj aF bo))&&((((bo.all (fun a=>a2.contains a))&&(chkTr (unpackSw 0x55d51c49959b4da5de6db69d86382324b20b3d13910c5085) mt m6 aB bo))&&(bo.all (fun a=>aF.contains a)))&&(chkTr (unpackSw 0x20a46436042331f3a23e169c084516) qK nI aB bQ)))&&((((chkTr (unpackSw tF) nJ ox ad bN)&&(chkTr (unpackSw 0x5e350b55d4854d12e125b1831cf85e7867d27057466836d960164d0c10503cd) oH nJ aj cK))&&(cK.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8c77cb80c78888984a1530570980141150d674864968760b70c6ca2d41d521319729825644d35138d311) ln me al aX)))&&((((chkTr (unpackSw 0x82208469c20a516390) m6 mt aB bH)&&(bH.all (fun a=>aB.contains a)))&&(checkNodeS 30072111104 8593080320 21479030784 511 0 0 3 []))&&(chkTr (unpackSw 0x4e15205625a349f5e41c934f04365b) nn nn af bB))))&&(((((((checkNodeS mQ 10740565760 tz kk lM 9324771 8 gW)&&(chkTr (unpackSw lN) qP mQ aB en))&&(en.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x55d52348b4d15c56a260a6507447897cf8c31cd2c1442) ox mI aj aO))&&((((checkNodeS ke rh qQ ju lz 0x9618a59658e2 10 gX)&&(aB.all (fun a=>aj.contains a)))&&(chkKill ke 10 14 aB))&&(chkTr (unpackSw 0x4800710b14c0890ca) lj ke cL cM)))&&((((cM.all (fun a=>aB.contains a))&&(chkKill lj 10 14 cL))&&(checkNodeS jI lr lt jB nF 2209 11 gY))&&(chkTr (unpackSw 0x54551749d58b4d15e36c169d70764d75f84380b7878897cf8cb24628c1d23c2391412085106) mM jE aj a4)))&&((((checkNodeS jI lr lt jB nF A8 11 eo)&&(chkTr (unpackSw 0x5965d050454a4a24dc2a22cd20124719f1d989f8d18057dd71c74e6826d910414f0c14103cd) oc jE ap a4))&&(checkNodeS mh 8593227776 38663127040 m7 nD 141474 7 gZ))&&(chkTr (unpackSw 0x7595c115f4538cd2c76d955f0cd3c185324769950d09339f8012074c2060360585123423) ow mh az ep))))&&(((((((ep.all (fun a=>aq.contains a))&&(checkNodeS j7 oA nK ju 32 33 9 er))&&(chkTr (unpackSw 0x45a35e3db39931c41d8c27c68438017848856d96992d41d82552131962970c1081553513) qf lg an es))&&(es.all (fun a=>aF.contains a)))&&((((chkTr (unpackSw 0x39945d41b35a3dc31e81f8e389f69e7195075cb5894c854a48c20c287081145101) pj nI an bQ)&&(chkTr (unpackSw pY) pT pT ad bC))&&(chkTr (unpackSw 0x3d84564173133953540c66de24c864) pS pS ad ca))&&(checkNodeS 11980845 3555372 8425473 q9 lM 9054368 7 g0)))&&((((checkNodeS j7 oA nK ju lM 9050274 9 g1)&&(an.all (fun a=>ad.contains a)))&&(checkNodeS j7 oA nK ju nF 2340 9 g2))&&(chkTr (unpackSw 0x8cd7d980189384714f05b1150c974e7146c82d11d42151932972575d0596410) qL j7 ap et)))&&((((et.all (fun a=>ad.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma zJ:X 28353495040 INP_ALL 3:=U _ (G (G (G lQ))) (Y 488 wm)
lemma zK:X 26172555264 af 4:=U _ (H (G (G lQ))) (Z (G (H (G lW))) wq)
lemma zL:X qE af 4:=U _ (F (G (G lQ))) (Z (H (G (I lT))) sW)
lemma Fe:T ky au 9 []:=N (I (G (G lQ))) (E (Z (I (H (I lO))) sv) (E (Z (I (H (I lO))) xm) (E (Z (I (H (I lO))) rq) (E (Y 3551 zJ) (E (Z (I (H (I lO))) vv) (E (Z (I (H (I lO))) sw) (E (Z (I (H (I lO))) zK) (E (Z (I (H (I lO))) zL) (E (Z (I (H (I lO))) xl) (E vw J)))))))))) (by decide +kernel)
lemma Ff:T ky af 9 kN:=N (G (H (G lQ))) (E sv (E xm (E rq (E (Y 4063 zJ) (E vv (E sw (E zK (E zL (E xl J))))))))) (by decide +kernel)
lemma Fg:T ky af 9 []:=B jK (H (H (G lQ))) Fe Ff
lemma zM:X ky af 9:=subRefuteFrom_of_rootFree Fg
lemma Fv:X 31625172800 ak 9:=U _ (F (H (G lQ))) (Z (I (H (G lQ))) zM)
lemma Fw:X kx ak 9:=U _ (G (F (G lQ))) (Z (I (H (G lQ))) zM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:X kX ak 11:=O (H (F (G lQ))) (E zy (E xh (E wL (E zx (E uv (E zw (E zv (E zA (E zz (E zu (E Fk (E Fl (E Fm (E Fo (E Fp (E Fq (E Fr (E Fs (E Ft (E Fu (E Fv (E Fw J)))))))))))))))))))))) (expandR kX 8878573312 22754201664 q5 0x820820820820820820820820820820820 8 (Rt kX 8878573312 gU ak q5 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11) Fj (all_first xq (Fn kX 8878573312 22754201664 q5 0x820820820820820820820820820820820 10) 16 Fi Fh))
lemma Mc:T jw dl 14 [63,oL,lL,kK,kh,jP,kd,jZ,jK,jF]:=killP (F (F (G lQ))) (Z (I (F (G lQ))) uJ)
lemma Fx:X mf aH 10:=U _ (G (I (G lQ))) (Z (G (F (H lW))) wr)
lemma Md:T jw aH 14 [63,oL,lL,mj,kh,jP,kd,jZ,jK,jF]:=killP (H (I (G lQ))) Fx
lemma Me:T jw aI 14 [63,oL,kK,mj,kh,jP,kd,jZ,jK,jF]:=killP (F (I (G lQ))) yx
lemma zN:X 153354249 ag 4:=U _ (I (I (G lQ))) (Z (G (F (H lO))) wv)
lemma zO:X x9 ag 4:=U _ (G (G (H lQ))) (Z (F (H (G lO))) rp)
lemma Fy:X Bj a2 7:=O (H (G (H lQ))) (E (Z (F (G (H lQ))) s7) (E (Z (F (G (H lQ))) zN) (E (Z (F (G (H lQ))) zO) J))) (by decide +kernel)
lemma xr:X m6 aF 7:=U _ (I (G (H lQ))) (Z (G (H (H lQ))) Fy)
lemma zP:X mt aB 7:=U _ (H (H (H lQ))) (Z (F (H (H lQ))) xr)
lemma zS:X qK aB 6:=U _ (I (H (H lQ))) (Z (H (H (F l3))) w8)
lemma xt:X nJ ad 4:=U _ (G (F (H lQ))) (Z (G (G (H lZ))) wS)
lemma xu:X oH aj 4:=U _ (H (F (H lQ))) (Z (F (F (H lQ))) xt)
lemma zT:X ln al 4:=U _ (I (F (H lQ))) (Z (F (G (G lU))) so)
lemma FA:X m6 aB 7:=U _ (G (I (H lQ))) (Z (H (I (H lQ))) zP)
lemma zQ:X 30072111104 au 3:=O (F (I (H lQ))) J (by decide +kernel)
lemma Fz:X nn af 4:=U _ (I (I (H lQ))) (Z (G (H (H lV))) sY)
lemma zR:X mQ au 8:=O (G (G (F lQ))) (E (Z (I (H (I lO))) sv) (E (Z (I (H (I lO))) vv) (E zQ (E (Z (I (H (I lO))) Fz) J)))) (by decide +kernel)
lemma FB:X qP aB 8:=U _ (H (G (F lQ))) (Z (F (G (F lQ))) zR)
lemma FC:X ox aj 4:=U _ (I (G (F lQ))) (Z (G (F (I lW))) sr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xv:X ke aB 10:=O (G (H (F lQ))) (E zP (E zS (E (Z (H (H (F lQ))) xu) (E (Z (I (G (F l3))) zT) (E (Z (I (G (F l3))) w7) (E FA (E FB (E (Z (H (H (F lQ))) FC) J)))))))) (by decide +kernel)
lemma Mf:T jw aB 14 [63,lL,kK,mj,kh,jP,kd,jZ,jK,jF]:=killP (F (H (F lQ))) xv
lemma FD:X lj cL 10:=U _ (I (H (F lQ))) (Z (G (F (F lQ))) xv)
lemma Mg:T jw cL 14 [oL,lL,kK,mj,kh,jP,kd,jZ,jK,jF]:=killP (H (F (F lQ))) FD
lemma Gg:T jI ao 11 []:=N (F (F (F lQ))) (E yW (E wJ J)) (by decide +kernel)
lemma zU:X mM aj 9:=U _ (I (F (F lQ))) (Z (I (I (H lX))) uy)
lemma Ge:T jI aj 11 jO:=N (G (I (F lQ))) (E zU (E wE J)) (by decide +kernel)
lemma xx:X oc ap 9:=U _ (H (I (F lQ))) (Z (I (I (H lX))) uy)
lemma FE:X mh aq 7:=O (F (I (F lQ))) (E (Z (H (H (F lV))) vl) (E (Z (H (H (F lV))) yr) (E (Z (H (H (F lV))) su) J))) (by decide +kernel)
lemma zV:X ow az 7:=U _ (I (I (F lQ))) (Z (G (G (I lQ))) FE)
lemma FO:T j7 az 9 []:=N (H (G (I lQ))) (E zV J) (by decide +kernel)
lemma FM:T j7 aC 9 jO:=N (G (H (H lP))) (E xc J) (by decide +kernel)
lemma FK:T j7 ar 9 kV:=rootFree_of_subRefuteFrom _ (Z (F (H (H l5))) zH)
lemma FF:X qf an 6:=U _ (F (G (I lQ))) (Z (I (G (I lQ))) zo)
lemma FG:X pj an 6:=U _ (G (H (I lQ))) (Z (H (H (F l3))) w8)
lemma vM:X pT ad 4:=U _ (H (H (I lQ))) (Z (F (F (H lV))) vm)
lemma xw:X pS ad 4:=U _ (F (H (I lQ))) (Z (G (F (H lV))) vl)
lemma FH:X 11980845 ad 7:=O (I (H (I lQ))) (E s6 (E vJ (E vM (E xw J)))) (by decide +kernel)
lemma FI:T j7 an 9 jA:=N (G (F (I lQ))) (E FF (E FG (E (Z (H (F (I lQ))) FH) (E (Z (H (F (I lQ))) zf) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FJ:T j7 ad 9 j6:=N (F (F (I lQ))) (E vM (E uu J)) (by decide +kernel)
lemma FL:T j7 ad 9 jA:=B jZ (H (G (G lO))) FI (rootFree_reqMono (I (H (H lP))) FJ)
lemma FN:T j7 ad 9 kV:=B jP (I (H (I lT))) FK FL
lemma FP:T j7 ad 9 jO:=B jK (F (F (I lW))) FM FN
lemma FQ:T j7 ad 9 []:=B jF (I (I (F lU))) FO FP
lemma zW:X j7 ad 9:=subRefuteFrom_of_rootFree FQ
lemma zX:X qL ap 9:=U _ (I (F (I lQ))) (Z (G (I (I lQ))) zW)
abbrev xz:List St:=(Rq jI lr hC INP_ALL jL jB 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11).flatMap (kidsL jI jB 0x820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FW:(Rq jI lr hC INP_ALL jL jB 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11).all (fun s=>!isGoalW lr s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FV:(xz.take 39).all (Fn jI lr lt jB 0x820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FU:(xz.drop 39).all (Fn jI lr lt jB 0x820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:((((((((((checkNodeS jI lr lt jB nF A8 11 g3)&&(chkTr (unpackSw 0x3de45d41c31a39935b0c61450020825585d74945146e476372262069f66124c2cb188208) mi tG ag eu))&&(eu.all (fun a=>ag.contains a)))&&(checkNodeS jI lr lt jB 32 33 11 g4))&&((((chkTr (unpackSw 0x8a482435a41e31939d3dc45b1c22861812052442c371b69e0541180130970d6155) 63250345658 ks ak cv)&&(checkNodeS jI lr lt jB 32 32 11 g5))&&(chkTr (unpackSw p4) ky mi al cN))&&(cN.all (fun a=>ag.contains a))))&&((((checkNodeS jI lr lt jB 32 33 11 dS)&&(chkTr (unpackSw 0x88e79a8028548c831d3853d744b19e2062586816d30d5) ny nr ai bM))&&(chkTr (unpackSw 0x1da4da2de5de29d59d25c55c19949921b51b) 54526156850 ny ai ev))&&(ev.all (fun a=>ai.contains a))))&&((((checkNodeS jI lr lt jB 32 34 11 g6)&&(chkTr (unpackSw 0x461060847d278d88e8d181084f1d118d2922ce20f2503904d859851665e71e69c) 62277267072 nr ah bM))&&(checkNodeS jI lr lt jB 32 34 11 ew))&&(checkNodeS jI lr lt jB 32 34 11 dm)))&&(((((((chkTr (unpackSw nB) mM ky INP_ALL ex)&&(chkTr (unpackSw 0x8243921c22851812062442c369e518) mi ky INP_ALL ex))&&(chkTr (unpackSw 0x81b0c585d55724b6e33d10417d94d31c765f34d8de) t6 mM INP_ALL g7))&&(chkTr (unpackSw 0x8b20569139d82351700c18661231e7a44980ca6d004864e) oc t6 INP_ALL g8))&&((((chkTr (unpackSw 0x3c10cd5538596df24738381b40210e59489a7202884468de) t7 qM INP_ALL ek)&&(chkTr (unpackSw 0x15204e08f00d1110d02d21ce20f18d291250) o7 t7 INP_ALL g9))&&(chkTr (unpackSw 0x40d89f4c85095cc58748b54a04808914c10b0070ca719287) t8 o7 INP_ALL hk))&&(chkTr (unpackSw p4) Bk qg INP_ALL df)))&&((((chkTr (unpackSw oC) 61069069824 Bk INP_ALL dj)&&(chkTr (unpackSw mZ) 939757056 nN INP_ALL bZ))&&(chkTr (unpackSw 0x41010428a59671c8a2) 174762 sk INP_ALL cs))&&(chkTr (unpackSw tI) Bl rO INP_ALL dZ)))&&((((chkTr (unpackSw oC) 63250345600 t8 INP_ALL hB)&&(checkNodeS jI lr lt jB 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11 hC))&&(jL.all (fun r=>[kh,63,oL,lL,mj,kd,jZ,jK,jS,jF].contains r)))&&(jR.all (fun r=>[lL,63,oL,mj,kd,jZ,jK,jS,jF].contains r)))))&&(((((((j3.all (fun r=>[kd,63,oL,mj,jZ,jK,jS,jF].contains r))&&(kg.all (fun r=>[oL,63,mj,jZ,jK,jS,jF].contains r)))&&(km.all (fun r=>[mj,63,jZ,jK,jS,jF].contains r)))&&(chkTr (unpackSw oB) 66521915261 jI INP_ALL ar))&&((((checkNodeS jJ lu lv jC 32 32 11 hE)&&(checkNodeS jJ lu lv jC 32 32 11 ey))&&(checkNodeS j1 pJ oS kS 32 32 9 cG))&&(checkNodeS j1 pJ oS kS 32 33 9 er)))&&((((checkNodeS j1 pJ oS kS 32 32 9 dQ)&&(chkTr (unpackSw 0x5554d86db65e84f81078d8917d28ce25020f18d2911ce2d23cf3520c3046) t9 mg ad bn))&&(chkTr (unpackSw 0x19f01f1e44d804c7c665e35222251608a80469c3902465580e484c6de3d22e41642a3123) 44722028544 qj INP_ALL dk))&&(checkNodeS j1 pJ oS kS ld 2509947685156 9 hG)))&&((((kV.all (fun r=>[jF,jK].contains r))&&(chkTr (unpackSw 0x54948f59b4c35e16cc6a161271e64676484b7918a47c524720f18d2921c12d13c138330e4063424450c2106) le j1 ae bS))&&(bS.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6987557136166546d75065c35814844c254539240d31008620c28718a82489f7a2) ri Bb ag ez))))&&(((((((ez.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x8410620a28c31935a39c3db41e45d5165988228a4) 886046772 ri ag bT))&&(bT.all (fun a=>ag.contains a)))&&(chkTr (unpackSw tO) nU nA INP_ALL dn))&&((((chkTr (unpackSw 0x8c27c680378188584475a2c85d444e) me me ag aX)&&(checkNodeS mD 2416967732 56485216258 kl lM 8534179 8 hH))&&(chkTr (unpackSw 0x1090030db08f06115540730f3d935f45370b6096cb6876637578887a18488d428a2d6596495) 57996438912 mD ae bU))&&(bU.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x46335d3d738b3058e07da85480878289d75a6d868c6062c82551831420d35d4) 15978240 rQ ae bP)&&(chkTr (unpackSw 0x7a17cf8558038898db00304d0d31071591891d12572dd4954d05dc60f64e6d068d71174e352) nl nm ae cl))&&(chkTr (unpackSw 0x1030210cf09b04915541b3233db39d34b4576226db64a7568a18617c78d32892492d4595555) o6 mJ ae aO))&&(chkTr (unpackSw 0x950d6054117013158) lE o6 ae eA)))&&((((eA.all (fun a=>ae.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma Gc:T jI ap 11 kQ:=N (G (G (G lR))) (E xx (E zX J)) (by decide +kernel)
lemma Ga:T jI ae 11 kq:=N (G (I (F lQ))) (E yX (E wG J)) (by decide +kernel)
lemma vN:X mi ag 9:=U _ (H (G (G lR))) (Z (F (G (G lR))) wB)
lemma F8:T jI ag 11 j2:=N (I (G (G lR))) (E vN J) (by decide +kernel)
lemma FR:X 63250345658 ak 10:=U _ (G (H (G lR))) (Z (G (F (G lZ))) y9)
lemma F6:T jI ak 11 ll:=N (H (H (G lR))) (E FR J) (by decide +kernel)
lemma zY:X ky al 9:=U _ (F (H (G lR))) (Z (I (H (G lR))) vN)
lemma F4:T jI al 11 km:=N (G (F (G lR))) (E zY J) (by decide +kernel)
lemma zZ:X ny ai 8:=U _ (H (F (G lR))) (Z (I (I (F lX))) sx)
lemma FT:X 54526156850 ai 8:=U _ (F (F (G lR))) (Z (I (F (G lR))) zZ)
lemma F2:T jI ai 11 kg:=N (G (I (G lR))) (E FT J) (by decide +kernel)
lemma xy:X 62277267072 ah 8:=U _ (H (I (G lR))) (Z (I (I (F lX))) sx)
lemma F0:T jI ah 11 j3:=N (F (I (G lR))) (E xy J) (by decide +kernel)
lemma FY:T jI af 11 jR:=N (I (I (G lR))) (E sx J) (by decide +kernel)
lemma th:X mM INP_ALL 8:=U _ (G (G (H lR))) (Y 1974 rz)
lemma uK:X mi INP_ALL 8:=U _ (H (G (H lR))) (Y 1974 rz)
lemma sL:X t6 INP_ALL 8:=U _ (F (G (H lR))) (Y 1973 th)
lemma tk:X oc INP_ALL 8:=U _ (I (G (H lR))) (Y 1909 sL)
lemma ti:X t7 INP_ALL 8:=U _ (G (H (H lR))) (Y 3900 sf)
lemma tj:X o7 INP_ALL 8:=U _ (H (H (H lR))) (Y 2553 ti)
lemma sh:X t8 INP_ALL 8:=U _ (F (H (H lR))) (Y 2556 tj)
lemma z3:X Bk INP_ALL 4:=U _ (I (H (H lR))) (Y 3221 vy)
lemma FX:X 61069069824 INP_ALL 4:=U _ (G (F (H lR))) (Y 1430 z3)
lemma z4:X 939757056 INP_ALL 5:=U _ (H (F (H lR))) (Y 3598 rk)
lemma z5:X 174762 INP_ALL 4:=U _ (F (F (H lR))) (Y 3207 sy)
lemma z6:X Bl INP_ALL 4:=U _ (I (F (H lR))) (Y 2844 wO)
lemma sM:X 63250345600 INP_ALL 8:=U _ (G (I (H lR))) (Y 3510 sh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FZ:T jI INP_ALL 11 jL:=N (H (I (H lR))) (E q2 (E th (E uK (E rz (E tk (E q0 (E sh (E z3 (E FX (E sE (E z4 (E z5 (E sd (E vn (E z6 (E vo (E sy (E sM J)))))))))))))))))) (expandR jI lr lt jB 0x820820820820820820820820820 8 (Rq jI lr hC INP_ALL jL jB 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11) FW (all_first xz (Fn jI lr lt jB 0x820820820820820820820820820 10) 39 FV FU))
lemma F1:T jI INP_ALL 11 jR:=B kh (I (G (H lY))) FY (rootFree_reqMono (F (I (H lR))) FZ)
lemma F3:T jI INP_ALL 11 j3:=B lL (H (G (H lY))) F0 (rootFree_reqMono (I (I (H lR))) F1)
lemma F5:T jI INP_ALL 11 kg:=B kd (G (G (G lP))) F2 (rootFree_reqMono (G (G (F lR))) F3)
lemma F7:T jI INP_ALL 11 km:=B oL (I (F (I l5))) F4 (rootFree_reqMono (H (G (F lR))) F5)
lemma F9:T jI INP_ALL 11 ll:=B mj (F (G (H lY))) F6 (rootFree_reqMono (F (G (F lR))) F7)
lemma Gb:T jI INP_ALL 11 j2:=B 63 (I (F (I lY))) F8 F9
lemma Gd:T jI INP_ALL 11 kq:=B jZ (I (H (H l3))) Ga Gb
lemma Gf:T jI INP_ALL 11 kQ:=B jK (F (G (G lP))) Gc Gd
lemma Gh:T jI INP_ALL 11 jO:=B jS (H (H (H l3))) Ge Gf
lemma Gi:T jI INP_ALL 11 []:=B jF (F (F (H l3))) Gg Gh
lemma tm:X jI INP_ALL 11:=subRefuteFrom_of_rootFree Gi
lemma sQ:X 66521915261 INP_ALL 11:=U _ (I (G (F lR))) (Y 4023 tm)
lemma G5:T jJ ao 11 []:=N (G (H (F lR))) (E yY J) (by decide +kernel)
lemma G3:T jJ aj 11 jO:=N (H (H (F lR))) (E wF J) (by decide +kernel)
lemma Go:T j1 aC 9 []:=N (F (H (F lR))) (E xc J) (by decide +kernel)
lemma Gm:T j1 az 9 kN:=N (I (H (F lR))) (E zV J) (by decide +kernel)
lemma Gk:T j1 ar 9 kV:=N (G (F (F lR))) (E yV J) (by decide +kernel)
lemma z7:X t9 ad 7:=U _ (H (F (F lR))) (Z (I (H (G l5))) td)
lemma Gj:X 44722028544 INP_ALL 4:=U _ (F (F (F lR))) (Y 474 vH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gl:T j1 ad 9 jA:=N (I (F (F lR))) (E uu (E sq (E wD (E s6 (E u9 (E z7 (E (Y 4087 Gj) J))))))) (by decide +kernel)
lemma Gn:T j1 ad 9 kV:=B jP (I (H (I lT))) Gk Gl
lemma Gp:T j1 ad 9 kN:=B jF (I (I (F lU))) Gm (rootFree_reqMono (G (I (F lR))) Gn)
lemma Gq:T j1 ad 9 []:=B jK (F (F (I lW))) Go Gp
lemma vO:X j1 ad 9:=subRefuteFrom_of_rootFree Gq
lemma uL:X le ae 9:=U _ (H (I (F lR))) (Z (F (I (F lR))) vO)
lemma vQ:X ri ag 4:=U _ (I (I (F lR))) (Z (G (G (I lR))) yC)
lemma Gr:X 886046772 ag 4:=U _ (H (G (I lR))) (Z (F (G (I lR))) vQ)
lemma z8:X nU INP_ALL 5:=U _ (I (G (I lR))) (Y 2476 rA)
lemma Gs:X me ag 4:=U _ (G (H (I lR))) (Z (F (G (G lU))) so)
lemma vR:X mD ag 8:=O (H (H (I lR))) (E Gr (E (Y 4094 z8) (E Gs (E vF J)))) (by decide +kernel)
lemma tn:X 57996438912 ae 8:=U _ (F (H (I lR))) (Z (I (H (I lR))) vR)
lemma uM:X 15978240 ae 6:=U _ (G (F (I lR))) (Z (G (G (I lZ))) w2)
lemma tp:X nl ae 6:=U _ (H (F (I lR))) (Z (F (G (F lO))) wx)
lemma z9:X o6 ae 4:=U _ (F (F (I lR))) (Z (F (G (H lO))) s7)
lemma vS:X lE ae 4:=U _ (I (F (I lR))) (Z (G (I (I lR))) z9)
abbrev xD:List St:=(Rt jx kO ic aI js jF 38143408417 10).flatMap (kidsL jx js jF 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma He:(Rt jx kO ic aI js jF 38143408417 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hd:(xD.take 20).all (Fn jx kO kP js jF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hc:(xD.drop 20).all (Fn jx kO kP js jF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:((((((((((checkNodeS od 10740713216 55847790720 js ld 2582962387040 10 hI)&&(chkTr (unpackSw oD) od od ap bV))&&(bV.all (fun a=>ae.contains a)))&&(checkNodeS jJ lu lv jC nF 2081 11 hJ))&&((((checkNodeS jJ lu lv jC nF 2081 11 hO)&&(checkNodeS jJ lu lv jC 32 34 11 ci))&&(chkTr (unpackSw 0x8988467d278c81e11605000a09c41430839a2d82972561d419721d7587136d6654617697595) jE mi ap cN))&&(chkTr (unpackSw 0x1818c31e4866127a405435a09539b0d63dc11741d) ua jE ap eB)))&&((((eB.all (fun a=>ap.contains a))&&(chkTr (unpackSw 0x4e17e26641e206335f48f7906121900118166982160978847062848dc2dc84a) oc ua al eC))&&(eC.all (fun a=>ap.contains a)))&&(checkNodeS jJ lu lv jC 32 33 11 hQ)))&&((((checkNodeS ku oe og jN 32 34 10 dh)&&(chkTr (unpackSw 0x54850948b58a4c75cc6da61d71a8607a38a024e20f1912901cd2d23d130e40e0c2005102) oQ ni aG aM))&&(checkNodeS ku oe og jN 32 34 10 hU))&&(chkTr (unpackSw oh) 32723435520 nf aj a7)))&&(((((((checkNodeS ku oe og jN 32 33 10 hV)&&(checkNodeS ub 10737566464 39728494784 0x3fffffffffffff 32 32 9 hW))&&(chkTr (unpackSw 0x4cc50a54958748b5c87d281084f88d7918ce04608410165e69c719) 66588499968 ub an eD))&&(eD.all (fun a=>aF.contains a)))&&((((checkNodeS ku oe og jN 32 32 10 hX)&&(chkTr (unpackSw o4) ob nz aC cF))&&(checkNodeS ku oe og jN 32 33 10 hY))&&(chkTr (unpackSw 0x3517dd81b8de89a79985c4d705a09b15e11d0190dc65d1cb) 886259712 nA INP_ALL dn)))&&((((checkNodeS ku oe og jN n1 0x8e39249249658a2 10 hZ)&&(jM.all (fun r=>[jK,kd,jZ,jS,jF].contains r)))&&(kG.all (fun r=>[jZ,kd,jS,jF].contains r)))&&(checkNodeS jJ lu lv jC 32 32 11 h5)))&&((((checkNodeS jJ lu lv jC 32 34 11 ew)&&(checkNodeS jJ lu lv jC 32 34 11 dm))&&(chkTr (unpackSw mX) 374867328 rN INP_ALL dY))&&(chkTr (unpackSw 0x5a15e35225644a04df2a22e122426319f1e089b8dd81c85e79a7d910314308400240f44f39030e) 15270936576 oZ INP_ALL dg))))&&(((((((checkNodeS jJ lu lv jC 0x20820820820820820820820820820 0x269a69669669a59638a28a28a28e6 11 h6)&&(jG.all (fun r=>[kh,oL,lL,kK,mj,kd,jZ,jK,jS,jF].contains r)))&&(jQ.all (fun r=>[lL,oL,kK,mj,kd,jZ,jK,jS,jF].contains r)))&&(jT.all (fun r=>[kK,oL,mj,kd,jZ,jK,jS,jF].contains r)))&&((((chkTr (unpackSw jV) 51266911168 jJ INP_ALL bE)&&(chkTr (unpackSw 0x4d150554b49d5e37cf80384988579b8c31d220624c28519e2c33823d231a44208401c69c6de) ml oy aj cw))&&(checkNodeS qR 10739778048 1074266304 m7 32 32 5 h7))&&(chkTr (unpackSw 0x4d050a5844a25dc7cf80984a8837898db1cd2072812d938d40245a08115d699) n5 qR ap cO)))&&((((cO.all (fun a=>ad.contains a))&&(checkNodeS nx v9 22552875008 kk nD 145506 7 h8))&&(checkNodeS jy mz mo jD 32 32 8 h9))&&(checkNodeS o8 8593344256 22552772672 kk 32 32 5 ia)))&&((((chkTr (unpackSw 0x3a24644233603e131f69c51620a084) lE lE af bj)&&(checkNodeS jy mz mo jD jF 39217670435 8 ib))&&(chkTr (unpackSw 0x7d988d8078538c135d38b3d74451db2552c36d47420d8) jy jy ay cP))&&(cP.all (fun a=>af.contains a)))))&&(((((((chkTr (unpackSw 0x4c848b7a361d1970053115095cc54a) jy jy aj eE)&&(eE.all (fun a=>ay.contains a)))&&(chkTr (unpackSw 0x55d50b4854e35d16d968760170565f74d85f8087828ce2412011842851c22d03c43813034053424410c3006) 20406154432 nh aj bz))&&(checkNodeS jx kO kP js jF 38143408417 10 ic))&&((((aI.all (fun a=>ah.contains a))&&(checkNodeS jx kO kP js 32 32 10 dp))&&(chkTr (unpackSw 0x1ce20f25029118d2d2) 3222024192 pC ad bt))&&(checkNodeS mF 2148812032 22553374912 kl mG 579746019 8 ie)))&&((((checkNodeS jy mz mo jD 0 0 8 [])&&(chkTr (unpackSw 0x5875cc50954a48b4c889f71910140d) oH oH al bL))&&(checkNodeS uc 8593082112 21479030784 pF 0 0 4 []))&&(chkTr (unpackSw 0x5556db84f81078d8917ce8d22490c3) 7456512 uc aw cQ)))&&((((cQ.all (fun a=>aF.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sN:X od ae 10:=O (G (G (G lS))) (E uL (E tn (E uM (E tp (E (Y 3839 rA) (E r3 (E vS J))))))) (by decide +kernel)
lemma Aa:X od ap 10:=U _ (H (G (G lS))) (Z (F (G (G lS))) sN)
lemma G1:T jJ ap 11 kQ:=N (I (G (G lS))) (E xx (E Aa J)) (by decide +kernel)
lemma GZ:T jJ ae 11 kq:=N (G (H (G lS))) (E wG (E sN J)) (by decide +kernel)
lemma GX:T jJ ai 11 j2:=N (H (H (F lR))) (E yZ J) (by decide +kernel)
lemma GV:T jJ ak 11 jM:=N (H (H (G lS))) (E wL J) (by decide +kernel)
lemma Ab:X jE ap 9:=U _ (F (H (G lS))) (Z (I (H (G lR))) vN)
lemma Ac:X ua ap 9:=U _ (I (H (G lS))) (Z (G (F (G lS))) Ab)
lemma Gt:X oc al 9:=U _ (H (F (G lS))) (Z (F (F (G lS))) Ac)
lemma GT:T jJ al 11 kJ:=N (I (F (G lS))) (E Gt J) (by decide +kernel)
lemma GG:T ku az 10 []:=N (G (I (G lS))) (E zp J) (by decide +kernel)
lemma Gu:X oQ aG 7:=U _ (H (I (G lS))) (Z (G (I (H lU))) up)
lemma GE:T ku aG 10 jO:=N (F (I (G lS))) (E Gu J) (by decide +kernel)
lemma Ad:X 32723435520 aj 8:=U _ (I (I (G lS))) (Z (H (F (I lT))) un)
lemma GC:T ku aH 10 kU:=N (G (G (H lS))) (E (Z (I (F (F lW))) Ad) J) (by decide +kernel)
lemma Gv:X ub aF 9:=O (H (G (H lS))) (E w9 J) (by decide +kernel)
lemma Ae:X 66588499968 an 9:=U _ (F (G (H lS))) (Z (I (G (H lS))) Gv)
lemma GA:T ku an 10 jY:=N (G (H (H lS))) (E Ae J) (by decide +kernel)
lemma Gw:X ob aC 8:=U _ (H (H (H lS))) (Z (H (F (F l3))) w9)
lemma Gy:T ku aC 10 kG:=N (F (H (H lS))) (E Gw J) (by decide +kernel)
lemma Gx:X 886259712 INP_ALL 5:=U _ (I (H (H lS))) (Y 2476 rA)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gz:T ku ad 10 jM:=N (G (F (H lS))) (E (Y 4087 ql) (E ss (E xw (E sY (E (Y 4087 r7) (E (Y 4087 ro) (E (Y 4087 vx) (E (Y 4087 Gx) (E wi (E vf J)))))))))) (by decide +kernel)
lemma GB:T ku ad 10 kG:=B jK (F (F (I lW))) Gy (rootFree_reqMono (H (F (H lS))) Gz)
lemma GD:T ku ad 10 jY:=B jZ (H (G (G lO))) GA (rootFree_reqMono (F (F (H lS))) GB)
lemma GF:T ku ad 10 kU:=B jS (G (I (F lU))) GC (rootFree_reqMono (H (I (F lU))) GD)
lemma GH:T ku ad 10 jO:=B kd (F (I (F lU))) GE GF
lemma GI:T ku ad 10 []:=B jF (I (I (F lU))) GG GH
lemma xA:X ku ad 10:=subRefuteFrom_of_rootFree GI
lemma GR:T jJ ad 11 kA:=N (I (F (H lS))) (E xA J) (by decide +kernel)
lemma GP:T jJ ah 11 jT:=N (G (I (H lS))) (E xy J) (by decide +kernel)
lemma GM:T jJ af 11 jQ:=N (H (I (H lS))) (E sx J) (by decide +kernel)
lemma GJ:X 374867328 INP_ALL 4:=U _ (F (I (H lS))) (Y 476 wN)
lemma GK:X 15270936576 INP_ALL 4:=U _ (I (I (H lS))) (Y 1386 rl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GN:T jJ INP_ALL 11 jG:=N (G (G (F lS))) (E sd (E ql (E tk (E sf (E sM (E sh (E rz (E se (E q0 (E r7 (E ro (E wO (E zF (E qb (E ry (E rk (E vz (E GJ (E GK J))))))))))))))))))) (by decide +kernel)
lemma GQ:T jJ INP_ALL 11 jQ:=B kh (I (G (H lY))) GM (rootFree_reqMono (H (G (F lS))) GN)
lemma GS:T jJ INP_ALL 11 jT:=B lL (H (G (H lY))) GP (rootFree_reqMono (F (G (F lS))) GQ)
lemma GU:T jJ INP_ALL 11 kA:=B kK (I (I (G lY))) GR (rootFree_reqMono (I (G (F lS))) GS)
lemma GW:T jJ INP_ALL 11 kJ:=B oL (I (F (I l5))) GT GU
lemma GY:T jJ INP_ALL 11 jM:=B mj (F (G (H lY))) GV GW
lemma G0:T jJ INP_ALL 11 j2:=B kd (G (G (G lP))) GX GY
lemma G2:T jJ INP_ALL 11 kq:=B jZ (I (H (H l3))) GZ G0
lemma G4:T jJ INP_ALL 11 kQ:=B jK (F (G (G lP))) G1 G2
lemma G6:T jJ INP_ALL 11 jO:=B jS (H (H (H l3))) G3 G4
lemma G7:T jJ INP_ALL 11 []:=B jF (F (F (H l3))) G5 G6
lemma tq:X jJ INP_ALL 11:=subRefuteFrom_of_rootFree G7
lemma tx:X 51266911168 INP_ALL 11:=U _ (G (H (F lS))) (Y 4030 tq)
lemma uN:X ml aj 8:=U _ (H (H (F lS))) (Z (I (G (H lZ))) wT)
lemma xB:X qR ad 5:=O (F (H (F lS))) (E sT J) (by decide +kernel)
lemma Af:X n5 ap 5:=U _ (I (H (F lS))) (Z (G (F (F lS))) xB)
lemma Ag:X nx au 7:=O (H (F (F lS))) (E (Z (G (F (I lO))) wz) (E (Z (G (F (I lO))) Af) (E zQ J))) (by decide +kernel)
lemma G9:T jy au 8 []:=N (F (F (F lS))) (E Ag J) (by decide +kernel)
lemma tr:X o8 INP_ALL 5:=O (I (F (F lS))) (E rl J) (by decide +kernel)
lemma G8:X lE af 4:=U _ (G (I (F lS))) (Z (F (F (H lO))) su)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:T jy af 8 kN:=N (H (I (F lS))) (E sw (E (Y 4063 y4) (E (Y 4063 tr) (E G8 (E sB (E (Y 4063 vA) J)))))) (by decide +kernel)
lemma Hb:T jy af 8 []:=B jK (H (H (G lQ))) G9 Ha
lemma xC:X jy af 8:=subRefuteFrom_of_rootFree Hb
lemma Ah:X jy ay 8:=U _ (F (I (F lS))) (Z (I (I (F lS))) xC)
lemma ts:X jy aj 8:=U _ (G (G (I lS))) (Z (H (G (I lS))) Ah)
lemma Ai:X 20406154432 aj 6:=U _ (F (G (I lS))) (Z (F (G (H lU))) vf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HL:T jx aI 10 []:=N (I (G (I lS))) (E (Z (G (H (I lS))) vD) (E (Y 3067 q2) (E (Y 3067 p8) (E (Z (H (H (F lX))) uN) (E (Z (H (H (F lX))) ts) (E (Z (H (H (F lX))) Ai) J)))))) (expandR jx kO kP js jF 7 (Rt jx kO ic aI js jF 38143408417 10) He (all_first xD (Fn jx kO kP js jF 9) 20 Hd Hc))
lemma Hw:T jx aG 10 []:=N (H (H (I lS))) (E (Z (H (H (H l5))) vg) J) (by decide +kernel)
lemma Aj:X 3222024192 ad 4:=U _ (F (H (I lS))) (Z (G (H (G lT))) sT)
lemma vV:X mF ad 8:=O (I (H (I lS))) (E Aj (E rr (E rn (E sT (E (Y 4087 qb) J))))) (by decide +kernel)
lemma Hn:T jy aJ 8 []:=N (G (F (I lS))) J (by decide +kernel)
lemma Ak:X oH al 4:=U _ (H (F (I lS))) (Z (F (G (I lO))) rr)
lemma Hf:X uc aF 4:=O (F (F (I lS))) J (by decide +kernel)
lemma Al:X 7456512 aw 4:=U _ (I (F (I lS))) (Z (G (I (I lS))) Hf)
abbrev rF:List St:=(Rq jx kO im ad lI js pv 0x259659659248e3861 10).flatMap (kidsL jx js pv 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:(Rq jx kO im ad lI js pv 0x259659659248e3861 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:(rF.take 34).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:((rF.drop 34).take 38).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:((rF.drop 72).take 28).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:((rF.drop 100).take 33).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:(rF.drop 133).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
abbrev oK:List St:=(Rt jx kO iu ap js pv 0x259659659249238a1 10).flatMap (kidsL jx js pv 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H3:(Rt jx kO iu ap js pv 0x259659659249238a1 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H2:(oK.take 40).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H1:((oK.drop 40).take 10).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H0:((oK.drop 50).take 11).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HZ:((oK.drop 61).take 27).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY:((oK.drop 88).take 17).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX:((oK.drop 105).take 27).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HW:((oK.drop 132).take 9).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HV:((oK.drop 141).take 10).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HU:((oK.drop 151).take 22).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HT:((oK.drop 173).take 5).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HS:((oK.drop 178).take 14).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HR:((oK.drop 192).take 9).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HQ:((oK.drop 201).take 10).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HP:(oK.drop 211).all (Fn jx kO kP js pv 9)=true:=by decide +kernel
abbrev xK:List St:=(Rq jx kO iv aI kD js jF 38143936609 10).flatMap (kidsL jx js jF 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H6:(Rq jx kO iv aI kD js jF 38143936609 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H5:(xK.take 20).all (Fn jx kO kP js jF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H4:(xK.drop 20).all (Fn jx kO kP js jF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:((((((((((checkNodeS jy mz mo jD nF 2275 8 ig)&&(aw.all (fun a=>al.contains a)))&&(checkNodeS jy mz mo jD 32 33 8 ii))&&(ax.all (fun a=>af.contains a)))&&((((checkNodeS jy mz mo jD nF 2275 8 ij)&&(an.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x49f4e05215625a35e461f6606a16e2723764) ud ri ag bT))&&(chkTr (unpackSw 0x8e314545d41e3dc35a31939b2de29d25c1da19921b75d5d7) 61069066296 ud ag eF)))&&((((eF.all (fun a=>ag.contains a))&&(checkNodeS qS 8858371640 52210698240 kk 32 33 6 ik))&&(chkTr (unpackSw 0x75f6647226206e16a346035f4213243e33a21530581160140d50972c71c728a2495d44d3595555) qT qS ad cR))&&(cR.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw oi) p5 qT ae cS)&&(cS.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x3d744531d38b3630d514310b01b0890615535db59d4995074df6d974768a6622c91e485f8e1) ya ri ae bT))&&(chkTr (unpackSw wc) 5592384 ya ae cT)))&&(((((((cT.all (fun a=>ae.contains a))&&(checkNodeS jy mz mo jD nF 2273 8 il))&&(ae.all (fun a=>a==kK||an.contains a)))&&(kw.all (fun r=>pL.contains r)))&&((((ae.all (fun a=>a==kh||ax.contains a))&&(kE.all (fun r=>rm.contains r)))&&(ae.all (fun a=>a==oL||aw.contains a)))&&(ae.all (fun a=>a==lL||aJ.contains a))))&&((((chkTr (unpackSw 0x4c35495a148f5db7c584b7918dd1c41902dc34145915a) jy jy ad bW)&&(bW.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x4ce50f55058d4915d289f1ce20f25029118d2d240d101719) 7518056448 md INP_ALL bX))&&(checkNodeS jx kO kP js pv 0x259659659248e3861 10 im)))&&((((chkTr (unpackSw jV) jx jx al eG)&&(eG.all (fun a=>ad.contains a)))&&(checkNodeS mO 10740582144 21479661696 jD 32 32 9 io))&&(chkTr (unpackSw 0x5a35e45215624a04df18861a00230e) 19332072576 ln af aS))))&&(((((((chkTr (unpackSw 0x4e252355f5a14a05e47ca80b8478897888cc20b3443853c14033024460410c165c69d6d9) rd oF af aQ)&&(chkTr (unpackSw 0x4e252355f5a14a05e47d081184d88f78e8d21ce21125028f18d2d23443853c14033024460410850c165c69d6d9) ra oF af aQ))&&(chkTr (unpackSw 0x4e251f5645a14a05e37e482486389f1d020d25228f18e2d13443813c640330244504508400665c6996de71961e) nt mb af aR))&&(chkTr (unpackSw 0x4df5225645a14a05e37cd81085288f78e8d11cd21124f29218e2d03413843c64033024450410840c610665969c6de71e) mQ nv af cI))&&((((checkNodeS mO 10740582144 21479661696 jD lz 0x8618a4924922 9 ip)&&(checkNodeS jx kO kP js nF 2081 10 iq))&&(aH.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8d77cb82378589d8511530470851190cd75464868b6077086ce2d81d82171932942525d54d754f44f34f391) 4981952 me aj aX)))&&((((checkNodeS jx kO kP js ld 2582962640995 10 ir)&&(aj.all (fun a=>a==kK||aH.contains a)))&&(aj.all (fun a=>a==kh||bR.contains a)))&&(aj.all (fun a=>a==oL||aB.contains a))))&&((((aj.all (fun a=>a==lL||aI.contains a))&&(chkTr (unpackSw jV) jx jx ay eH))&&(eH.all (fun a=>aj.contains a)))&&(chkTr (unpackSw jW) jy jy ap bW))))&&(((((((chkTr (unpackSw o4) lg nl INP_ALL c9)&&(checkNodeS 15036056448 10740564736 4295491712 pF 32 32 4 it))&&(chkTr (unpackSw jW) 6657600 oZ INP_ALL dg))&&(checkNodeS jx kO kP js pv 0x259659659249238a1 10 iu))&&((((checkNodeS jx kO kP js jF 38143936609 10 iv)&&(chkTr (unpackSw mE) mF mD ae bU))&&(chkTr (unpackSw 0x4c850a54958748b5cc7ce81084f88d7918d208410169c719) qU nx aJ eI))&&(eI.all (fun a=>au.contains a))))&&((((checkNodeS jx kO kP js nD 145569 10 iw)&&(chkTr (unpackSw jW) jy jy ah cP))&&(chkTr (unpackSw 0x4cb50a54958748c5c87d181084f88d7928ce1c728c34d41204508410100665d69c71961e) 16110121920 qG ah ct))&&(chkTr (unpackSw jW) p5 o8 INP_ALL ix)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Hl:T jy aw 8 o3:=N (G (G (G l6))) (E (Z (H (G (G l6))) Ak) (E Al J)) (by decide +kernel)
lemma Hj:T jy ax 8 ot:=N (F (G (G l6))) (E (Z (I (G (G l6))) sB) J) (by decide +kernel)
lemma Hh:T jy an 8 kE:=N (G (H (G l6))) (E (Z (H (H (G l6))) vS) (E (Z (H (F (I lQ))) rr) J)) (by decide +kernel)
lemma vT:X ud ag 4:=U _ (F (H (G l6))) (Z (F (G (I lR))) vQ)
lemma Hg:X 61069066296 ag 4:=U _ (I (H (G l6))) (Z (G (F (G l6))) vT)
lemma Am:X qS ag 6:=O (H (F (G l6))) (E Hg J) (by decide +kernel)
lemma vU:X qT ad 6:=U _ (F (F (G l6))) (Z (I (F (G l6))) Am)
lemma sO:X p5 ae 6:=U _ (G (I (G l6))) (Z (H (I (G l6))) vU)
lemma xE:X ya ae 4:=U _ (F (I (G l6))) (Z (F (G (I lR))) vQ)
lemma tu:X 5592384 ae 4:=U _ (I (I (G l6))) (Z (G (G (H l6))) xE)
lemma Hi:T jy ae 8 kw:=N (H (G (H l6))) (E sO (E tu J)) (by decide +kernel)
lemma Hk:T jy ae 8 kE:=B kK (F (G (H l6))) Hh (rootFree_reqMono (I (G (H l6))) Hi)
lemma Hm:T jy ae 8 ot:=B kh (G (H (H l6))) Hj (rootFree_reqMono (H (H (H l6))) Hk)
lemma Ho:T jy ae 8 o3:=B oL (F (H (H l6))) Hl Hm
lemma Hp:T jy ae 8 []:=B lL (I (H (H l6))) Hn Ho
lemma rE:X jy ae 8:=subRefuteFrom_of_rootFree Hp
lemma xF:X jy ad 8:=U _ (G (F (H l6))) (Z (H (F (H l6))) rE)
lemma si:X 7518056448 INP_ALL 5:=U _ (F (F (H l6))) (Y 1450 qb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hx:T jx ad 10 lI:=N (I (F (H l6))) (E vV (E xF (E (Y 4087 p8) (E vU (E (Y 4087 qb) (E (Y 4087 si) (E s4 (E sY (E sZ (E rr (E xi J))))))))))) (expandR jx kO kP js pv 7 (Rq jx kO im ad lI js pv 0x259659659248e3861 10) Hv (all_first rF (Fn jx kO kP js pv 9) 34 Hu (all_next rF (Fn jx kO kP js pv 9) 34 38 Ht (all_next rF (Fn jx kO kP js pv 9) 72 28 Hs (all_next rF (Fn jx kO kP js pv 9) 100 33 Hr Hq)))))
lemma Hy:T jx ad 10 []:=B kd (F (I (F lU))) Hw Hx
lemma uO:X jx ad 10:=subRefuteFrom_of_rootFree Hy
lemma vW:X jx al 10:=U _ (G (I (H l6))) (Z (H (I (H l6))) uO)
lemma HJ:T jx aB 10 o3:=rootFree_of_subRefuteFrom _ (Z (I (G (F l3))) vW)
lemma HC:T mO au 9 []:=N (F (I (H l6))) (E zR J) (by decide +kernel)
lemma Hz:X 19332072576 af 4:=U _ (I (I (H l6))) (Z (I (G (I lT))) rn)
lemma HA:X rd af 4:=U _ (G (G (F l6))) (Z (I (F (G lT))) r4)
lemma HB:X ra af 4:=U _ (H (G (F l6))) (Z (I (F (G lT))) r4)
lemma xG:X nt af 6:=U _ (F (G (F l6))) (Z (G (H (F lT))) rj)
lemma An:X mQ af 7:=U _ (I (G (F l6))) (Z (I (I (G lP))) vK)
lemma HD:T mO af 9 kN:=N (G (H (F l6))) (E rq (E Hz (E sw (E HA (E HB (E xG (E An (E wK J)))))))) (by decide +kernel)
lemma HE:T mO af 9 []:=B jK (H (H (G lQ))) HC HD
lemma Ao:X mO af 9:=subRefuteFrom_of_rootFree HE
lemma xH:X jx af 10:=O (H (H (F l6))) (E vt (E Ao J)) (by decide +kernel)
lemma HH:T jx bR 10 ot:=rootFree_of_subRefuteFrom _ (Z (G (G (I lP))) xH)
lemma HF:T jx aH 10 kE:=rootFree_of_subRefuteFrom _ (Z (F (H (F l6))) uO)
lemma Ap:X 4981952 aj 4:=U _ (I (H (F l6))) (Z (F (G (G lU))) so)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HG:T jx aj 10 kw:=N (G (F (F l6))) (E (Y 3071 p8) (E uN (E ts (E (Y 3071 q2) (E (Y 3071 qb) (E xu (E Ap J))))))) (by decide +kernel)
lemma HI:T jx aj 10 kE:=B kK (H (F (F l6))) HF (rootFree_reqMono (I (G (H l6))) HG)
lemma HK:T jx aj 10 ot:=B kh (F (F (F l6))) HH (rootFree_reqMono (H (H (H l6))) HI)
lemma HM:T jx aj 10 o3:=B oL (I (F (F l6))) HJ HK
lemma HN:T jx aj 10 []:=B lL (G (I (F l6))) HL HM
lemma Aq:X jx aj 10:=subRefuteFrom_of_rootFree HN
lemma I8:T jx al 10 []:=rootFree_of_subRefuteFrom _ vW
lemma I6:T jx af 10 wd:=rootFree_of_subRefuteFrom _ xH
lemma I4:T jx ad 10 pM:=rootFree_of_subRefuteFrom _ uO
lemma HO:X jx ay 10:=U _ (H (I (F l6))) (Z (F (I (F l6))) Aq)
lemma I2:T jx ay 10 kM:=rootFree_of_subRefuteFrom _ HO
lemma xI:X jy ap 8:=U _ (I (I (F l6))) (Z (H (F (H l6))) rE)
lemma uQ:X lg INP_ALL 5:=U _ (G (G (I l6))) (Y 940 r5)
lemma uR:X 15036056448 INP_ALL 4:=O (H (G (I l6))) (E yA J) (by decide +kernel)
lemma sj:X 6657600 INP_ALL 4:=U _ (F (G (I l6))) (Y 1386 rl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xJ:X jx ap 10:=O (I (G (I l6))) (E xI (E (Y 3583 q6) (E (Y 3583 tc) (E (Y 3583 r5) (E Af (E (Y 3583 uQ) (E (Y 3583 ry) (E (Y 3583 sF) (E (Y 3583 uR) (E (Y 3583 sj) (E wz J))))))))))) (expandR jx kO kP js pv 7 (Rt jx kO iu ap js pv 0x259659659249238a1 10) H3 (all_first oK (Fn jx kO kP js pv 9) 40 H2 (all_next oK (Fn jx kO kP js pv 9) 40 10 H1 (all_next oK (Fn jx kO kP js pv 9) 50 11 H0 (all_next oK (Fn jx kO kP js pv 9) 61 27 HZ (all_next oK (Fn jx kO kP js pv 9) 88 17 HY (all_next oK (Fn jx kO kP js pv 9) 105 27 HX (all_next oK (Fn jx kO kP js pv 9) 132 9 HW (all_next oK (Fn jx kO kP js pv 9) 141 10 HV (all_next oK (Fn jx kO kP js pv 9) 151 22 HU (all_next oK (Fn jx kO kP js pv 9) 173 5 HT (all_next oK (Fn jx kO kP js pv 9) 178 14 HS (all_next oK (Fn jx kO kP js pv 9) 192 9 HR (all_next oK (Fn jx kO kP js pv 9) 201 10 HQ HP))))))))))))))
lemma Im:T jx aq 10 kY:=rootFree_of_subRefuteFrom _ (Z (F (F (H lU))) xJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ik:T jx aI 10 kD:=N (G (H (I l6))) (E (Z (H (H (F lX))) ts) (E (Z (H (H (F lX))) uN) (E (Y 3067 q2) (E (Y 3067 p8) (E (Z (G (H (I lS))) vD) (E (Z (H (H (F lX))) Ai) J)))))) (expandR jx kO kP js jF 7 (Rq jx kO iv aI kD js jF 38143936609 10) H6 (all_first xK (Fn jx kO kP js jF 9) 20 H5 H4))
lemma Ii:T jx a1 10 kn:=N (H (H (I lS))) (E (Z (I (H (I lX))) vg) J) (by decide +kernel)
lemma tv:X mF ae 8:=U _ (H (H (I l6))) (Z (I (H (I lR))) vR)
lemma H7:X qU aJ 7:=U _ (F (H (I l6))) (Z (I (H (I l6))) Ag)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ig:T jx aJ 10 kc:=N (G (F (I l6))) (E (Z (G (I (F lX))) tv) (E H7 (E (Z (G (I (F lX))) sO) J))) (by decide +kernel)
lemma Ar:X jy ah 8:=U _ (H (F (I l6))) (Z (I (I (F lS))) xC)
lemma Ic:X 16110121920 ah 8:=U _ (F (F (I l6))) (Z (H (I (F lY))) wQ)
lemma Ie:X p5 INP_ALL 5:=U _ (I (F (I l6))) (Y 1898 tr)
abbrev uS:List St:=(Rq jx kO iy ah kv js oJ 0x269a59659249238e1861 10).flatMap (kidsL jx js oJ 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ib:(Rq jx kO iy ah kv js oJ 0x269a59659249238e1861 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:(uS.take 20).all (Fn jx kO kP js oJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H9:((uS.drop 20).take 24).all (Fn jx kO kP js oJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H8:(uS.drop 44).all (Fn jx kO kP js oJ 9)=true:=by decide +kernel
abbrev pP:List St:=(Rq jx kO iF INP_ALL ko js q1 0x218e59649248a59659648e3924 10).flatMap (kidsL jx js q1 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IR:(Rq jx kO iF INP_ALL ko js q1 0x218e59649248a59659648e3924 10).all (fun s=>!isGoalW kO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IQ:(pP.take 7).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IP:((pP.drop 7).take 2).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IN:((pP.drop 9).take 3).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IM:((pP.drop 12).take 17).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IL:((pP.drop 29).take 3).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IK:((pP.drop 32).take 8).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IJ:((pP.drop 40).take 12).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma II:((pP.drop 52).take 1).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IH:((pP.drop 53).take 33).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IG:(pP.drop 86).all (Fn jx kO kP js q1 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7:((((((((((checkNodeS 2929344 2359808 569536 pF 0 0 3 [])&&(checkNodeS 6923904 2098688 4825216 pF 0 0 3 []))&&(checkNodeS jx kO kP js oJ 0x269a59659249238e1861 10 iy))&&(kv.all (fun r=>[jZ,oL,kK,kh,jP,kd,jK,jS].contains r)))&&((((kc.all (fun r=>[kd,oL,kK,kh,jP,jK,jS].contains r))&&(kn.all (fun r=>[jS,oL,kK,kh,jP,jK].contains r)))&&(kD.all (fun r=>[jK,oL,kK,kh,jP].contains r)))&&(chkTr (unpackSw 0x4cf5495a14835db7d184b7858dd1d01842dc34d3833c440530145905909b0dc11d00615e65e) mC lD ae cB)))&&((((chkTr (unpackSw 0x50954a4c810189f58729371940d5cc) q8 nc ae bu)&&(chkTr (unpackSw 0x50f20f68f5502506d04ce1ce64e59129171148d18d60d5d22d2752) qt nc ae bu))&&(checkNodeS jx kO kP js ms 0x259649238e2861 10 iz))&&(checkNodeS jx kO kP js ld 2578650909025 10 iA)))&&((((chkTr (unpackSw 0x46235c38a3044167de80c7868987466596c46876017131c71832950411144d3) qV Bl INP_ALL iB)&&(checkNodeS qU 8589952768 22548680768 kk 32 32 5 iC))&&(checkNodeS jy mz mo jD 32 34 8 iD))&&(checkNodeS jy mz mo jD lM 9320675 8 iE)))&&(((((((kb.all (fun r=>[jS,lL,kK,kh,jP,jZ,jK].contains r))&&(k3.all (fun r=>[kh,kK,jP,jZ,jK].contains r)))&&(checkNodeS jx kO kP js q1 0x218e59649248a59659648e3924 10 iF))&&(ko.all (fun r=>[jS,oL,lL,kK,kh,jP,kd,jZ,jK].contains r)))&&((((j0.all (fun r=>[kd,oL,lL,kK,kh,jP,jZ,jK].contains r))&&(kf.all (fun r=>[jZ,oL,lL,kK,kh,jP,jK].contains r)))&&(kZ.all (fun r=>[jK,oL,lL,kK,kh,jP].contains r)))&&(ly.all (fun r=>[lL,oL,kK,kh,jP].contains r))))&&((((kY.all (fun r=>[jP,oL,kK,kh].contains r))&&(kM.all (fun r=>[kK,oL,kh].contains r)))&&(pM.all (fun r=>[kh,oL].contains r)))&&(chkTr (unpackSw oD) 65514495808 jx INP_ALL eJ)))&&((((chkTr (unpackSw 0x35438246041a3143c87d78058e389d79a84b4d55035c559b48254904908414b11c0080ca65c68b75d60b6cc1c918a) 64424759040 qA au cp)&&(checkNodeS le 10737567488 55834683520 kS 32 32 9 iG))&&(checkNodeS le 10737567488 55834683520 kS 32 32 9 dm))&&(chkTr (unpackSw 0x50255a5884a05ce8018598878cd20525d2d13863de0db) m3 le ay eK))))&&(((((((eK.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x9b39501e18c6063187a449211d4170dc3d605a354) m3 m3 ao eL))&&(eL.all (fun a=>ay.contains a)))&&(checkNodeS kL ps pt js 32 32 10 eM))&&((((chkTr (unpackSw j4) qk kz aj cH)&&(chkTr (unpackSw j4) rU pk ae cn))&&(checkNodeS lk rV rW ju 32 32 9 iH))&&(chkTr (unpackSw 0x3d80d55538536d725438650180168520231e00549979761d19a42489d2a05de8de2ce4da7da) rS nH az eN)))&&((((eN.all (fun a=>aq.contains a))&&(checkNodeS lk rV rW ju 32 32 9 iI))&&(chkTr (unpackSw 0x54b5d149d4e35056c774d65f6812492852cf1811e12033cf3643860c3062861) pk pp ay aW))&&(checkNodeS lk rV rW ju 32 32 9 cU)))&&((((chkTr (unpackSw 0x3928244c25065c358548154469e20c) o1 nl INP_ALL c9)&&(chkTr (unpackSw nP) ow o1 INP_ALL iJ))&&(chkTr (unpackSw qa) qd ow INP_ALL iK))&&(chkTr (unpackSw 0x6c47416836426067053d64533953543184172562d82151d41932975d38df) qe qd INP_ALL iL))))&&(((((((chkTr (unpackSw 0x170540950d611315818b31161d7a3) m8 m8 ad aP)&&(chkTr (unpackSw 0x2852c62032441811c28858c68038447817c2) rX nJ ad cK))&&(checkNodeS lk rV rW ju ms 9999272889170210 9 iM))&&(mw.all (fun r=>[jF,jZ].contains r)))&&((((chkTr (unpackSw j4) lk lk aj eO)&&(eO.all (fun a=>ad.contains a)))&&(checkNodeS kL ps pt js nF nF 10 iN))&&(chkTr (unpackSw px) pp rU ae cV)))&&((((cV.all (fun a=>ae.contains a))&&(checkNodeS kL ps pt js nF A8 10 iO))&&(checkNodeS kL ps pt js 32 33 10 cU))&&(checkNodeS kL ps pt js 32 32 10 iP)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma If:X 2929344 INP_ALL 3:=O (G (G (G l7))) J (by decide +kernel)
lemma As:X 6923904 INP_ALL 3:=O (H (G (G l7))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ih:T jx ah 10 kv:=N (F (G (G l7))) (E vD (E Ar (E Ic (E zj (E zk (E (Y 4091 Ie) (E (Y 4091 q2) (E (Y 4091 si) (E (Y 4091 sj) (E su (E ux (E (Y 4091 If) (E (Y 4091 As) J))))))))))))) (expandR jx kO kP js oJ 7 (Rq jx kO iy ah kv js oJ 0x269a59659249238e1861 10) Ib (all_first uS (Fn jx kO kP js oJ 9) 20 Ia (all_next uS (Fn jx kO kP js oJ 9) 20 24 H9 H8)))
lemma Ij:T jx ah 10 kc:=B jZ (G (H (G lZ))) Ig (rootFree_reqMono (I (G (G l7))) Ih)
lemma Il:T jx ah 10 kn:=B kd (I (G (G lZ))) Ii (rootFree_reqMono (G (H (G l7))) Ij)
lemma In:T jx ah 10 kD:=B jS (F (H (G lZ))) Ik (rootFree_reqMono (H (H (G l7))) Il)
lemma I0:T jx ah 10 kY:=B jK (H (H (G lZ))) Im (rootFree_reqMono (F (H (G l7))) In)
lemma IY:T jx ap 10 ly:=rootFree_of_subRefuteFrom _ xJ
lemma uT:X mC ae 7:=U _ (I (H (G l7))) (Z (I (G (I lZ))) ss)
lemma vX:X q8 ae 4:=U _ (G (F (G l7))) (Z (G (F (G lT))) r3)
lemma At:X qt ae 4:=U _ (H (F (G l7))) (Z (G (F (G lT))) r3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Au:X jx ae 10:=O (F (F (G l7))) (E tv (E rE (E uT (E sO (E tp (E (Y 3839 q2) (E (Y 3839 si) (E vX (E At J))))))))) (by decide +kernel)
lemma IW:T jx ae 10 kZ:=rootFree_of_subRefuteFrom _ Au
lemma IU:T jx ai 10 kf:=N (H (H (I lS))) (E vg J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IS:T jx aj 10 j0:=N (I (F (G l7))) (E uN (E Ap (E (Y 3071 q2) (E (Y 3071 qb) (E (Y 3071 p8) (E ts (E xu J))))))) (by decide +kernel)
lemma xL:X qV INP_ALL 4:=U _ (G (I (G l7))) (Y 2838 z6)
lemma IC:T jy ap 8 []:=rootFree_of_subRefuteFrom _ xI
lemma IA:T jy ae 8 kN:=rootFree_of_subRefuteFrom _ rE
lemma Iy:T jy ay 8 rT:=rootFree_of_subRefuteFrom _ Ah
lemma Iw:T jy ad 8 pN:=rootFree_of_subRefuteFrom _ xF
lemma Iu:T jy af 8 oE:=rootFree_of_subRefuteFrom _ xC
lemma Is:T jy ah 8 k3:=rootFree_of_subRefuteFrom _ Ar
lemma Iq:T jy aj 8 m0:=rootFree_of_subRefuteFrom _ ts
lemma uU:X qU INP_ALL 5:=O (H (I (G l7))) (E xL J) (by decide +kernel)
lemma Io:T jy al 8 kb:=N (F (I (G l7))) (E (Y 4093 uU) J) (by decide +kernel)
lemma Ip:T jy INP_ALL 8 lJ:=N (I (I (G l7))) (E sj (E rl (E xL (E sc J)))) (by decide +kernel)
lemma Ir:T jy INP_ALL 8 kb:=B oL (I (F (I l5))) Io Ip
lemma It:T jy INP_ALL 8 m0:=B jS (H (H (H l3))) Iq (rootFree_reqMono (G (G (H l7))) Ir)
lemma Iv:T jy INP_ALL 8 k3:=B lL (H (G (H lY))) Is It
lemma Ix:T jy INP_ALL 8 oE:=B kh (I (G (H lY))) Iu (rootFree_reqMono (H (G (H l7))) Iv)
lemma Iz:T jy INP_ALL 8 pN:=B kK (I (I (G lY))) Iw Ix
lemma IB:T jy INP_ALL 8 rT:=B jP (H (F (H l3))) Iy Iz
lemma IE:T jy INP_ALL 8 kN:=B jZ (I (H (H l3))) IA IB
lemma IF:T jy INP_ALL 8 []:=B jK (F (G (G lP))) IC IE
lemma xM:X jy INP_ALL 8:=subRefuteFrom_of_rootFree IF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IT:T jx INP_ALL 10 ko:=N (F (G (H l7))) (E r5 (E qb (E p8 (E tc (E q2 (E rl (E ry (E sF (E sj (E q6 (E si (E uQ (E sp (E xL (E sc (E rx (E xM J))))))))))))))))) (expandR jx kO kP js q1 7 (Rq jx kO iF INP_ALL ko js q1 0x218e59649248a59659648e3924 10) IR (all_first pP (Fn jx kO kP js q1 9) 7 IQ (all_next pP (Fn jx kO kP js q1 9) 7 2 IP (all_next pP (Fn jx kO kP js q1 9) 9 3 IN (all_next pP (Fn jx kO kP js q1 9) 12 17 IM (all_next pP (Fn jx kO kP js q1 9) 29 3 IL (all_next pP (Fn jx kO kP js q1 9) 32 8 IK (all_next pP (Fn jx kO kP js q1 9) 40 12 IJ (all_next pP (Fn jx kO kP js q1 9) 52 1 II (all_next pP (Fn jx kO kP js q1 9) 53 33 IH IG))))))))))
lemma IV:T jx INP_ALL 10 j0:=B jS (H (H (H l3))) IS (rootFree_reqMono (I (G (H l7))) IT)
lemma IX:T jx INP_ALL 10 kf:=B kd (G (G (G lP))) IU (rootFree_reqMono (G (H (H l7))) IV)
lemma IZ:T jx INP_ALL 10 kZ:=B jZ (I (H (H l3))) IW (rootFree_reqMono (H (H (H l7))) IX)
lemma I1:T jx INP_ALL 10 ly:=B jK (F (G (G lP))) IY (rootFree_reqMono (F (H (H l7))) IZ)
lemma I3:T jx INP_ALL 10 kY:=B lL (H (G (H lY))) I0 (rootFree_reqMono (I (H (H l7))) I1)
lemma I5:T jx INP_ALL 10 kM:=B jP (H (F (H l3))) I2 (rootFree_reqMono (G (F (H l7))) I3)
lemma I7:T jx INP_ALL 10 pM:=B kK (I (I (G lY))) I4 (rootFree_reqMono (H (F (H l7))) I5)
lemma I9:T jx INP_ALL 10 wd:=B kh (I (G (H lY))) I6 (rootFree_reqMono (F (F (H l7))) I7)
lemma Ja:T jx INP_ALL 10 []:=B oL (I (F (I l5))) I8 I9
lemma uV:X jx INP_ALL 10:=subRefuteFrom_of_rootFree Ja
lemma q7:X 65514495808 INP_ALL 10:=U _ (I (F (H l7))) (Y 2030 uV)
lemma Jb:X 64424759040 au 8:=U _ (G (I (H l7))) (Z (H (H (H lX))) yU)
lemma Jc:T le au 9 []:=N (H (I (H l7))) (E Jb J) (by decide +kernel)
lemma Jd:T le af 9 kN:=N (F (I (H l7))) (E sx J) (by decide +kernel)
lemma Je:T le af 9 []:=B jK (H (H (G lQ))) Jc Jd
lemma Jf:X le af 9:=subRefuteFrom_of_rootFree Je
lemma Av:X m3 ay 9:=U _ (I (I (H l7))) (Z (G (G (F l7))) Jf)
lemma Jg:X m3 ao 9:=U _ (H (G (F l7))) (Z (F (G (F l7))) Av)
lemma JB:T kL ao 10 []:=N (I (G (F l7))) (E Jg J) (by decide +kernel)
lemma Jz:T kL ay 10 jO:=N (I (G (F l7))) (E Av J) (by decide +kernel)
lemma Jr:X qk aj 9:=U _ (G (H (F l7))) (Z (G (F (I l3))) xd)
lemma uW:X rU ae 8:=U _ (H (H (F l7))) (Z (I (F (F lO))) uw)
lemma Jo:T lk an 9 []:=N (F (H (F l7))) (E (Z (H (H (G l6))) uW) J) (by decide +kernel)
lemma Jh:X rS az 8:=U _ (I (H (F l7))) (Z (G (F (F l7))) wo)
lemma Jm:T lk az 9 nG:=N (H (F (F l7))) (E Jh J) (by decide +kernel)
lemma xN:X pk ay 8:=U _ (F (F (F l7))) (Z (I (G (H l5))) xh)
lemma Jk:T lk ar 9 mw:=N (I (F (F l7))) (E (Z (F (H (H l5))) xN) J) (by decide +kernel)
lemma xO:X o1 INP_ALL 5:=U _ (G (I (F l7))) (Y 940 r5)
lemma Ji:X ow INP_ALL 5:=U _ (H (I (F l7))) (Y 2725 xO)
lemma Jj:X qd INP_ALL 5:=U _ (F (I (F l7))) (Y 2637 Ji)
lemma Aw:X qe INP_ALL 5:=U _ (I (I (F l7))) (Y 3157 Jj)
lemma Ax:X m8 ad 4:=U _ (G (G (I l7))) (Z (F (H (G lO))) rp)
lemma Ay:X rX ad 4:=U _ (H (G (I l7))) (Z (F (F (H lQ))) xt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jl:T lk ad 9 jH:=N (F (G (I l7))) (E wg (E vJ (E (Y 4087 Aw) (E Ax (E Ay (E wu (E wf (E (Y 4087 uI) (E (Y 4087 zq) J))))))))) (by decide +kernel)
lemma Jn:T lk ad 9 mw:=B jP (I (H (I lT))) Jk Jl
lemma Jp:T lk ad 9 nG:=B jF (I (I (F lU))) Jm (rootFree_reqMono (I (G (I l7))) Jn)
lemma Jq:T lk ad 9 []:=B jZ (H (G (G lO))) Jo Jp
lemma Az:X lk ad 9:=subRefuteFrom_of_rootFree Jq
lemma AA:X lk aj 9:=U _ (G (H (I l7))) (Z (H (H (I l7))) Az)
lemma Jx:T kL aj 10 jU:=N (F (H (I l7))) (E Jr (E AA J)) (by decide +kernel)
lemma Js:X pp ae 8:=U _ (I (H (I l7))) (Z (G (F (I l7))) uW)
lemma Jv:T kL ae 10 la:=N (H (F (I l7))) (E Js (E uW J)) (by decide +kernel)
lemma Jt:T kL ag 10 kH:=N (F (F (I l7))) (E uw J) (by decide +kernel)
lemma Ju:T kL INP_ALL 10 jX:=N (I (F (I l7))) (E rD J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:((((((((((kH.all (fun r=>[jZ,jP,jS,jF].contains r))&&(la.all (fun r=>[jS,jP,jF].contains r)))&&(chkTr (unpackSw j4) 1039650877 kL INP_ALL iQ))&&(checkNodeS j8 nL nM ju 32 32 9 cU))&&((((chkTr (unpackSw 0x54950a48b5874c85cc6db61d8617a33cf3110c3005) mt m6 an bo)&&(checkNodeS j8 nL nM ju 32 33 9 dq))&&(chkTr (unpackSw 0x39a44e4143603c230881e8e089884678c75a7156c36095d454548b2c8241142) 903089472 qJ INP_ALL ec))&&(checkNodeS j8 nL nM ju oJ 0x228e2924924924924921 9 iR)))&&((((k4.all (fun r=>[jZ,jP].contains r))&&(chkTr (unpackSw j4) rY j8 aj eP))&&(eP.all (fun a=>ad.contains a)))&&(checkNodeS 528347167 288636956 239710211 js 32 32 10 iS)))&&((((chkTr (unpackSw tS) 33294250015 jx INP_ALL eJ)&&(chkTr (unpackSw j4) 1056694334 j9 INP_ALL iT))&&(chkTr (unpackSw 0x20468138680250519c31e79a49d2964188942d08ce848) kz qk INP_ALL iU))&&(chkTr (unpackSw 0x3a044e41a3543c83028e089b7d58497836957547146586cc6065095c858c4d654a4842c828a185142102044) qx lE ai bj)))&&(((((((chkTr (unpackSw 0x4c864848b7a361719d00531151d82368b2170853915cc74c54a6ca) n7 lB ai bd)&&(chkTr (unpackSw 0x88e79a8088428d431d38b3c545719b2432d56c1753156) nt nt ai bl))&&(bl.all (fun a=>af.contains a)))&&(checkNodeS mK 10737436416 21474943104 jw lM 8796387 8 iV))&&((((a3.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x38640c35e3d83248018877d985368574c70b64b6d76075025cc5884cb54b4872032c62831c5242181084102) 630458725 mK bp eQ))&&(eQ.all (fun a=>a3.contains a)))&&(checkNodeS j8 nL nM ju 32 32 9 iW)))&&((((chkTr (unpackSw tX) mt m6 aw bo)&&(aD.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x9501718b61d3117a34851580d6054) rX mu ae aV))&&(chkTr (unpackSw px) po pg ae bk)))&&((((chkTr (unpackSw px) tV mu ae aV)&&(chkTr (unpackSw 0x6de75b3cc44938a34830740b0c61432492c95585d58648e1) 620759397 rI INP_ALL dJ))&&(chkTr (unpackSw 0x9521501718561d3117a348b10b2971582d80d62560541d4) nJ mu ae aV))&&(checkNodeS j8 nL nM ju ld 2375713704228 9 iX))))&&(((((((ae.all (fun a=>a==63||aD.contains a))&&(nO.all (fun r=>[kK,oL,mj].contains r)))&&(ae.all (fun a=>a==mj||bp.contains a)))&&(chkTr (unpackSw mT) j8 j8 aj cW))&&((((cW.all (fun a=>ae.contains a))&&(chkTr (unpackSw jV) qP o2 al bO))&&(checkNodeS ke rh qQ ju mG 562968738 8 iY))&&(checkNodeS ke rh qQ ju mG 596519074 8 iZ)))&&((((chkTr (unpackSw p3) qO n6 INP_ALL dX)&&(checkNodeS ke rh qQ ju lz 0x8628a28a28a2 8 i0))&&(my.all (fun r=>[kK,oL].contains r)))&&(chkTr (unpackSw nB) lj ke INP_ALL eR)))&&((((chkTr (unpackSw 0x3d745d30538b3630d315908705f5dc50a4e268c6641e1) 1022607360 m5 aj br)&&(chkTr (unpackSw 0x8cc89884c7d278681e14a1160cc05000c09c44b4173d835731639d2c72931d62197567146d3657618697595) rg ny ap cX))&&(cX.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x3d10c555d8576e324b51b81b4997995a389d5de8de4da7da) 956538432 rg aj eS))))&&(((((((eS.all (fun a=>ap.contains a))&&(checkNodeS jw mm mn jv jt 0x279e79e79e79e79e79a69a69a69a69a59659659659659659659659659659659249249249249249238e38e38e38a28a2 14 i1))&&(chkTr (unpackSw 0x4605e316275f2e14141167132953c26c124331a19b1cf) ue qy au bq))&&(bq.all (fun a=>aE.contains a)))&&((((chkKill ue 11 14 au)&&(chkKill kX 11 14 dr))&&(dr.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x4c17c26451c304434649978561d19b01c31e51d81c69721d09639889670b10a40c5ca8c47562dc1624440d0) ke j8 ad cW)))&&((((chkTr (unpackSw 0x4c25035445814855c689f1c22032442851812c63423833c4401305446719) lj ke ag cY)&&(cY.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x55578d8918d284f7ce8106db0c3249) rY lj INP_ALL i2))&&(chkTr (unpackSw 0x4dc7d91db05e35d4a21a102432350482469e2030863855902851125ca2c6244) 31146233885 jy ag bW)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Jw:T kL INP_ALL 10 kH:=B 63 (I (F (I lY))) Jt Ju
lemma Jy:T kL INP_ALL 10 la:=B jZ (I (H (H l3))) Jv (rootFree_reqMono (G (G (G l8))) Jw)
lemma JA:T kL INP_ALL 10 jU:=B jS (H (H (H l3))) Jx (rootFree_reqMono (H (G (G l8))) Jy)
lemma JC:T kL INP_ALL 10 jO:=B jP (H (F (H l3))) Jz JA
lemma JD:T kL INP_ALL 10 []:=B jF (F (F (H l3))) JB JC
lemma sP:X kL INP_ALL 10:=subRefuteFrom_of_rootFree JD
lemma uX:X 1039650877 INP_ALL 10:=U _ (F (G (G l8))) (Y 3423 sP)
lemma JH:T j8 ar 9 []:=N (I (G (G l8))) (E (Z (F (H (H l5))) xN) J) (by decide +kernel)
lemma AB:X mt an 7:=U _ (G (H (G l8))) (Z (F (H (H lQ))) xr)
lemma JF:T j8 an 9 lp:=N (H (H (G l8))) (E AB J) (by decide +kernel)
lemma JE:X 903089472 INP_ALL 6:=U _ (F (H (G l8))) (Y 1402 sG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JG:T j8 ad 9 k4:=N (I (H (G l8))) (E vK (E wu (E ww (E xk (E Ay (E xt (E vJ (E wh (E Ax (E rr (E rj (E (Y 4087 Aw) (E (Y 4087 JE) J))))))))))))) (by decide +kernel)
lemma JI:T j8 ad 9 lp:=B jZ (H (G (G lO))) JF (rootFree_reqMono (G (F (G l8))) JG)
lemma JJ:T j8 ad 9 []:=B jP (I (H (I lT))) JH JI
lemma AC:X j8 ad 9:=subRefuteFrom_of_rootFree JJ
lemma AD:X rY aj 9:=U _ (H (F (G l8))) (Z (F (F (G l8))) AC)
lemma J8:X 528347167 aj 10:=O (I (F (G l8))) (E AD J) (by decide +kernel)
lemma uY:X 33294250015 INP_ALL 10:=U _ (G (I (G l8))) (Y 2030 uV)
lemma uZ:X 1056694334 INP_ALL 9:=U _ (H (I (G l8))) (Y 3439 sg)
lemma xP:X kz INP_ALL 9:=U _ (F (I (G l8))) (Y 3422 rD)
lemma JK:X qx ai 4:=U _ (I (I (G l8))) (Z (F (F (H lO))) su)
lemma JL:X n7 ai 4:=U _ (G (G (H l8))) (Z (G (I (G lX))) yQ)
lemma JM:X nt ai 6:=U _ (H (G (H l8))) (Z (F (G (H l8))) xG)
lemma JN:X mK a3 8:=O (I (G (H l8))) (E (Z (G (H (H l8))) JK) (E (Z (G (H (H l8))) JL) (E (Z (G (H (H l8))) wk) (E (Z (G (H (H l8))) JM) J)))) (by decide +kernel)
lemma JO:X 630458725 bp 8:=U _ (H (H (H l8))) (Z (F (H (H l8))) JN)
lemma J0:T j8 bp 9 []:=N (I (H (H l8))) (E JO J) (by decide +kernel)
lemma JP:X mt aw 7:=U _ (G (F (H l8))) (Z (F (H (H lQ))) xr)
lemma JY:T j8 aw 9 sl:=N (H (H (G l8))) (E JP J) (by decide +kernel)
lemma JW:T j8 an 9 p6:=N (H (H (G l8))) (E AB J) (by decide +kernel)
lemma AE:X j8 ag 9:=O (I (G (G l8))) (E uw J) (by decide +kernel)
lemma JU:T j8 aD 9 nO:=rootFree_of_subRefuteFrom _ (Z (H (F (H l8))) AE)
lemma AF:X rX ae 4:=U _ (F (F (H l8))) (Z (F (G (H lV))) r6)
lemma JQ:X po ae 4:=U _ (I (F (H l8))) (Z (F (I (G lX))) yR)
lemma JR:X tV ae 4:=U _ (G (I (H l8))) (Z (F (G (H lV))) r6)
lemma JS:X 620759397 INP_ALL 5:=U _ (H (I (H l8))) (Y 2645 vq)
lemma JT:X nJ ae 4:=U _ (F (I (H l8))) (Z (F (G (H lV))) r6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JV:T j8 ae 9 qW:=N (I (I (H l8))) (E AF (E JQ (E r6 (E JR (E (Y 3839 JS) (E JT (E zg J))))))) (by decide +kernel)
lemma JX:T j8 ae 9 nO:=B 63 (G (G (F l8))) JU JV
lemma JZ:T j8 ae 9 p6:=B kK (F (G (H l6))) JW (rootFree_reqMono (H (G (F l8))) JX)
lemma J1:T j8 ae 9 sl:=B oL (F (H (H l6))) JY JZ
lemma J2:T j8 ae 9 []:=B mj (F (G (F l8))) J0 J1
lemma AG:X j8 ae 9:=subRefuteFrom_of_rootFree J2
lemma J9:X j8 aj 9:=U _ (I (G (F l8))) (Z (G (H (F l8))) AG)
lemma AH:X qP al 6:=U _ (H (H (F l8))) (Z (G (F (F lZ))) wY)
lemma J5:T ke al 8 []:=N (F (H (F l8))) (E (Y 4093 xo) (E (Y 4093 vI) (E w7 (E zT (E AH J))))) (by decide +kernel)
lemma J3:T ke ad 8 wd:=N (I (H (F l8))) (E (Y 4087 s8) (E (Y 4087 ro) (E (Y 4087 vI) (E rr (E sW J))))) (by decide +kernel)
lemma AI:X qO INP_ALL 5:=U _ (G (F (F l8))) (Y 1848 ro)
lemma J4:T ke INP_ALL 8 my:=N (H (F (F l8))) (E s8 (E AI (E xo (E ro (E tr (E vG (E vI (E sG J)))))))) (by decide +kernel)
lemma J6:T ke INP_ALL 8 wd:=B kK (I (I (G lY))) J3 (rootFree_reqMono (F (F (F l8))) J4)
lemma J7:T ke INP_ALL 8 []:=B oL (I (F (I l5))) J5 J6
lemma tw:X ke INP_ALL 8:=subRefuteFrom_of_rootFree J7
lemma u0:X lj INP_ALL 8:=U _ (I (F (F l8))) (Y 1914 tw)
lemma Ka:X 1022607360 aj 8:=U _ (G (I (F l8))) (Z (G (I (I lP))) xp)
lemma AJ:X rg ap 7:=U _ (H (I (F l8))) (Z (F (I (F l8))) ta)
lemma AK:X 956538432 aj 7:=U _ (I (I (F l8))) (Z (G (G (I l8))) AJ)
lemma Mh:T jw aj 14 lc:=N (H (G (I l8))) (E (Y 3071 tm) (E (Y 3071 sQ) (E (Y 3071 tq) (E (Y 3071 tx) (E wF (E Aq (E (Y 3071 q7) (E (Y 3071 sP) (E (Y 3071 uX) (E J8 (E (Y 3071 uY) (E (Y 3071 sg) (E (Y 3071 uZ) (E (Y 3071 xP) (E xf (E (Y 3071 rD) (E zU (E wE (E (Y 3071 tf) (E AA (E J9 (E AD (E (Y 3071 uE) (E (Y 3071 uK) (E (Y 3071 se) (E zi (E uN (E (Y 3071 tw) (E (Y 3071 u0) (E (Y 3071 tk) (E (Y 3071 sL) (E (Y 3071 sf) (E (Y 3071 ti) (E (Y 3071 tj) (E (Y 3071 sh) (E (Y 3071 sM) (E ts (E (Y 3071 te) (E (Y 3071 sJ) (E (Y 3071 tg) (E wt (E Ka (E Ad (E (Y 3071 sK) (E (Y 3071 q0) (E (Y 3071 ql) (E (Y 3071 rB) (E (Y 3071 rC) (E (Y 3071 sI) (E (Y 3071 uI) (E (Y 3071 vL) (E AK (E (Y 3071 sG) (E (Y 3071 sH) (E (Y 3071 uF) (E (Y 3071 p8) (E (Y 3071 uA) (E (Y 3071 uC) (E (Y 3071 rx) (E (Y 3071 wR) (E (Y 3071 uB) (E (Y 3071 vB) (E (Y 3071 sD) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Kb:X ue au 11:=U _ (F (G (I l8))) (Z (I (G (I l8))) yN)
lemma Mi:T jw au 14 [63,oL,lL,kK,mj,jP,kd,jZ,jS,jF]:=killP (G (H (I l8))) Kb
lemma Mj:T jw dr 14 [63,oL,lL,kK,kh,jP,kd,jZ,jS,jF]:=killP (H (H (I l8))) (Z (F (H (I l8))) uJ)
lemma xQ:X ke ad 9:=U _ (I (H (I l8))) (Z (G (H (F l8))) AG)
lemma xR:X lj ag 9:=U _ (G (F (I l8))) (Z (H (F (I l8))) xQ)
lemma u3:X rY INP_ALL 8:=U _ (F (F (I l8))) (Y 1913 u0)
lemma AM:X 31146233885 ag 8:=U _ (I (F (I l8))) (Z (H (F (H l6))) rE)
abbrev u2:List St:=(Rt mq 8878571548 i4 aD q5 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11).flatMap (kidsL mq q5 0x820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:(Rt mq 8878571548 i4 aD q5 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11).all (fun s=>!isGoalW 8878571548 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ke:(u2.take 2).all (Fn mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kd:((u2.drop 2).take 5).all (Fn mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kc:(u2.drop 7).all (Fn mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev q3:List St:=(Rq nC 10739648056 i9 ag lI js 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10).flatMap (kidsL nC js 0x820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:(Rq nC 10739648056 i9 ag lI js 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10).all (fun s=>!isGoalW 10739648056 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:(q3.take 26).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:((q3.drop 26).take 15).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:((q3.drop 41).take 14).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:((q3.drop 55).take 12).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:((q3.drop 67).take 28).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:((q3.drop 95).take 20).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:(q3.drop 115).all (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:((((((((((checkNodeS uf 8861533952 tE kS 32 32 8 i3)&&(chkTr (unpackSw 0x4c25035445814855c689f1c22032442851812c640d101719) 14180208653 uf ag eT))&&(eT.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x39282469e51820c086) 30534647836 nq aD aY))&&((((chkTr (unpackSw nB) 357826581 mt INP_ALL ee)&&(chkTr (unpackSw 0x8e17cf80379b88985515505008401c10a0d675b64d69c7076d32c91d120a2575d64d244f390) 31138631680 qv ae cd))&&(chkTr (unpackSw 0x5445034855814c25c661d7a32442031812851c22c63c4383305401342446) 5452595205 ng ag aL))&&(chkTr (unpackSw 0x8f3a181501118b61d3237974851234171524648d80d03e285604e3607d4) 335626260 mu ae aV)))&&((((checkNodeS mI 287571968 138412032 255 0 0 3 [])&&(chkTr (unpackSw 0x4d77dd6511e304b34549579b60f1a100930351781168521d0a338b88b70b2851118de7522d215285c6d02500d0) 340869120 oG INP_ALL b7))&&(checkNodeS mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11 i4))&&(aD.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x4c850a54958748b5cc7ce81084f88d7918d21c22042432811852c608410169c719) kX mq aC bq)&&(bq.all (fun a=>aD.contains a)))&&(chkKill kX 11 14 aC))&&(chkKill j1 10 14 aq)))&&(((((((chkTr (unpackSw 0x5167ce81084f89178d8d21c22042432851812c669c) kX mq aF bq)&&(chkKill kX 11 14 aF))&&(chkTr (unpackSw jW) mq mq a2 bq))&&(chkKill mq 11 14 a2))&&((((chkTr (unpackSw 0x3423834454063013c48e35d775d2cb) 19332071442 mB ag aU)&&(chkTr (unpackSw 0x8c27c680378188584474864c68960770b6ca5d444e) 36507224226 me ag aX))&&(chkTr (unpackSw 0x4c25055445834865c18237a420b18c3423833c440530144605a09d0dc11b01e159) 60129775160 o2 ag bO))&&(checkNodeS Bm 20202240 235450560 ju lM 9054242 7 i5)))&&((((chkTr (unpackSw 0x4c25045455834865c18228637a420a24b18c3423853c340430144605a09c0dd11b01e15969c6dd) 15445690 Bm ag eU)&&(eU.all (fun a=>ad.contains a)))&&(checkNodeS 62292467770 10739646520 51552821250 ju mG 579741923 8 i6))&&(checkNodeS nC 10739648056 51552823426 js tY 0x8638628e2965965964 10 i7)))&&((((aK.all (fun a=>ag.contains a))&&(aK.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x6401f1221600a30e17d278d8908ce81184f1cc28a20a3524d859651665e71c69c) 45097331328 nY INP_ALL dF))&&(chkTr (unpackSw 0x4e451255858c4865de80e8648887828da1ce20f25228f1832db35a3903de41230445c05a09c0db11e01e15d6dd61e) ug pH INP_ALL c8))))&&(((((((chkTr (unpackSw 0x501d14cd64f7d21622e35df7614101042845817038a20ca5476c9007615089) 45097328640 ug INP_ALL i8)&&(checkNodeS nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10 i9))&&(ag.all (fun a=>a==kd||aK.contains a)))&&(chkTr (unpackSw 0x4de50c5465984925e47dd80b8458a47911db24328c18f35a39b3c241e31a45d05c10601c659) 67628433470 nC ap bV))&&((((bV.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x4c25035445854865c17a418c35a39b3dc41d31e459) j1 j1 ag bS))&&(chkTr (unpackSw 0x79e7cc84681889201c04a09611019b1c925621528f2d849d4cf5505175915d265b69d70d351) 64340623419 j1 ap eV))&&(eV.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw oh) j8 ke INP_ALL eR)&&(chkTr (unpackSw 0x31f36008420a3a251669c810423464) 27269529625 rU ap cV))&&(checkNodeS jw mm mn jv jt 0x279e79e79e79e79e79a69a69a69a69a69a59659659659659659659659659659249249249249249238e38e38e38a28a2 14 ja))&&(chkTr (unpackSw 0x5955db50954348f4e12892dd2451911e38a18da84278e71b6c661210301040f) nr mg ae bn)))&&((((chkTr (unpackSw 0x6100311514f0890db7a18948ce80885a1892932cd25930f4183de49555d61b) 41886314496 ny ae cX)&&(chkTr (unpackSw 0x8939500c18661e3187a449210b4170ca3d6048354) 13847808 ya ae cT))&&(chkTr (unpackSw 0x1ce18d20f5988a471e29210640c250) 9853248 5592384 ae eW))&&(eW.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw oi) p7 lC ae cz)&&(chkTr (unpackSw 0x30610950db10f14919b1e221625c2902dc30f3633973dd45d4954df5595db6646de7a1864) qX mD ae bU))&&(checkNodeS 59070447040 2148943104 56921503936 jN pv 0x218629659628618a2 10 jb))&&(chkTr (unpackSw jV) 50478382016 od ae bV))&&((((chkTr (unpackSw 0x4c950354359b48f5e17c780184f89978d8cd1cb20525b29d1912d935d3823c541a31d45a05b08411c01c15b65971e) oT j1 ae bS)&&(chkTr (unpackSw 0x61e6867586646cc7120061550610c910f79280f8d77e384b8913183954533533c74181972152d41d82582934945d6) p7 nq an aY))&&(chkTr (unpackSw 0x54959b5c348f4e16cc71e74661266468328c2c41901e241244135f1060638a4) rf rP ae cA))&&(chkTr (unpackSw 0x4c35495a148f5db7c584b7918dd1c220324228518e2da3413c145904415c65c) mN nx ae cy)))&&((((chkTr (unpackSw 0x54a5875cc48b4c850971940d10189f) qi mI al aO)&&(checkNodeS Bn 285214208 134320192 m7 32 32 5 jc))&&(chkTr (unpackSw 0x2db1c32891a121524f45934142131f3933df75c6447136226966df8df7c68968181441030040945d3595496) qV Bn ae eX))&&(eX.all (fun a=>al.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma AL:X uf ad 8:=O (G (G (G l9))) (E ss J) (by decide +kernel)
lemma AN:X 14180208653 ag 8:=U _ (H (G (G l9))) (Z (F (G (G l9))) AL)
lemma Kg:X 30534647836 aD 8:=U _ (I (G (G l9))) (Z (F (I (H lW))) ut)
lemma AO:X 357826581 INP_ALL 5:=U _ (G (H (G l9))) (Y 1370 vG)
lemma u4:X 31138631680 ae 5:=U _ (H (H (G l9))) (Z (F (F (I lV))) yw)
lemma Kh:X 5452595205 ag 4:=U _ (F (H (G l9))) (Z (H (G (I lT))) sW)
lemma Ki:X 335626260 ae 4:=U _ (I (H (G l9))) (Z (F (G (H lV))) r6)
lemma Kj:X mI INP_ALL 3:=O (G (F (G l9))) J (by decide +kernel)
lemma Kk:X 340869120 INP_ALL 3:=U _ (H (F (G l9))) (Y 248 sX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vY:X mq aD 11:=O (F (F (G l9))) (E (Z (H (F (H l8))) xR) (E (Y 3838 sL) (E (Y 3838 u3) (E (Z (H (F (H l8))) AM) (E (Z (H (F (H l8))) AN) (E (Z (I (F (G l9))) uW) (E Kg (E (Z (H (F (H l8))) w1) (E (Z (I (F (G l9))) yG) (E (Y 3838 s5) (E (Y 3838 r7) (E (Y 3838 ro) (E (Y 3838 s8) (E (Y 3838 AO) (E (Z (I (F (G l9))) u4) (E (Y 3838 sc) (E (Z (I (F (G l9))) xE) (E (Z (I (F (G l9))) r6) (E (Z (I (F (G l9))) vS) (E (Z (H (F (H l8))) rp) (E (Z (H (F (H l8))) s7) (E (Z (H (F (H l8))) yK) (E (Z (H (F (H l8))) yL) (E (Z (H (F (H l8))) zO) (E (Z (I (F (G l9))) z9) (E (Z (H (F (H l8))) zN) (E (Z (I (F (G l9))) AF) (E (Z (H (F (H l8))) Kh) (E (Z (I (F (G l9))) Ki) (E (Y 3838 vA) (E (Y 3838 Kj) (E (Y 3838 Kk) J)))))))))))))))))))))))))))))))) (expandR mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 8 (Rt mq 8878571548 i4 aD q5 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11) Kf (all_first u2 (Fn mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 10) 2 Ke (all_next u2 (Fn mq 8878571548 22754201601 q5 0x820820820820820820820820820820820820820820820820 10) 2 5 Kd Kc)))
lemma Kl:X kX aC 11:=U _ (G (I (G l9))) (Z (H (I (G l9))) vY)
lemma Mk:T jw aC 14 [63,oL,lL,mj,kh,jP,kd,jZ,jS,jF]:=killP (F (I (G l9))) Kl
lemma Ml:T jw aq 14 [63,oL,kK,mj,kh,jP,kd,jZ,jS,jF]:=killP (I (I (G l9))) wp
lemma Km:X kX aF 11:=U _ (G (G (H l9))) (Z (H (I (G l9))) vY)
lemma Mm:T jw aF 14 [63,lL,kK,mj,kh,jP,kd,jZ,jS,jF]:=killP (H (G (H l9))) Km
lemma Kn:X mq a2 11:=U _ (F (G (H l9))) (Z (H (I (G l9))) vY)
lemma Mn:T jw a2 14 [oL,lL,kK,mj,kh,jP,kd,jZ,jS,jF]:=killP (I (G (H l9))) Kn
lemma AQ:X 19332071442 ag 4:=U _ (G (H (H l9))) (Z (F (H (G lT))) sU)
lemma AR:X 36507224226 ag 4:=U _ (H (H (H l9))) (Z (F (G (G lU))) so)
lemma AS:X 60129775160 ag 6:=U _ (F (H (H l9))) (Z (G (F (F lZ))) wY)
lemma AP:X Bm ad 7:=O (I (H (H l9))) (E (Y 4087 zE) (E wZ (E (Y 4087 vH) (E (Y 4087 wN) J)))) (by decide +kernel)
lemma xS:X 15445690 ag 7:=U _ (G (F (H l9))) (Z (H (F (H l9))) AP)
lemma xT:X 62292467770 ag 8:=O (F (F (H l9))) (E uD (E vT (E (Y 4094 vp) (E vC (E wX J))))) (by decide +kernel)
lemma Kx:T nC aK 10 []:=N (I (F (H l9))) (E (Y 3966 vp) (E (Z (G (I (H l9))) AQ) (E (Z (G (I (H l9))) vC) (E (Z (G (I (H l9))) AR) (E (Z (G (I (H l9))) uD) (E (Z (G (I (H l9))) vT) (E (Z (G (I (H l9))) ta) (E (Z (G (I (H l9))) AS) (E (Z (G (I (H l9))) xS) (E (Z (G (I (H l9))) xT) (E (Z (H (I (H l9))) yj) (E (Z (H (I (H l9))) zZ) J)))))))))))) (by decide +kernel)
lemma u5:X 45097331328 INP_ALL 5:=U _ (F (I (H l9))) (Y 3235 vo)
lemma AT:X ug INP_ALL 3:=U _ (I (I (H l9))) (Y 488 wm)
lemma AU:X 45097328640 INP_ALL 3:=U _ (G (G (F l9))) (Y 2213 AT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:T nC ag 10 lI:=N (H (G (F l9))) (E xT (E w3 (E xS (E ta (E (Y 4094 w5) (E AS (E wX (E (Y 4094 vo) (E (Y 4094 r9) (E (Y 4094 vp) (E (Y 4094 rk) (E (Y 4094 xO) (E (Y 4094 sC) (E (Y 4094 u5) (E vQ (E vT (E (Y 4094 sy) (E (Y 4094 ry) (E (Y 4094 z5) (E y8 (E uD (E vC (E AQ (E AR (E (Y 4094 wM) (E (Y 4094 As) (E (Y 4094 AT) (E (Y 4094 AU) J)))))))))))))))))))))))))))) (expandR nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 7 (Rq nC 10739648056 i9 ag lI js 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10) Kw (all_first q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 26 Kv (all_next q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 26 15 Ku (all_next q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 41 14 Kt (all_next q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 55 12 Kr (all_next q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 67 28 Kq (all_next q3 (Fn nC 10739648056 51552823426 js 0x820820820820820820820820820820820820820820 9) 95 20 Kp Ko)))))))
lemma Kz:T nC ag 10 []:=B kd (F (G (F l9))) Kx Ky
lemma AV:X nC ag 10:=subRefuteFrom_of_rootFree Kz
lemma KA:X 67628433470 ap 10:=U _ (I (G (F l9))) (Z (G (H (F l9))) AV)
lemma AW:X j1 ag 9:=U _ (H (H (F l9))) (Z (F (I (F lR))) vO)
lemma KB:X 64340623419 ap 9:=U _ (F (H (F l9))) (Z (I (H (F l9))) AW)
lemma AX:X j8 INP_ALL 8:=U _ (G (F (F l9))) (Y 1914 tw)
lemma KC:X 27269529625 ap 8:=U _ (H (F (F l9))) (Z (G (F (I l7))) uW)
lemma Mo:T jw ap 14 k7:=N (F (F (F l9))) (E (Y 3583 tm) (E (Y 3583 sQ) (E (Y 3583 tq) (E (Y 3583 tx) (E xJ (E (Y 3583 q7) (E Aa (E (Y 3583 sP) (E (Y 3583 uX) (E KA (E (Y 3583 uY) (E (Y 3583 sg) (E (Y 3583 uZ) (E (Y 3583 xP) (E xg (E (Y 3583 rD) (E zX (E Ab (E (Y 3583 tf) (E xx (E Ac (E KB (E (Y 3583 uK) (E (Y 3583 th) (E (Y 3583 rz) (E (Y 3583 se) (E (Y 3583 tw) (E (Y 3583 u0) (E (Y 3583 sL) (E (Y 3583 sf) (E (Y 3583 ti) (E (Y 3583 tj) (E (Y 3583 sh) (E (Y 3583 sM) (E xI (E (Y 3583 AX) (E (Y 3583 u3) (E (Y 3583 te) (E (Y 3583 sJ) (E (Y 3583 tg) (E KC (E (Y 3583 tb) (E (Y 3583 q6) (E (Y 3583 sK) (E AJ (E (Y 3583 q0) (E (Y 3583 ql) (E (Y 3583 rB) (E (Y 3583 rC) (E (Y 3583 sI) (E (Y 3583 uI) (E (Y 3583 vL) (E (Y 3583 sG) (E (Y 3583 sH) (E (Y 3583 uF) (E (Y 3583 p8) (E (Y 3583 uA) (E (Y 3583 uC) (E (Y 3583 rx) (E (Y 3583 wR) (E (Y 3583 uB) (E (Y 3583 vB) (E (Y 3583 sD) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma vZ:X nr ae 7:=U _ (I (F (F l9))) (Z (I (H (G l5))) td)
lemma u6:X 41886314496 ae 7:=U _ (G (I (F l9))) (Z (F (I (F l8))) ta)
lemma v0:X 13847808 ae 4:=U _ (H (I (F l9))) (Z (G (G (H l6))) xE)
lemma v2:X 9853248 ae 4:=U _ (F (I (F l9))) (Z (I (I (F l9))) tu)
lemma xU:X p7 ae 7:=U _ (G (G (I l9))) (Z (F (G (F lZ))) vu)
lemma u7:X qX ae 8:=U _ (H (G (I l9))) (Z (I (H (I lR))) vR)
lemma v3:X 59070447040 ae 10:=O (F (G (I l9))) (E vZ (E uT (E s9 (E tn (E u6 (E tu (E v0 (E v2 (E xU (E tv (E u7 J))))))))))) (by decide +kernel)
lemma v4:X 50478382016 ae 10:=U _ (I (G (I l9))) (Z (F (G (G lS))) sN)
lemma v5:X oT ae 9:=U _ (G (H (I l9))) (Z (F (I (F lR))) vO)
lemma KE:X p7 an 8:=U _ (H (H (I l9))) (Z (F (I (H lW))) ut)
lemma AZ:X rf ae 6:=U _ (F (H (I l9))) (Z (F (F (F lZ))) wZ)
lemma xV:X mN ae 5:=U _ (I (H (I l9))) (Z (F (I (H lZ))) wW)
lemma KD:X qi al 4:=U _ (G (F (I l9))) (Z (G (F (I lW))) sr)
lemma AY:X Bn al 5:=O (H (F (I l9))) (E KD J) (by decide +kernel)
lemma v6:X qV ae 5:=U _ (F (F (I l9))) (Z (I (F (I l9))) AY)
abbrev p9:List St:=(Rq kB qY jh ae kM k5 jt 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12).flatMap (kidsL kB k5 jt 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KT:(Rq kB qY jh ae kM k5 jt 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12).all (fun s=>!isGoalW qY s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KS:(p9.take 8).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KR:((p9.drop 8).take 2).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KQ:((p9.drop 10).take 1).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KP:((p9.drop 11).take 5).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KO:((p9.drop 16).take 3).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KN:((p9.drop 19).take 1).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KM:((p9.drop 20).take 1).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KL:((p9.drop 21).take 3).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KK:(p9.drop 24).all (Fn kB qY qZ k5 jt 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ma:((((((((((chkTr (unpackSw 0x4e154958348f5db7e280984a8847908dc1c420324b2851912dd3453833c440230545a04410115965c6dd719) 30064887552 qR ae cO)&&(checkNodeS kB qY qZ k5 jt 0x279e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69659659659659659249249248e38e38e38a28a1861861 12 jd))&&(chkTr (unpackSw lA) p7 n4 aw bi))&&(chkTr (unpackSw jV) 30072227584 qT al cS))&&((((chkTr (unpackSw 0x28a18a41031071c61c8a27a2104004596496) 183040 216320 al cE)&&(checkNodeS kB qY qZ k5 jt 0x279e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69659659659659649249249238e38e38e28a1861861 12 je))&&(aw.all (fun a=>ae.contains a)))&&(checkNodeS p5 3426048 4296768 kk 0 0 5 [])))&&((((chkTr (unpackSw jW) o8 p5 ax eY)&&(eY.all (fun a=>aq.contains a)))&&(checkNodeS 62277263360 10737549312 51539714048 32767 32 32 4 jf))&&(checkNodeS kB qY qZ k5 jt 0x279e79e79e79e79e79e79e69a69a69a69a69a69a69a69659659659659659649249249248e38e38e38e38a28a1861861 12 jg)))&&((((ax.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x7cf8a179b8038498d540f31a3823c845428919c2042d66427036036856c4757003153595495) lF n7 ae co))&&(checkNodeS kB qY qZ k5 jt 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12 jh))&&(kM.all (fun r=>[kh,oL,kK].contains r))))&&(((((((chkKill kB 12 14 ax)&&(chkKill kX 11 14 bp))&&(bp.all (fun a=>ak.contains a)))&&(chkKill kB 12 14 an))&&((((chkKill kB 12 14 aJ)&&(chkKill kB 12 14 aw))&&(chkKill mq 11 14 aD))&&(chkKill kB 12 14 ae)))&&((((chkKill nj 11 14 ds)&&(ds.all (fun a=>ai.contains a)))&&(chkKill mf 10 14 aN))&&(chkKill nj 11 14 aG)))&&((((chkTr (unpackSw n2) o9 nZ ai eZ)&&(eZ.all (fun a=>af.contains a)))&&(chkKill o9 11 14 a1))&&(chkKill nj 11 14 a3))))&&(((((((chkKill nj 11 14 aK)&&(chkKill o9 11 14 ai))&&(chkTr (unpackSw mx) mH mf cZ bA))&&(chkKill mH 10 14 cZ))&&((((chkKill kX 11 14 dt)&&(dt.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x7a314c04808900b1070ca61d2d81d4215197293256497311) lj ke ar cM))&&(chkKill lj 10 14 ar)))&&((((chkTr (unpackSw 0x4d052254459c4845ca7d282484689e78a8cc1ce21224229a1902ce34f3c341b30605b09e0c511d01c15a719) j1 mf bs bA)&&(chkKill j1 10 14 bs))&&(chkKill mH 10 14 bF))&&(chkKill qw 10 14 bE)))&&((((chkTr (unpackSw 0x7555e11434498db2cf6d75630c53cb85d2516a351d08539181720b6144a000230879a18e6604e07175a3) 51254397935 o9 ay e0)&&(e0.all (fun a=>ai.contains a)))&&(checkNodeS jw mm mn jv lM 9066851 14 ji))&&(chkKill nZ 11 14 af))))&&(((((((chkKill kX 11 14 ak)&&(checkNodeS kC pO pa jN 32 34 10 db))&&(chkTr (unpackSw 0x4da50e55a5884a05c27d980d8598878c11db20f24e28f18d2c335e3923c240330144605c09c0da11e01915a65d69c) 630610240 mK ar bl))&&(checkNodeS kC pO pa jN 32 33 10 jj))&&((((chkTr (unpackSw 0x3117a319d61748b0052de75829771721b6951da65425c6d6) 203840 oU aj bD)&&(chkTr (unpackSw 0x48b5875cc54a4c85097a361d31100710b14c0ca04808918b) qD t9 al c2))&&(c2.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x3cc44b40a3073893480c614554b5ca58c4875094c86e476372261f6a16608638e3) 51539807232 ou al a5)))&&((((chkTr (unpackSw 0x10b0230dd08b05115740731f3d93a335f45370a62268a6627568897a184a80b7c98d52881892d4594495514) qN mJ aj aO)&&(checkNodeS uh 8875279872 53284542528 kl ms 0x249218648e28e3 9 jk))&&(chkTr (unpackSw 0x4ca50b54758948c5c87dc81d85989b79e8da1c724c35939b3de41d31a45c0440850c100665e69d6de61e) o7 uh an c2))&&(c2.all (fun a=>aB.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma v7:X 30064887552 ae 5:=U _ (G (G (G ma))) (Z (G (F (F lS))) xB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KZ:T kB an 12 []:=N (H (G (G ma))) (E (Z (H (H (G l6))) sN) (E (Z (H (H (G l6))) v3) (E (Z (H (F (I lQ))) uO) (E (Y 3831 q7) (E (Z (H (H (G l6))) v4) (E (Z (H (H (G l6))) v5) (E (Z (H (H (G l6))) uL) (E Ae (E (Z (H (H (G l6))) rE) (E (Z (H (F (I lQ))) vV) (E (Z (H (H (G l6))) s9) (E (Z (H (H (G l6))) tn) (E (Z (H (H (G l6))) u7) (E KE (E (Y 3831 q6) (E (Z (H (H (G l6))) uT) (E (Z (H (H (G l6))) u6) (E (Z (H (H (G l6))) vZ) (E (Y 3831 q0) (E (Y 3831 ql) (E (Z (H (H (G l6))) uM) (E (Z (H (H (G l6))) sO) (E (Z (H (H (G l6))) AZ) (E (Z (H (F (I lQ))) yf) (E (Y 3831 p8) (E (Y 3831 rx) (E (Y 3831 sD) (E (Y 3831 tc) (E (Z (H (F (I lQ))) vU) (E (Z (H (H (G l6))) tp) (E (Z (H (H (G l6))) xV) (E (Z (H (F (I lQ))) wW) (E (Y 3831 uU) (E (Y 3831 tr) (E (Y 3831 qb) (E (Z (H (F (I lQ))) zD) (E (Y 3831 r8) (E (Y 3831 r9) (E (Y 3831 sp) (E (Y 3831 rk) (E (Y 3831 uQ) (E (Y 3831 uG) (E (Y 3831 sE) (E (Y 3831 rA) (E (Y 3831 q2) (E (Y 3831 sC) (E (Z (H (F (I lQ))) xB) (E (Z (H (H (G l6))) v6) (E (Z (H (H (G l6))) v7) (E (Y 3831 si) (E (Y 3831 u5) (E (Z (H (H (G l6))) u4) (E (Z (H (F (I lQ))) s4) (E (Y 3831 sc) (E (Y 3831 rl) (E (Y 3831 sd) (E (Y 3831 ry) (E (Y 3831 sF) (E (Y 3831 uR) (E (Z (H (H (G l6))) r3) (E (Z (H (F (I lQ))) rr) (E (Z (H (F (I lQ))) xw) (E (Z (H (F (I lQ))) vM) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KF:X p7 aw 8:=U _ (F (G (G ma))) (Z (F (G (F lW))) vs)
lemma KG:X 30072227584 al 6:=U _ (I (G (G ma))) (Z (H (I (G l6))) vU)
lemma A0:X 183040 al 4:=U _ (G (H (G ma))) (Z (H (G (F l3))) w6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KX:T kB aw 12 oI:=N (H (H (G ma))) (E (Z (F (H (G ma))) v4) (E (Z (F (H (G ma))) v3) (E (Z (H (G (G l6))) vW) (E (Y 3837 q7) (E (Z (F (H (G ma))) sN) (E (Z (F (H (G ma))) uL) (E (Z (F (H (G ma))) v5) (E (Z (F (H (G ma))) rE) (E (Z (F (H (G ma))) tv) (E (Z (F (H (G ma))) s9) (E (Z (F (H (G ma))) tn) (E (Z (F (H (G ma))) u7) (E KF (E (Y 3837 q6) (E (Z (F (H (G ma))) uT) (E (Z (F (H (G ma))) vZ) (E (Y 3837 q0) (E (Y 3837 ql) (E (Z (F (H (G ma))) u6) (E (Z (F (H (G ma))) uM) (E (Z (F (H (G ma))) sO) (E (Z (F (H (G ma))) AZ) (E (Y 3837 p8) (E (Y 3837 rx) (E (Y 3837 sD) (E (Y 3837 tc) (E (Z (H (G (G l6))) KG) (E (Z (F (H (G ma))) tp) (E (Z (F (H (G ma))) xV) (E (Y 3837 uU) (E (Y 3837 tr) (E (Y 3837 qb) (E (Y 3837 r8) (E (Y 3837 r9) (E (Y 3837 sp) (E (Y 3837 rk) (E (Y 3837 uQ) (E (Y 3837 uG) (E (Y 3837 sE) (E (Y 3837 rA) (E (Y 3837 q2) (E (Y 3837 sC) (E (Z (F (H (G ma))) v6) (E (Z (F (H (G ma))) v7) (E (Y 3837 si) (E (Y 3837 u5) (E (Z (F (H (G ma))) u4) (E (Y 3837 sc) (E (Y 3837 rl) (E (Y 3837 sd) (E (Y 3837 ry) (E (Y 3837 sF) (E (Y 3837 uR) (E (Y 3837 sj) (E Al (E (Z (F (H (G ma))) tu) (E (Z (F (H (G ma))) v0) (E (Z (F (H (G ma))) v2) (E (Z (F (H (G ma))) vX) (E (Z (H (G (G l6))) Ak) (E (Z (H (G (G l6))) A0) (E (Z (H (G (G l6))) w6) (E (Z (F (H (G ma))) r3) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KH:X p5 aq 5:=O (I (H (G ma))) J (by decide +kernel)
lemma KI:X o8 ax 5:=U _ (G (F (G ma))) (Z (H (F (G ma))) KH)
lemma KJ:X 62277263360 af 4:=O (F (F (G ma))) (E (Y 4063 AU) J) (by decide +kernel)
lemma KV:T kB ax 12 my:=N (I (F (G ma))) (E (Z (I (G (G l6))) xH) (E (Y 3807 q7) (E (Z (G (I (G ma))) sN) (E (Z (G (I (G ma))) v3) (E (Z (G (I (G ma))) v4) (E (Z (I (G (G l6))) Ao) (E (Z (G (I (G ma))) v5) (E (Z (G (I (G ma))) uL) (E (Z (G (I (G ma))) tv) (E (Z (I (G (G l6))) wQ) (E (Z (G (I (G ma))) s9) (E (Z (G (I (G ma))) rE) (E (Z (G (I (G ma))) tn) (E (Z (G (I (G ma))) u7) (E (Z (I (G (G l6))) vt) (E (Z (I (G (G l6))) sx) (E (Y 3807 q6) (E (Y 3807 q0) (E (Y 3807 ql) (E (Z (I (G (G l6))) wK) (E (Z (I (G (G l6))) An) (E (Z (G (I (G ma))) u6) (E (Z (G (I (G ma))) xU) (E (Y 3807 rx) (E (Z (I (G (G l6))) sB) (E (Z (I (G (G l6))) wP) (E (Y 3807 sD) (E (Y 3807 w4) (E (Z (G (I (G ma))) sO) (E (Z (G (I (G ma))) uM) (E (Z (G (I (G ma))) tp) (E (Z (I (G (G l6))) rq) (E (Z (I (G (G l6))) zG) (E (Z (I (G (G l6))) xG) (E (Y 3807 uU) (E KI (E (Y 3807 qb) (E (Y 3807 r8) (E (Y 3807 r9) (E (Y 3807 sp) (E (Y 3807 rk) (E (Y 3807 uG) (E (Y 3807 sE) (E (Y 3807 sC) (E (Z (G (I (G ma))) v6) (E (Z (G (I (G ma))) v7) (E (Y 3807 si) (E (Y 3807 u5) (E (Z (G (I (G ma))) u4) (E (Y 3807 sc) (E (Y 3807 rl) (E (Y 3807 sd) (E (Y 3807 ry) (E (Y 3807 sF) (E (Y 3807 uR) (E (Y 3807 sj) (E (Z (G (I (G ma))) tu) (E (Z (G (I (G ma))) v0) (E (Z (G (I (G ma))) v2) (E (Z (I (G (G l6))) KJ) (E (Z (G (I (G ma))) r3) (E (Z (I (G (G l6))) vb) (E (Z (G (I (G ma))) vX) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KU:X lF ae 4:=U _ (H (I (G ma))) (Z (G (H (I lO))) sv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KW:T kB ae 12 kM:=N (F (I (G ma))) (E Au (E (Y 3839 q7) (E sN (E v3 (E v4 (E v5 (E uL (E tv (E s9 (E rE (E tn (E u7 (E (Y 3839 q6) (E uT (E vZ (E (Y 3839 q0) (E (Y 3839 ql) (E u6 (E xU (E (Y 3839 p8) (E (Y 3839 rx) (E (Y 3839 sD) (E (Y 3839 tc) (E (Y 3839 w4) (E sO (E uM (E tp (E xV (E (Y 3839 uU) (E (Y 3839 tr) (E (Y 3839 qb) (E (Y 3839 r8) (E (Y 3839 r9) (E (Y 3839 sp) (E (Y 3839 rk) (E (Y 3839 uQ) (E (Y 3839 uG) (E (Y 3839 sE) (E (Y 3839 rA) (E (Y 3839 q2) (E (Y 3839 sC) (E v6 (E v7 (E (Y 3839 si) (E (Y 3839 u5) (E u4 (E (Y 3839 sc) (E (Y 3839 rl) (E (Y 3839 sd) (E (Y 3839 ry) (E (Y 3839 sF) (E (Y 3839 uR) (E (Y 3839 sj) (E tu (E v0 (E v2 (E r3 (E vX (E At (E vS (E KU (E (Y 3839 uz) (E (Y 3839 wM) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR kB qY qZ k5 jt 9 (Rq kB qY jh ae kM k5 jt 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12) KT (all_first p9 (Fn kB qY qZ k5 jt 11) 8 KS (all_next p9 (Fn kB qY qZ k5 jt 11) 8 2 KR (all_next p9 (Fn kB qY qZ k5 jt 11) 10 1 KQ (all_next p9 (Fn kB qY qZ k5 jt 11) 11 5 KP (all_next p9 (Fn kB qY qZ k5 jt 11) 16 3 KO (all_next p9 (Fn kB qY qZ k5 jt 11) 19 1 KN (all_next p9 (Fn kB qY qZ k5 jt 11) 20 1 KM (all_next p9 (Fn kB qY qZ k5 jt 11) 21 3 KL KK)))))))))
lemma KY:T kB ae 12 my:=B kh (G (H (H l6))) KV (rootFree_reqMono (I (I (G ma))) KW)
lemma K0:T kB ae 12 oI:=B oL (F (H (H l6))) KX KY
lemma K1:T kB ae 12 []:=B kK (F (G (H l6))) KZ K0
lemma u8:X kB ae 12:=subRefuteFrom_of_rootFree K1
lemma Mp:T jw ax 14 [63,oL,lL,kK,mj,jP,kd,jK,jS,jF]:=killP (G (G (H ma))) (Z (G (I (G ma))) u8)
lemma Mq:T jw bp 14 [63,oL,lL,kK,kh,jP,kd,jK,jS,jF]:=killP (H (G (H ma))) (Z (F (G (H ma))) uJ)
lemma Mr:T jw an 14 [63,oL,lL,mj,kh,jP,kd,jK,jS,jF]:=killP (I (G (H ma))) (Z (H (H (G l6))) u8)
lemma Mt:T jw aJ 14 [63,oL,kK,mj,kh,jP,kd,jK,jS,jF]:=killP (G (H (H ma))) (Z (G (I (F lX))) u8)
lemma Mu:T jw aw 14 [63,lL,kK,mj,kh,jP,kd,jK,jS,jF]:=killP (H (H (H ma))) (Z (F (H (G ma))) u8)
lemma Mv:T jw aD 14 [oL,lL,kK,mj,kh,jP,kd,jK,jS,jF]:=killP (F (H (H ma))) vY
lemma Mw:T jw ae 14 [63,oL,lL,kK,mj,kh,jP,kd,jK,jS,jF]:=killP (I (H (H ma))) u8
lemma Mx:T jw ds 14 [63,oL,lL,kK,mj,jP,jZ,jK,jS,jF]:=killP (G (F (H ma))) (Z (H (F (H ma))) uq)
lemma My:T jw aN 14 [63,oL,lL,kK,kh,jP,jZ,jK,jS,jF]:=killP (F (F (H ma))) vk
lemma Mz:T jw aG 14 [63,oL,lL,mj,kh,jP,jZ,jK,jS,jF]:=killP (I (F (H ma))) (Z (H (H (H l5))) uq)
lemma xW:X o9 ai 11:=U _ (G (I (H ma))) (Z (H (I (H ma))) vi)
lemma MA:T jw a1 14 [63,oL,kK,mj,kh,jP,jZ,jK,jS,jF]:=killP (F (I (H ma))) (Z (I (H (I lX))) xW)
lemma MB:T jw a3 14 [63,lL,kK,mj,kh,jP,jZ,jK,jS,jF]:=killP (I (I (H ma))) (Z (G (H (H l8))) uq)
lemma MC:T jw aK 14 [oL,lL,kK,mj,kh,jP,jZ,jK,jS,jF]:=killP (G (G (F ma))) (Z (H (I (H l9))) uq)
lemma MD:T jw ai 14 [63,oL,lL,kK,mj,kh,jP,jZ,jK,jS,jF]:=killP (H (G (F ma))) xW
lemma K2:X mH cZ 10:=U _ (F (G (F ma))) (Z (F (I (G lV))) vk)
lemma ME:T jw cZ 14 [63,oL,lL,kK,mj,kd,jZ,jK,jS,jF]:=killP (I (G (F ma))) K2
lemma MF:T jw dt 14 [63,oL,lL,kK,kh,kd,jZ,jK,jS,jF]:=killP (G (H (F ma))) (Z (H (H (F ma))) uJ)
lemma K3:X lj ar 10:=U _ (F (H (F ma))) (Z (G (F (F lQ))) xv)
lemma MG:T jw ar 14 jL:=killP (I (H (F ma))) K3
lemma K4:X j1 bs 10:=U _ (G (F (F ma))) (Z (F (I (G lV))) vk)
lemma MH:T jw bs 14 [63,oL,kK,mj,kh,kd,jZ,jK,jS,jF]:=killP (H (F (F ma))) K4
lemma MI:T jw bF 14 [63,lL,kK,mj,kh,kd,jZ,jK,jS,jF]:=killP (F (F (F ma))) wr
lemma MJ:T jw bE 14 jG:=killP (I (F (F ma))) yy
lemma K5:X 51254397935 ay 11:=U _ (G (I (F ma))) (Z (H (I (F ma))) xW)
lemma MK:T jw ay 14 k8:=N (F (I (F ma))) (E (Y 4031 q7) (E xN (E (Y 4031 uE) (E K5 J)))) (by decide +kernel)
lemma ML:T jw af 14 [63,oL,lL,kK,mj,jP,kd,jZ,jK,jS,jF]:=killP (I (I (F ma))) vi
lemma MM:T jw ak 14 [63,oL,lL,kK,kh,jP,kd,jZ,jK,jS,jF]:=killP (G (G (I ma))) uJ
lemma Lk:T kC az 10 []:=N (H (G (I ma))) (E yP J) (by decide +kernel)
lemma K6:X 630610240 ar 8:=U _ (F (G (I ma))) (Z (F (F (I lO))) vw)
lemma Li:T kC ar 10 jO:=N (I (G (I ma))) (E K6 J) (by decide +kernel)
lemma K7:X 203840 aj 4:=U _ (G (H (I ma))) (Z (G (H (G lW))) wq)
lemma K8:X qD al 7:=U _ (H (H (I ma))) (Z (F (H (I ma))) z7)
lemma K9:X 51539807232 al 4:=U _ (I (H (I ma))) (Z (H (I (H lT))) ul)
lemma La:X qN aj 4:=U _ (G (F (I ma))) (Z (F (G (H lO))) s7)
lemma Lb:X uh aB 9:=O (H (F (I ma))) (E (Y 3069 sC) (E (Y 3069 z4) (E zS (E (Z (I (G (F l3))) AY) (E (Z (H (H (F lQ))) K7) (E (Z (I (G (F l3))) K8) (E (Z (H (H (F lQ))) AK) (E (Z (I (G (F l3))) K9) (E (Z (H (H (F lQ))) La) J))))))))) (by decide +kernel)
lemma Lc:X o7 an 9:=U _ (F (F (I ma))) (Z (I (F (I ma))) Lb)
abbrev xY:List St:=(Rq jw mm jp al kW jv q1 0x299249a69238e28a79e38e68e4 14).flatMap (kidsL jw jv q1 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:(Rq jw mm jp al kW jv q1 0x299249a69238e28a79e38e68e4 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:(xY.take 8).all (Fn jw mm mn jv q1 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:(xY.drop 8).all (Fn jw mm mn jv q1 13)=true:=by decide +kernel
abbrev sR:List St:=(Rq jw mm jq ag kT jv jt 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14).flatMap (kidsL jw jv jt 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LH:(Rq jw mm jq ag kT jv jt 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LG:(sR.take 9).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LF:((sR.drop 9).take 3).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
abbrev sS:List St:=((sR.drop 12).take 1).flatMap (kidsL jw jv jt 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LC:((sR.drop 12).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LB:(sS.take 2).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LA:((sS.drop 2).take 3).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:((sS.drop 5).take 7).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:(sS.drop 12).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LE:((sR.drop 12).take 1).all (Fn jw mm mn jv jt 13)=true:=(expandR jw mm mn jv jt 10 ((sR.drop 12).take 1) LC (all_first sS (Fn jw mm mn jv jt 12) 2 LB (all_next sS (Fn jw mm mn jv jt 12) 2 3 LA (all_next sS (Fn jw mm mn jv jt 12) 5 7 Lz Ly))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LD:(sR.drop 13).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
abbrev pb:List St:=(Rq jw mm jr INP_ALL kR jv jt 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14).flatMap (kidsL jw jv jt 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L2:(Rq jw mm jr INP_ALL kR jv jt 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L1:(pb.take 5).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L0:((pb.drop 5).take 1).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
abbrev xZ:List St:=((pb.drop 6).take 1).flatMap (kidsL jw jv jt 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LM:((pb.drop 6).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LL:(xZ.take 12).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LK:(xZ.drop 12).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LZ:((pb.drop 6).take 1).all (Fn jw mm mn jv jt 13)=true:=(expandR jw mm mn jv jt 10 ((pb.drop 6).take 1) LM (all_first xZ (Fn jw mm mn jv jt 12) 12 LL LK))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LY:((pb.drop 7).take 5).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
abbrev x8:List St:=((pb.drop 12).take 1).flatMap (kidsL jw jv jt 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LP:((pb.drop 12).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LO:(x8.take 11).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LN:(x8.drop 11).all (Fn jw mm mn jv jt 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LX:((pb.drop 12).take 1).all (Fn jw mm mn jv jt 13)=true:=(expandR jw mm mn jv jt 10 ((pb.drop 12).take 1) LP (all_first x8 (Fn jw mm mn jv jt 12) 11 LO LN))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LW:((pb.drop 13).take 1).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LV:((pb.drop 14).take 4).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LU:((pb.drop 18).take 2).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LT:((pb.drop 20).take 4).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LS:((pb.drop 24).take 1).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LR:((pb.drop 25).take 2).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LQ:(pb.drop 27).all (Fn jw mm mn jv jt 13)=true:=by decide +kernel
abbrev MS:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nQ:((((((((((checkNodeS kC pO pa jN 32 32 10 jl)&&(chkTr (unpackSw 0x4ce51254f58d4905d182486489f7a420c24c28718c3423863c340130444505a09e0db11901c15d69c6d971e61e) qz oQ aG cQ))&&(cQ.all (fun a=>aN.contains a)))&&(chkTr (unpackSw mS) qX mF ad e1))&&((((e1.all (fun a=>ad.contains a))&&(checkNodeS kC pO pa jN n1 0x8628a49659658e4 10 jm))&&(lx.all (fun r=>[kd,jP,jZ,jF].contains r)))&&(chkTr (unpackSw 0x3423833c4405301446) 42540468711 kC ad c3)))&&((((c3.all (fun a=>ad.contains a))&&(chkTr (unpackSw jW) rZ ke ad cY))&&(checkNodeS jw mm mn jv jt 0x269a69a69a69a69a69a69a59659659659659659659659659659659649249249249249249249248e38e38e38e38a28a2 14 jn))&&(chkTr (unpackSw 0x4d17d264d1ce05034f49d79e18d01c31b50b80c20f08a5a38a471e29212240c5e4156562250) 63265546240 kp ah c4)))&&((((c4.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x848065012026843850d68585532546c13d70577d24cd1ce6453511188a459f29270642479e4991983068cc) 46892497600 kp ah c4))&&(checkNodeS jw mm mn jv oJ 0x289249e49638a58e4925 14 jo))&&(chkTr (unpackSw mx) ui ku al e2)))&&(((((((e2.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x8ce7d281078d89184f14208475a69c2c820a5d4516) 64340868800 ui al e3))&&(e3.all (fun a=>al.contains a)))&&(chkTr (unpackSw uj) 23997187456 nV al cD))&&((((chkTr (unpackSw 0x54950a48b5874cc5c86db61d65e84f81079188d7d28ce0c3005046) m5 mg al bn)&&(chkTr (unpackSw uj) ke lj al c5))&&(c5.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x7ce89178d81084f8d220a69c084516) rZ ke al c5)))&&((((c5.all (fun a=>al.contains a))&&(checkNodeS jw mm mn jv q1 0x299249a69238e28a79e38e68e4 14 jp))&&(chkTr (unpackSw 0x35a39d45941b31e3dc8238df4c25055c158348654420b2c7) 55616683251 kC ag c3))&&(chkTr (unpackSw 0x6db3cf8d87d48977938558160c3249) Bo qS ag cR)))&&((((chkTr (unpackSw nE) 954207800 Bo ag e4)&&(e4.all (fun a=>ag.contains a)))&&(checkNodeS jw mm mn jv jt 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14 jq))&&(chkTr (unpackSw 0x3423854434063013c48238e34da51d5db59e49955c08614569e75d20b2cb) 23991418902 nA INP_ALL dn))))&&(((((((checkNodeS jw mm mn jv jt 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14 jr)&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Lg:T kC an 10 jU:=N (G (G (G nQ))) (E Lc J) (by decide +kernel)
lemma Ld:X qz aG 7:=U _ (H (G (G nQ))) (Z (F (G (G nQ))) yl)
lemma Le:T kC aG 10 jH:=N (H (G (I ma))) (E Ld J) (by decide +kernel)
lemma A3:X qX ad 8:=U _ (I (G (G nQ))) (Z (G (H (G nQ))) vV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:T kC ad 10 lx:=N (H (H (G nQ))) (E (Y 4087 rA) (E (Y 4087 vB) (E vM (E wD (E Aj (E sT (E (Y 4087 sp) (E vE (E td (E A3 J)))))))))) (by decide +kernel)
lemma Lh:T kC ad 10 jH:=B kd (F (I (F lU))) Le (rootFree_reqMono (F (H (G nQ))) Lf)
lemma Lj:T kC ad 10 jU:=B jZ (H (G (G lO))) Lg (rootFree_reqMono (G (F (H l3))) Lh)
lemma Ll:T kC ad 10 jO:=B jP (I (H (I lT))) Li Lj
lemma Lm:T kC ad 10 []:=B jF (I (I (F lU))) Lk Ll
lemma xX:X kC ad 10:=subRefuteFrom_of_rootFree Lm
lemma Ln:X 42540468711 ad 10:=U _ (I (H (G nQ))) (Z (G (F (G nQ))) xX)
lemma Lo:X rZ ad 9:=U _ (H (F (G nQ))) (Z (H (F (I l8))) xQ)
lemma MN:T jw ad 14 k6:=N (F (F (G nQ))) (E (Y 4087 tm) (E (Y 4087 sQ) (E (Y 4087 tq) (E (Y 4087 tx) (E uO (E (Y 4087 q7) (E xA (E (Y 4087 sP) (E (Y 4087 uX) (E xX (E Ln (E (Y 4087 uY) (E (Y 4087 sg) (E (Y 4087 uZ) (E yg (E yE (E xd (E zB (E (Y 4087 rD) (E zW (E uy (E (Y 4087 tf) (E xQ (E Az (E AC (E Lo (E vO (E vV (E (Y 4087 uK) (E (Y 4087 th) (E (Y 4087 rz) (E (Y 4087 se) (E wT (E (Y 4087 u0) (E (Y 4087 tk) (E (Y 4087 sL) (E (Y 4087 sf) (E (Y 4087 ti) (E (Y 4087 tj) (E (Y 4087 sh) (E (Y 4087 sM) (E xF (E (Y 4087 u3) (E A3 (E (Y 4087 te) (E (Y 4087 sJ) (E (Y 4087 tg) (E AL (E un (E (Y 4087 tb) (E (Y 4087 q6) (E AP (E (Y 4087 sK) (E td (E vu (E ss (E (Y 4087 q0) (E vE (E (Y 4087 ql) (E (Y 4087 rB) (E (Y 4087 rC) (E (Y 4087 sI) (E vK J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Lp:X 63265546240 ah 9:=U _ (I (F (G nQ))) (Z (G (I (G nQ))) wl)
lemma Lq:X 46892497600 ah 9:=U _ (H (I (G nQ))) (Z (G (I (G nQ))) wl)
lemma MO:T jw ah 14 k0:=N (F (I (G nQ))) (E wH (E (Y 4091 rD) (E zI (E (Y 4091 uV) (E xy (E (Y 4091 sQ) (E (Y 4091 q7) (E xp (E (Y 4091 sg) (E yc (E Lp (E Lq (E (Y 4091 q2) J))))))))))))) (by decide +kernel)
lemma A4:X ui al 10:=U _ (I (I (G nQ))) (Z (G (G (H nQ))) xA)
lemma Lu:X 64340868800 al 10:=U _ (H (G (H nQ))) (Z (F (G (H nQ))) A4)
lemma Lv:X 23997187456 al 7:=U _ (I (G (H nQ))) (Z (I (H (I lZ))) vF)
lemma Lw:X m5 al 7:=U _ (G (H (H nQ))) (Z (I (H (G l5))) td)
lemma A5:X ke al 9:=U _ (H (H (H nQ))) (Z (F (H (H nQ))) xR)
lemma Lx:X rZ al 9:=U _ (I (H (H nQ))) (Z (G (F (H nQ))) A5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MP:T jw al 14 kW:=N (H (F (H nQ))) (E zC (E (Y 4093 q7) (E (Y 4093 q0) (E (Y 4093 sP) (E vW (E AH (E w2 (E (Y 4093 sQ) (E (Y 4093 tx) (E Lu (E A4 (E zY (E Lv (E Lw (E Lx (E A5 (E A0 J))))))))))))))))) (expandR jw mm mn jv q1 11 (Rq jw mm jp al kW jv q1 0x299249a69238e28a79e38e68e4 14) Lt (all_first xY (Fn jw mm mn jv q1 13) 8 Ls Lr))
lemma LI:X 55616683251 ag 10:=U _ (F (F (H nQ))) (Z (G (F (G nQ))) xX)
lemma A6:X Bo ag 6:=U _ (I (F (H nQ))) (Z (I (F (G l6))) Am)
lemma LJ:X 954207800 ag 6:=U _ (G (I (H nQ))) (Z (H (I (H nQ))) A6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MQ:T jw ag 14 kT:=N (F (I (H nQ))) (E (Y 4094 sQ) (E (Y 4094 tm) (E (Y 4094 tq) (E (Y 4094 tx) (E LI (E (Y 4094 uV) (E (Y 4094 q7) (E (Y 4094 sP) (E (Y 4094 uX) (E AV (E (Y 4094 uY) (E (Y 4094 sg) (E (Y 4094 uZ) (E (Y 4094 tf) (E vN (E wB (E zr (E (Y 4094 uH) (E (Y 4094 rD) (E xR (E AE (E AW (E ze (E (Y 4094 uE) (E AM (E vR (E (Y 4094 th) (E (Y 4094 rz) (E (Y 4094 se) (E (Y 4094 tw) (E (Y 4094 tk) (E (Y 4094 sL) (E (Y 4094 sf) (E (Y 4094 ti) (E (Y 4094 tj) (E (Y 4094 sh) (E (Y 4094 sM) (E (Y 4094 xM) (E (Y 4094 u3) (E xT (E (Y 4094 te) (E (Y 4094 sJ) (E (Y 4094 tg) (E w3 (E zh (E AN (E uw (E wC (E (Y 4094 tb) (E (Y 4094 q6) (E xS (E vF (E (Y 4094 sK) (E zd (E (Y 4094 q0) (E (Y 4094 ql) (E (Y 4094 rB) (E (Y 4094 rC) (E (Y 4094 sI) (E ta (E LJ (E w1 (E A6 J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR jw mm mn jv jt 11 (Rq jw mm jq ag kT jv jt 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14) LH (all_first sR (Fn jw mm mn jv jt 13) 9 LG (all_next sR (Fn jw mm mn jv jt 13) 9 3 LF (all_next sR (Fn jw mm mn jv jt 13) 12 1 LE LD))))
lemma L3:X 23991418902 INP_ALL 5:=U _ (I (I (H nQ))) (Y 2476 rA)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MR:T jw INP_ALL 14 kR:=N (G (G (F nQ))) (E sQ (E tx (E tq (E tm (E uY (E q7 (E uV (E sP (E uX (E uZ (E sg (E rD (E uH (E xP (E tf (E u0 (E u3 (E ti (E uE (E AX (E tw (E sJ (E tj (E te (E tg (E sL (E uK (E sf (E sh (E th (E rz (E se (E tk (E sM (E xM (E q6 (E tb (E sK (E ql (E vL (E q0 (E rB (E rC (E sI (E uI (E sH (E w5 (E sG (E uF (E p8 (E uA (E r7 (E ro (E xO (E vn (E AO (E AI (E z8 (E wV (E L3 (E s5 (E sy (E sj J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR jw mm mn jv jt 11 (Rq jw mm jr INP_ALL kR jv jt 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14) L2 (all_first pb (Fn jw mm mn jv jt 13) 5 L1 (all_next pb (Fn jw mm mn jv jt 13) 5 1 L0 (all_next pb (Fn jw mm mn jv jt 13) 6 1 LZ (all_next pb (Fn jw mm mn jv jt 13) 7 5 LY (all_next pb (Fn jw mm mn jv jt 13) 12 1 LX (all_next pb (Fn jw mm mn jv jt 13) 13 1 LW (all_next pb (Fn jw mm mn jv jt 13) 14 4 LV (all_next pb (Fn jw mm mn jv jt 13) 18 2 LU (all_next pb (Fn jw mm mn jv jt 13) 20 4 LT (all_next pb (Fn jw mm mn jv jt 13) 24 1 LS (all_next pb (Fn jw mm mn jv jt 13) 25 2 LR LQ))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MT:X 68719476735 INP_ALL 14:=coverTop (masks:=MS) (by decide +kernel) (E L4 (E L5 (E L6 (E L7 (E L8 (E L9 (E Ma (E Mb (E Mc (E Md (E Me (E Mf (E Mg (E Mh (E Mi (E Mj (E Mk (E Ml (E Mm (E Mn (E Mo (E Mp (E Mq (E Mr (E Mt (E Mu (E Mv (E Mw (E Mx (E My (E Mz (E MA (E MB (E MC (E MD (E ME (E MF (E MG (E MH (E MI (E MJ (E MK (E ML (E MM (E MN (E MO (E MP (E MQ (E MR J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all MT

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11026188092 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (11026188092 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125394__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.not, [23]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125394__k15_aux

open PEqualNP.Outside.V_meta_125394__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125394__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11026188092 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11026188092 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
