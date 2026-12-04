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
abbrev g2:=0xfffffffffffffff
abbrev g3:=32723560320
abbrev g4:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev g9:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev gL:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gM:=0xffffffffffffffffffffffff
abbrev gN:=68719476735
abbrev gO:=33814218688
abbrev gP:=0x7fffffffffffffff
abbrev gQ:=0x7ffffffffffffffffffffffff
abbrev gR:=59978776055
abbrev gS:=64356335296
abbrev gU:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gY:=528349120
abbrev h7:=58888249344
abbrev h8:=50163878830
abbrev h9:=1056964608
abbrev hB:=68719476672
abbrev hI:=1039404925
abbrev hJ:=0xffffffffffffffff
abbrev hQ:=34905131040
abbrev hU:=17452565520
abbrev hW:=8726282760
abbrev hX:=2181570690
abbrev hk:=63265549952
abbrev i1:=41439723520
abbrev i2:=32723437440
abbrev i3:=16361717760
abbrev i5:=32220243870
abbrev i6:=46903593664
abbrev i7:=61615289408
abbrev iA:=34359738367
abbrev iC:=419432000
abbrev iD:=8521760
abbrev iE:=4363141380
abbrev iJ:=30064887552
abbrev iM:=52949038451
abbrev iO:=0x68e39a20208851482070d41928110759389f6d02447522c6
abbrev iT:=494262109
abbrev iU:=954433536
abbrev iV:=503441310
abbrev iW:=47982840576
abbrev iX:=49073359680
abbrev iY:=0x74c64870b6896ca607
abbrev iZ:=57811406144
abbrev ic:=45812809728
abbrev ie:=50175934510
abbrev ig:=67645734912
abbrev ii:=67628691328
abbrev ij:=16357786575
abbrev im:=460175040
abbrev ip:=27315144000
abbrev ir:=1090785345
abbrev it:=63265546240
abbrev iu:=16361718720
abbrev iv:=0x7ffffffffffffffffffffff
abbrev iy:=6499074688
abbrev j0:=698616384
abbrev j1:=471643456
abbrev j2:=41439723558
abbrev j3:=385971671
abbrev j4:=66588503936
abbrev j5:=64340868800
abbrev j7:=0x820820820820820
abbrev j9:=0x20820820820820820820820820820
abbrev jB:=13086229248
abbrev jC:=41439879168
abbrev jD:=0x820820820820820820
abbrev jE:=58902405120
abbrev jF:=27924209664
abbrev jJ:=51266718656
abbrev jL:=0x9e0dd15b01c05911a8248637a37e36da61d2122512cf1901cd28e3ce3115185574974d7
abbrev jM:=289670208
abbrev jN:=0x20820820820820820820820
abbrev jR:=0x3dc54a04535d4cb6511d77e31454515d775d2cb8e341d58b00331b48960f1957a1
abbrev jS:=16515072
abbrev jV:=0x51359638d4101da21919b29c25d2de66069f6217226e376406009f0211220e3164
abbrev jY:=31625172800
abbrev jZ:=23628087318
abbrev ja:=7029737604
abbrev jc:=7989150
abbrev jd:=738200364
abbrev je:=45108166656
abbrev jf:=54526156800
abbrev jg:=2741045888
abbrev jh:=749912064
abbrev ji:=545392672
abbrev jj:=872628276
abbrev jk:=494143325
abbrev jl:=369188886
abbrev k3:=7036029568
abbrev k5:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev k8:=47256177408
abbrev k9:=0x34d6590417df1c74d344d7591418df2c75d3
abbrev kA:=29451202560
abbrev kB:=60541281280
abbrev kC:=58888249398
abbrev kD:=62292471424
abbrev kE:=53687299200
abbrev kF:=65447116800
abbrev kG:=30072227584
abbrev kH:=32723558400
abbrev kI:=61683447104
abbrev kJ:=2233928386592
abbrev kK:=258048
abbrev kP:=369098774
abbrev kQ:=187433664
abbrev kS:=0x4ce51048d59154f5d21e022219f2a32612e469c084
abbrev kT:=0x55a6d40c22483ce86059971310128740d89f51b5de
abbrev kV:=1048575
abbrev kW:=6923904
abbrev kX:=3670926
abbrev kZ:=2724268672
abbrev kb:=0x7fffffffffffff
abbrev kc:=2080
abbrev ke:=954207744
abbrev kf:=971247168
abbrev kg:=392000960
abbrev kk:=14176748352
abbrev kl:=38664145152
abbrev km:=0x8638e36896cb74a70c6076482152572d62981931d40c51453d1451
abbrev kn:=15036056448
abbrev ko:=50163878784
abbrev kp:=56705664
abbrev kq:=25087967232
abbrev kr:=0x20820820820820820820820820
abbrev ks:=0x20820820820820820
abbrev kt:=323749056
abbrev ku:=528222175
abbrev kv:=443025024
abbrev kw:=65446874880
abbrev kx:=15270936576
abbrev ky:=10740040320
abbrev kz:=15270936590
abbrev l3:=681576960
abbrev l5:=133152
abbrev l6:=187433675
abbrev l7:=184550080
abbrev l8:=511305600
abbrev lA:=460064448
abbrev lB:=255652800
abbrev lC:=766958400
abbrev lD:=0xa10e216401f060123
abbrev lG:=4294967295
abbrev lI:=7014973444
abbrev lJ:=7012878980
abbrev lK:=6482379392
abbrev lL:=0x20820820820820820820820820820820
abbrev lM:=6492783236
abbrev lN:=9865003339
abbrev lP:=0x85f0c13cd74c64870b6896c760a553
abbrev lQ:=0xc185f6896c774c60a64870b3cd553
abbrev lR:=0x259649249249248e38e38e28a2861
abbrev lS:=0xc53d15576cb25d86364874c607689
abbrev lU:=352321557
abbrev lV:=903089525
abbrev lW:=559942148
abbrev lX:=479462777
abbrev lY:=603982116
abbrev lZ:=9150170671482912
abbrev la:=0x8c67c2885803844781
abbrev lc:=39258687744
abbrev ld:=47994374912
abbrev le:=64440241920
abbrev lf:=0x8c68037818448857c2
abbrev lg:=39258685476
abbrev lh:=25087967255
abbrev li:=43160961066
abbrev lj:=24696157632
abbrev lk:=43150999850
abbrev ll:=63265312384
abbrev lm:=59978776000
abbrev ln:=26241180928
abbrev lp:=44711283264
abbrev lq:=23628088726
abbrev lr:=55616683200
abbrev lt:=42530245095
abbrev lu:=29451093696
abbrev lv:=251720640
abbrev lw:=443131520
abbrev lx:=170394240
abbrev ly:=453097152
abbrev lz:=7989120
abbrev m0:=4032
abbrev m1:=0x209249249249249249218628a2
abbrev m4:=1573254
abbrev m5:=5858688
abbrev mA:=0x820820820820820820820820820
abbrev mB:=50163875886
abbrev mC:=27924211328
abbrev mD:=65431392000
abbrev mE:=45108169344
abbrev mF:=60144455168
abbrev mG:=54539059200
abbrev mH:=53700201600
abbrev mI:=10740080640
abbrev mJ:=15270993920
abbrev mK:=58902183990
abbrev mL:=23628178816
abbrev mM:=15036113792
abbrev mN:=58902183936
abbrev mO:=20719939584
abbrev mP:=57996217728
abbrev mQ:=44166807616
abbrev mR:=41875933671
abbrev mS:=61683447163
abbrev mT:=57797729600
abbrev mU:=57982283190
abbrev mV:=57982062006
abbrev mW:=25082033600
abbrev mX:=59978550775
abbrev mY:=10740040330
abbrev md:=40349206848
abbrev me:=19629416448
abbrev mf:=22900985856
abbrev mg:=19327426578
abbrev mh:=39268122624
abbrev mi:=91542
abbrev mj:=49404182574
abbrev mk:=13089374208
abbrev ml:=21815623680
abbrev mm:=31625054016
abbrev mn:=23991508992
abbrev mo:=56707203072
abbrev mq:=32212379520
abbrev mr:=32220120960
abbrev ms:=30072112896
abbrev mt:=23997186048
abbrev mu:=15032386432
abbrev mv:=21480161280
abbrev mw:=19332072576
abbrev mx:=57996438912
abbrev my:=23628177408
abbrev mz:=53687296000
abbrev n0:=494262080
abbrev n1:=318846144
abbrev n2:=436315776
abbrev n3:=469804314
abbrev n4:=443131546
abbrev n5:=306709632
abbrev n6:=822287424
abbrev n8:=117440967
abbrev n9:=889412981
abbrev nO:=201327372
abbrev nP:=754977645
abbrev nQ:=620759397
abbrev nR:=805503024
abbrev nS:=340787220
abbrev nT:=187432960
abbrev nU:=494260224
abbrev nV:=238551950
abbrev nW:=426086400
abbrev nX:=971476992
abbrev nY:=425985600
abbrev nZ:=443025050
abbrev nc:=0x820820820820
abbrev nd:=2736786048
abbrev nf:=7036029572
abbrev oa:=956538432
abbrev ob:=971480640
abbrev ox:=7456540
abbrev oy:=116508
abbrev oz:=5591061
abbrev p0:=25088062912
abbrev pA:=45812812416
abbrev pB:=0x823923924924921862
abbrev pC:=25088061440
abbrev pD:=58888028214
abbrev pE:=33636996
abbrev pF:=40802191782
abbrev pG:=45801799722
abbrev pH:=61083749888
abbrev pI:=61069069824
abbrev pJ:=44722031168
abbrev pK:=15036056462
abbrev pL:=0x15204e11108f0d000d
abbrev pM:=11995710144
abbrev pN:=0x44d7591418df2c75d3
abbrev pO:=25087968704
abbrev pP:=11995710155
abbrev pQ:=46892321515
abbrev pR:=61606114368
abbrev pS:=44234965312
abbrev pT:=16110060480
abbrev pU:=0x7591418df44d2c75d3
abbrev pV:=13847808
abbrev pW:=16361779200
abbrev pX:=49085156160
abbrev pY:=24702092736
abbrev pZ:=24702092759
abbrev pm:=47994372096
abbrev pn:=40349204480
abbrev po:=56720621568
abbrev pp:=52958594368
abbrev ps:=49085153280
abbrev pt:=51875291136
abbrev pu:=66537656128
abbrev pv:=30541874944
abbrev pw:=29451091968
abbrev px:=10907811840
abbrev py:=0x6e266076472361f6a1
abbrev qP:=0x463524d865e1cc7e4
abbrev qR:=0xc53d15576dd24b863
abbrev r3:=6494880384
abbrev r4:=9866838336
abbrev r5:=7516193223
abbrev r6:=1039404864
abbrev rS:=262143
abbrev rT:=1022365500
abbrev rU:=4852811776
abbrev rV:=5453905920
abbrev rW:=7012958208
abbrev rX:=6543114246
abbrev rY:=2734754432
abbrev rZ:=7031753344
abbrev tJ:=3146508
abbrev tK:=6374020
abbrev tL:=1615130
abbrev tM:=6923930
abbrev vK:=637534246
abbrev vL:=100687878
abbrev vM:=403485760
abbrev vN:=436209306
abbrev vO:=443129856
abbrev vQ:=0x3fffffffffffff
abbrev vR:=906190902
abbrev vS:=954437120
abbrev vT:=352407573
abbrev a1:=inpA 2314
abbrev a2:=inpA 504
abbrev a3:=inpA 1428
abbrev a4:=inpA 394
abbrev a5:=inpA 2322
abbrev a6:=inpA 1234
abbrev a7:=inpA 2744
abbrev a8:=inpA 154
abbrev a9:=inpA 3484
abbrev aA:=inpA 2043
abbrev aB:=inpA 3575
abbrev aC:=inpA 3807
abbrev aD:=inpA 3551
abbrev aE:=inpA 4029
abbrev aF:=inpA 3581
abbrev aG:=inpA 2039
abbrev aH:=inpA 792
abbrev aI:=inpA 786
abbrev aJ:=inpA 2898
abbrev aK:=inpA 3070
abbrev aL:=inpA 2834
abbrev aM:=inpA 906
abbrev aN:=inpA 3579
abbrev aO:=inpA 3831
abbrev aP:=inpA 3963
abbrev aQ:=inpA 4030
abbrev aR:=inpA 3069
abbrev aS:=inpA 3951
abbrev aT:=inpA 3965
abbrev aU:=inpA 3837
abbrev aV:=inpA 1318
abbrev aW:=inpA 2216
abbrev aX:=inpA 2448
abbrev aY:=inpA 1285
abbrev aZ:=inpA 3063
abbrev ac:=inpA 4063
abbrev ad:=inpA 3583
abbrev ae:=inpA 3967
abbrev af:=inpA 2047
abbrev ag:=inpA 4087
abbrev ah:=inpA 4079
abbrev ai:=inpA 4094
abbrev aj:=inpA 4093
abbrev ak:=inpA 3839
abbrev al:=inpA 2015
abbrev an:=inpA 3071
abbrev ao:=inpA 3935
abbrev ap:=inpA 4091
abbrev aq:=inpA 4031
abbrev ar:=inpA 1106
abbrev au:=inpA 2031
abbrev aw:=inpA 2045
abbrev ax:=inpA 3567
abbrev ay:=inpA 3039
abbrev az:=inpA 3959
abbrev b2:=inpA 3612
abbrev b3:=inpA 1292
abbrev b4:=inpA 1246
abbrev b5:=inpA 1422
abbrev b6:=inpA 1420
abbrev b7:=inpA 1423
abbrev b8:=inpA 990
abbrev b9:=inpA 1564
abbrev bA:=inpA 1676
abbrev bB:=inpA 219
abbrev bC:=inpA 218
abbrev bD:=inpA 3348
abbrev bE:=inpA 1679
abbrev bF:=inpA 1494
abbrev bG:=inpA 1624
abbrev bH:=inpA 1948
abbrev bI:=inpA 3333
abbrev bJ:=inpA 1844
abbrev bK:=inpA 3077
abbrev bL:=inpA 1157
abbrev bM:=inpA 1818
abbrev bN:=inpA 216
abbrev bO:=inpA 1415
abbrev bP:=inpA 1429
abbrev bQ:=inpA 2953
abbrev bR:=inpA 922
abbrev bS:=inpA 726
abbrev bT:=inpA 1874
abbrev bU:=inpA 1882
abbrev bV:=inpA 778
abbrev bW:=inpA 3508
abbrev bX:=inpA 1694
abbrev bY:=inpA 1871
abbrev bZ:=inpA 3930
abbrev bd:=inpA 1239
abbrev bf:=inpA 1780
abbrev bg:=inpA 2232
abbrev bh:=inpA 921
abbrev bi:=inpA 1548
abbrev bj:=inpA 1974
abbrev bk:=inpA 1419
abbrev bl:=inpA 2046
abbrev bn:=inpA 3582
abbrev bo:=inpA 2835
abbrev bp:=inpA 1169
abbrev bq:=inpA 2826
abbrev br:=inpA 1105
abbrev bs:=inpA 1304
abbrev bt:=inpA 3252
abbrev bu:=inpA 1449
abbrev bv:=inpA 2842
abbrev bw:=inpA 3418
abbrev bx:=inpA 3838
abbrev bz:=inpA 3850
abbrev c0:=inpA 3674
abbrev c1:=inpA 2993
abbrev c2:=inpA 1724
abbrev c3:=inpA 3262
abbrev c4:=inpA 3542
abbrev c5:=inpA 3513
abbrev c6:=inpA 2074
abbrev c7:=inpA 1558
abbrev c8:=inpA 1554
abbrev c9:=inpA 3388
abbrev cA:=inpA 1357
abbrev cB:=inpA 2674
abbrev cC:=inpA 3966
abbrev cD:=inpA 1204
abbrev cE:=[(jk,11)]
abbrev cF:=inpA 1370
abbrev cG:=inpA 2904
abbrev cH:=inpA 2484
abbrev cI:=inpA 3349
abbrev cJ:=inpA 2010
abbrev cK:=inpA 1958
abbrev cL:=inpA 3676
abbrev cM:=inpA 3610
abbrev cN:=inpA 2464
abbrev cO:=inpA 432
abbrev cP:=[(mr,8),(pv,8),(32723435520,7),(ms,7),(kn,7),(kv,6),(23628088704,6),(mt,6),(27924104832,6),(kx,6),(jB,5),(mk,5),(21480080640,5),(ml,5),(mu,5),(ky,5),(12888048384,5),(px,4),(mw,4)]
abbrev cQ:=inpA 2234
abbrev cR:=inpA 210
abbrev cS:=inpA 1691
abbrev cT:=inpA 1690
abbrev cU:=[(l8,10),(im,10)]
abbrev cV:=[(kq,9)]
abbrev cW:=inpA 1521
abbrev cX:=inpA 1933
abbrev cY:=inpA 1276
abbrev cZ:=[(ly,9)]
abbrev ca:=inpA 1941
abbrev cb:=inpA 2014
abbrev cc:=inpA 1183
abbrev cd:=inpA 1846
abbrev ce:=inpA 3509
abbrev cf:=inpA 2728
abbrev cg:=inpA 2734
abbrev ch:=inpA 1170
abbrev ci:=inpA 3900
abbrev cj:=inpA 3384
abbrev ck:=inpA 651
abbrev cl:=inpA 2650
abbrev cm:=inpA 4023
abbrev cn:=inpA 4015
abbrev co:=inpA 4027
abbrev cp:=inpA 3999
abbrev cq:=inpA 2353
abbrev cr:=inpA 1510
abbrev cs:=inpA 2481
abbrev ct:=inpA 2995
abbrev cu:=inpA 1807
abbrev cv:=inpA 2866
abbrev cw:=inpA 3823
abbrev cx:=inpA 3835
abbrev cy:=inpA 3055
abbrev cz:=inpA 3067
abbrev d0:=[(426088000,9),(nU,9),(357912597,9),(jk,10),(486659933,10),(nW,7),(357912576,7),(153391104,5),(151032384,5),(jM,5),(289669137,5),(85196805,5),(85217280,5),(285283392,5),(285282321,5),(83906565,5),(ox,8)]
abbrev d1:=[(15732540,9),(nP,9),(lV,10),(jk,10),(11537196,7),(jd,7),(9439524,5),(nO,5),(nS,5),(613416996,5)]
abbrev d2:=[(ms,7)]
abbrev d3:=[(nW,6),(iU,6)]
abbrev d4:=inpA 1784
abbrev d5:=inpA 2416
abbrev d6:=inpA 696
abbrev d7:=inpA 405
abbrev d8:=[(ic,7),(l3,5),(ky,5)]
abbrev d9:=[(ld,9),(kn,7),(ko,8),(ky,5),(i1,5),(ic,6),(kx,6)]
abbrev dA:=[(im,10)]
abbrev dB:=inpA 1880
abbrev dC:=[(lA,9)]
abbrev dD:=inpA 850
abbrev dE:=inpA 1398
abbrev dF:=inpA 1672
abbrev dG:=inpA 1946
abbrev dH:=inpA 986
abbrev dI:=inpA 970
abbrev dJ:=[(738377728,5)]
abbrev dK:=inpA 2449
abbrev dL:=[(iW,7),(md,7),(jB,5),(5452595520,5),(pn,4)]
abbrev dM:=[(419534400,8),(218157888,8),(kk,8),(iJ,7),(mf,7)]
abbrev dN:=[(13634868,8),(357826581,8),(886046772,8),(nP,9),(nQ,7),(834931776,7),(lV,11)]
abbrev dO:=[(55834578176,5),(47982837760,5)]
abbrev dP:=[(55848209664,8),(pm,8),(65431146240,8),(55834578176,5),(56706990080,5)]
abbrev dQ:=[(rT,11)]
abbrev dR:=[(15036055566,6)]
abbrev dS:=[(55848209664,8),(po,8),(md,7),(mh,5),(55834578176,5),(lc,5),(56706990080,5),(53448281152,7),(kl,5)]
abbrev dT:=[(k8,7),(iW,7),(mk,5),(kl,5),(mh,5),(jB,5)]
abbrev dU:=[(5452595520,5),(jB,5)]
abbrev dV:=[(kk,6)]
abbrev dW:=[(mk,5),(rV,5),(mh,5),(pn,4)]
abbrev dX:=[(md,7),(rV,5),(21480080640,5),(ml,5),(kl,5),(mh,5),(5452595520,5),(lc,5),(56922213696,7),(57811402752,7),(55848209664,8)]
abbrev dY:=[(56922213696,7),(57811402752,7),(md,7),(5452595520,5),(kl,5),(mh,5),(lc,5),(rV,5),(21480080640,5),(ml,5),(pn,4)]
abbrev dZ:=[(mn,6),(mo,6),(jC,6),(jf,6)]
abbrev da:=inpA 3998
abbrev db:=inpA 1959
abbrev dc:=inpA 626
abbrev dd:=inpA 1402
abbrev de:=inpA 2675
abbrev df:=inpA 627
abbrev dg:=inpA 1520
abbrev dh:=inpA 2531
abbrev di:=inpA 344
abbrev dj:=inpA 1750
abbrev dk:=inpA 3314
abbrev dl:=inpA 3260
abbrev dm:=inpA 1526
abbrev dn:=[(lm,11)]
abbrev dp:=inpA 2714
abbrev dq:=inpA 3742
abbrev dr:=inpA 2465
abbrev ds:=inpA 2324
abbrev dt:=inpA 600
abbrev du:=inpA 860
abbrev dv:=inpA 2906
abbrev dw:=inpA 1482
abbrev dx:=inpA 1483
abbrev dy:=[(l3,5),(ic,6),(pJ,7),(lp,5),(j0,7)]
abbrev dz:=inpA 1470
abbrev e0:=[(it,10)]
abbrev e1:=[(mH,7),(kE,7),(kW,7),(mF,8),(mC,8),(mz,5)]
abbrev e2:=[(kD,10)]
abbrev e3:=[(jF,8)]
abbrev e4:=[(kD,9),(ll,9),(lw,8),(mC,8),(mF,7),(pH,7),(jF,7),(jf,6),(ke,6),(kv,6),(kW,6),(ic,6),(iU,6),(27924104832,6),(vO,6),(n2,6),(27917395584,6),(mG,6),(mH,6),(kE,6),(939757056,6),(63250108032,5),(ky,5),(mI,5),(pI,4),(me,4),(px,4),(mw,4)]
abbrev e5:=inpA 3642
abbrev e6:=inpA 2682
abbrev e7:=[(mt,8),(lz,9),(kG,9),(mC,8)]
abbrev e8:=[(kx,8),(lz,9),(mC,9),(kG,8)]
abbrev e9:=[(mo,7),(56706990080,5),(i1,5),(jf,6)]
abbrev eA:=[(oy,7),(n2,7),(mi,7)]
abbrev eB:=[(kP,5)]
abbrev eC:=[(oy,8)]
abbrev eD:=[(mi,8)]
abbrev eE:=[(mi,7),(234881934,6),(234939264,6),(n2,6),(oy,7),(49932,5)]
abbrev eF:=[(lz,8),(lA,8),(lw,8),(n0,9),(lB,9),(234939264,6),(m5,6),(3728256,6),(374956032,6),(kt,6),(nY,6),(n1,6),(nW,6),(kv,6),(n2,6),(kW,6),(kg,10)]
abbrev eG:=[(lz,8),(lA,8),(lw,8),(n0,9),(lB,9),(234939264,6),(m5,6),(3728256,6),(374956032,6),(kt,6),(nY,6),(n1,6),(nW,6),(kv,6),(n2,6),(kW,6),(im,10)]
abbrev eH:=[(lz,8),(lA,8),(lw,8),(n0,9),(lB,9),(m5,6),(3728256,6),(374956032,6),(kt,6),(nY,6),(n1,6),(nW,6),(kv,6),(n2,6),(kW,6)]
abbrev eI:=[(lw,8),(tM,7),(nZ,7)]
abbrev eJ:=[(jM,5)]
abbrev eK:=[(kt,7),(374956032,6),(m5,6),(357913920,7)]
abbrev eL:=[(mC,8),(lw,8),(pA,8),(61083979264,9),(it,9),(ky,5),(lx,5),(715653120,5),(l3,5),(27917395584,6),(n2,6),(jF,6),(iU,6),(it,10)]
abbrev eM:=[(h7,8),(jl,6),(jj,6),(j2,6),(pD,7),(vK,4),(vR,7)]
abbrev eN:=[(iW,6)]
abbrev eO:=inpA 3477
abbrev eP:=[(pF,6),(234881934,6),(15032386446,6),(iW,6),(jd,6),(j2,6),(ko,7),(mB,7),(2860,4),(lc,4),(38654708004,4),(vK,4),(pG,4),(47982840620,7),(ko,8)]
abbrev eQ:=[(234881934,6),(jd,6),(ko,7),(j2,7)]
abbrev eR:=[(lc,4)]
abbrev eS:=[(15267267456,5),(41439725952,5)]
abbrev eT:=[(234881934,6),(15032386446,6),(j2,6),(ko,7)]
abbrev eU:=[(pF,6),(234881934,6),(15032386446,6),(iW,6),(jd,6),(j2,6),(ko,7),(mB,7),(2860,4),(lc,4),(38654708004,4),(vK,4),(pG,4),(47982840620,7),(jd,7)]
abbrev eV:=[(pF,6),(234881934,6),(15032386446,6),(iW,6),(jd,6),(j2,6),(mB,7),(2860,4),(lc,4),(pG,4)]
abbrev eW:=inpA 2737
abbrev eX:=[(pI,4)]
abbrev eY:=[(it,9),(kD,9),(ll,9),(61083979264,9),(lw,8),(pA,8),(mC,8),(mF,7),(pH,7),(ic,7),(jf,6),(ke,6),(kv,6),(kW,6),(iU,6),(27924104832,6),(jF,6),(vO,6),(n2,6),(27917395584,6),(mG,6),(mH,6),(kE,6),(939757056,6),(63250108032,5),(je,5),(ky,5),(lx,5),(l3,5),(6391296,5),(715653120,5),(pI,4),(me,4),(px,4),(mw,4)]
abbrev eZ:=[(jF,7),(iU,7),(mG,6),(jf,6),(ic,6)]
abbrev ea:=[(kQ,7)]
abbrev eb:=[(kQ,7),(187478720,8),(lw,8),(iC,5),(l7,5),(104000,5),(6391296,5),(lx,5),(nW,6),(nT,5),(nY,6),(ly,9)]
abbrev ec:=[(kQ,7),(187478720,8),(lw,8),(iC,5),(l7,5),(104000,5),(6391296,5),(lx,5),(nW,6),(nT,5),(nY,6),(426088000,9)]
abbrev ed:=[(kQ,7),(lw,8),(iC,5),(l7,5),(104000,5),(6391296,5),(lx,5),(nW,6),(nT,5),(nY,6)]
abbrev ee:=[(1820,5),(3670030,5)]
abbrev ef:=[(oy,7),(7866270,8),(3728256,6),(kW,7)]
abbrev eg:=[(kv,6),(vN,4)]
abbrev eh:=inpA 1678
abbrev ei:=[(mn,7),(jC,7),(mz,5)]
abbrev ej:=[(oy,7),(7456512,7),(7866270,8),(7454720,5),(3727360,5),(3670030,5),(6391296,5),(3728256,6),(7341852,6),(tM,7),(7454748,6),(lz,9)]
abbrev ek:=[(ox,8),(7866270,8),(lz,8),(tM,7),(oy,7),(7456512,7),(mi,6),(kW,6),(m5,6),(3728256,6),(7341852,6),(7454748,6),(kX,6),(6391296,5),(1820,5),(3670030,5),(7454720,5),(3727360,5)]
abbrev el:=[(kW,7),(kX,6),(3728256,6),(7341852,6),(6817408,5),(49932,5),(oy,7),(5858710,9)]
abbrev em:=[(n0,10),(im,10)]
abbrev en:=[(lv,9),(ly,9)]
abbrev eo:=[(nU,9)]
abbrev ep:=[(lv,9)]
abbrev er:=[(ic,6),(kx,6),(j2,7)]
abbrev es:=[(mB,7),(ic,7),(3670030,5)]
abbrev et:=[(15036055566,6),(mB,7),(613416996,5),(rX,5)]
abbrev eu:=[(mk,5),(px,4)]
abbrev ev:=[(ic,6),(mB,7),(mh,5),(mj,7),(kz,8)]
abbrev ew:=inpA 3505
abbrev ex:=[(ic,6),(15036055566,6),(kx,6),(mB,7),(41449685030,7)]
abbrev ey:=inpA 3001
abbrev ez:=inpA 1692
abbrev f0:=[(kC,9),(mU,9),(mW,9),(25082032151,9),(lt,9),(42530404800,9),(h7,8),(57982283136,8),(25082032128,8),(lj,7),(pD,7),(vR,7),(mR,7),(mV,7),(41876093376,7),(md,6),(nQ,6),(jj,6),(mf,6),(jf,6),(mi,6),(jl,6),(jC,6),(mn,6),(mo,6),(j2,6),(n1,6),(kE,6),(pF,6),(mO,6),(n6,6),(n8,6),(vT,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(r5,5),(me,4),(vK,4),(pn,4),(lc,4),(vL,4),(lg,4),(38654708004,4)]
abbrev f1:=[(511303680,9),(im,10),(j3,10),(jE,10),(32220120990,10),(j5,11),(59992968640,11),(jJ,11),(67612438462,12)]
abbrev f2:=[(jh,8),(mP,9),(56720834560,9),(it,10)]
abbrev f3:=[(7633661952,7),(mJ,8),(mI,5),(11814043648,5),(7633633280,5),(kx,6)]
abbrev f4:=[(ke,7)]
abbrev f5:=[(pV,8),(55834791168,8),(kf,9),(lC,10),(1022365440,8),(oa,8)]
abbrev f6:=[(iX,9)]
abbrev f7:=[(1022607360,9),(oa,9),(mx,10),(lC,10),(mD,10),(pV,7)]
abbrev f8:=[(ii,13)]
abbrev f9:=[(939753472,5),(jf,6)]
abbrev fA:=[(kn,7),(pT,8),(mu,5),(5452595520,5),(jB,5),(7633633280,5),(rV,5),(mk,5),(11998593024,6),(kx,6),(12888048384,5)]
abbrev fB:=[(i3,8),(16357786560,8),(46892321472,7),(50175934464,8),(ko,7),(i6,9),(42540468672,8),(238551040,5),(je,5),(kQ,6),(kn,6),(iu,10)]
abbrev fC:=[(16106128335,7),(16357785615,7),(kk,6),(mu,5),(7633633280,5)]
abbrev fD:=[(n8,6),(16106128335,7),(16357785615,7),(218104640,5)]
abbrev fE:=[(n8,6),(234881934,6),(16106128335,7),(16357785615,7),(pP,6),(16357786560,8)]
abbrev fF:=[(234881934,6),(16106128335,7),(16357785615,7),(l7,5)]
abbrev fG:=[(15032386446,6),(7633633287,6),(n8,6),(234881934,6),(184550091,5)]
abbrev fH:=inpA 1011
abbrev fI:=inpA 483
abbrev fJ:=[(i6,9),(iu,9),(42540468672,8),(i3,8),(16357786560,8),(50175934464,8),(ko,7),(pJ,7),(46892321472,7),(42530245056,7),(7635468736,6),(iW,6),(md,6),(j0,6),(kn,6),(ic,6),(kx,6),(kQ,6),(11998593024,6),(15267267456,5),(41439725952,5),(pM,5),(7633633728,5),(lp,5),(40812153216,5),(7635468288,5),(11814044352,5),(je,5),(ky,5),(238551040,5),(11814043648,5),(119275968,4),(7518028224,4),(pn,4),(lc,4),(px,4)]
abbrev fK:=[(511303680,9),(j5,11),(59992968640,11),(jJ,11)]
abbrev fL:=[(mT,10),(n9,10)]
abbrev fM:=[(jf,7),(n6,7),(n1,7),(mO,7),(kE,7)]
abbrev fN:=[(lr,10),(mU,9),(n9,9),(jl,6),(pD,7),(mV,7),(kC,9),(j3,9)]
abbrev fO:=[(mT,10),(j3,10)]
abbrev fP:=inpA 2547
abbrev fQ:=inpA 1365
abbrev fR:=[(j3,10),(kC,9),(mU,9),(mW,9),(25082032151,9),(lt,9),(42530404800,9),(h7,8),(57982283136,8),(25082032128,8),(lj,7),(pD,7),(vR,7),(42530245056,7),(mR,7),(mV,7),(41876093376,7),(mn,7),(md,6),(nQ,6),(jj,6),(mf,6),(jf,6),(mi,6),(jl,6),(jC,6),(mo,6),(j2,6),(n1,6),(kE,6),(pF,6),(mO,6),(n6,6),(n8,6),(vT,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(7633633728,5),(r5,5),(kP,5),(mz,5),(79040,5),(me,4),(vK,4),(pn,4),(lc,4),(vL,4),(lg,4),(38654708004,4)]
abbrev fS:=[(mH,7),(mG,7),(pH,7),(pI,4),(27924104832,6)]
abbrev fT:=[(lt,10)]
abbrev fU:=[(mX,11)]
abbrev fV:=[(nQ,7),(n8,7),(pD,7),(mV,7)]
abbrev fW:=[(mX,10),(kC,9),(mU,9),(mW,9),(25082032151,9),(lt,9),(42530404800,9),(h7,8),(57982283136,8),(25082032128,8),(lj,7),(pD,7),(vR,7),(mR,7),(mV,7),(41876093376,7),(nQ,7),(n8,7),(md,6),(jj,6),(mf,6),(jf,6),(mi,6),(jl,6),(jC,6),(mn,6),(mo,6),(j2,6),(n1,6),(kE,6),(pF,6),(mO,6),(n6,6),(vT,6),(7633633287,6),(620910912,6),(117469632,6),(216372,6),(41439725952,5),(r5,5),(lY,5),(rX,5),(me,4),(vK,4),(pn,4),(lc,4),(vL,4),(lg,4),(38654708004,4)]
abbrev fX:=[(25082032128,8),(lt,9),(mO,6),(jj,7),(83906565,5),(jC,7)]
abbrev fY:=[(mU,10)]
abbrev fZ:=[(lr,10)]
abbrev fa:=[(817892352,5),(l3,5)]
abbrev fb:=[(ke,8)]
abbrev fc:=[(lz,9),(kG,9),(mL,9),(kH,10),(kx,7),(mr,8),(kv,7)]
abbrev fd:=[(kv,8),(mM,9),(kH,10),(23997276160,8)]
abbrev fe:=inpA 939
abbrev ff:=inpA 2467
abbrev fg:=[(lz,8),(mC,8),(mq,8),(kG,8),(mL,8),(mr,8),(mM,8),(32220241920,8),(iJ,6),(ms,6),(kW,6),(kn,6),(23628088704,6),(27924104832,6),(m5,6),(3728256,6),(jF,6),(27917395584,6),(15036112896,6),(30072225792,6),(mw,4)]
abbrev fh:=[(mJ,9),(l8,10),(32220243840,10),(i2,10),(kv,7),(kx,7),(kG,8),(mC,8),(23997276160,8),(mw,5),(mI,5),(ml,5),(19634061312,5),(mk,5),(vO,6),(jF,6)]
abbrev fj:=[(le,9),(i2,10),(50175937408,10),(mx,10),(67628687360,11),(67612438400,11),(hk,11),(k8,7),(mJ,8),(mq,8),(ll,9),(kF,9),(i1,5),(jB,5),(mh,5),(mI,5),(kl,5),(mu,5),(27917395584,6),(15036112896,6),(30072225792,6),(23628088704,6),(64440483840,7),(j4,12)]
abbrev fk:=[(67628687360,11),(67612438400,11),(hk,11),(i2,10),(50175937408,10),(mx,10),(jE,10),(kH,10),(32220243840,10),(ll,9),(kF,9),(kw,9),(kD,9),(49404373888,9),(50164067200,9),(50176122880,9),(le,9),(ld,9),(mJ,8),(mq,8),(h7,8),(lw,8),(ko,8),(lz,8),(mC,8),(kG,8),(mL,8),(mr,8),(mM,8),(23997276160,8),(32220241920,8),(57982283136,8),(pv,8),(64440483840,7),(32723435520,7),(mF,7),(pH,7),(k8,7),(iW,7),(ms,7),(kn,7),(my,7),(jF,7),(27917395584,6),(15036112896,6),(30072225792,6),(23628088704,6),(iJ,6),(jf,6),(jC,6),(mn,6),(mo,6),(ke,6),(kv,6),(kW,6),(mt,6),(ic,6),(i1,5),(jB,5),(mh,5),(mI,5),(kl,5),(mu,5)]
abbrev fl:=[(pM,5)]
abbrev fm:=[(kq,8),(5768576,5),(kt,6),(7633633728,5)]
abbrev fn:=[(pM,5),(184550091,5)]
abbrev fo:=[(46892321472,7),(pP,6),(184550091,5)]
abbrev fp:=[(ly,8),(46892321472,7),(29444126400,9),(46892497600,8),(79040,5),(mz,5),(436314112,5),(kE,6),(27917395584,6),(n1,6),(n2,6),(pM,5),(mO,6),(jf,6),(ly,9)]
abbrev fq:=[(29444126400,9),(46892497600,8),(ly,8),(46892321472,7),(jf,6),(n1,6),(n2,6),(27917395584,6),(kE,6),(mO,6),(n6,6),(939757056,6),(63250108032,5),(pM,5),(lp,5),(688036416,5),(mz,5),(79040,5),(436314112,5),(pI,4),(me,4)]
abbrev fr:=[(42530245056,7),(7635468736,6),(40812153216,5),(7635468288,5)]
abbrev fs:=inpA 1683
abbrev ft:=inpA 3634
abbrev fu:=[(pO,9),(42540468672,8),(kq,8),(mN,8),(mP,8),(42530245056,7),(7635468736,6),(md,6),(kt,6),(23628088704,6),(mt,6),(mG,6),(mH,6),(20724842496,6),(41439725952,5),(7633633728,5),(40812153216,5),(7635468288,5),(5768576,5),(4981952,5),(119275968,4),(7518028224,4),(pn,4),(lc,4),(mw,4)]
abbrev fv:=[(pM,5),(7633633728,5),(15267267456,5)]
abbrev fw:=[(46892321472,7),(ky,5),(kQ,6),(11998593024,6)]
abbrev fx:=[(i3,8),(16357786560,8),(46892321472,7),(50175934464,8),(ko,7),(i6,9),(42540468672,8),(238551040,5),(je,5),(kQ,6),(kn,6),(i3,9)]
abbrev fy:=[(kn,7),(pT,8),(mu,5),(ky,5),(5452595520,5),(jB,5),(7633633280,5),(rV,5),(mk,5),(11998593024,6),(kx,6),(12888048384,5),(i3,9)]
abbrev fz:=[(kn,7),(mu,5),(ky,5),(7633633280,5),(i3,8),(16357786560,8)]
abbrev g0:=[iE,hU,ir,hX,h9,kK,m0,jS]
abbrev g1:=[iE,hU,hX,hQ,ig]
abbrev g5:=[iE,hU,ir,hX,hQ,63,ig]
abbrev g6:=[hU,ir,hW,h9,m0,jS,ig]
abbrev g7:=[hU,ir,hX,hQ,h9,ig]
abbrev g8:=[hU,ir,hX,hW,hQ,h9,kK,m0,jS,ig]
abbrev gA:=[(i3,9)]
abbrev gB:=inpA 1786
abbrev gC:=[(i2,9),(iu,9),(lu,9),(lA,8),(mr,8),(pw,7),(32723435520,7),(nY,7),(kt,6),(kv,6),(ms,6),(kn,6),(23628088704,6),(mt,6),(27924104832,6),(kx,6),(kQ,6),(20724842496,6),(11998593024,6),(7635468288,5),(11814044352,5),(iC,5),(218104640,5),(119275968,4),(7518028224,4),(px,4),(mw,4)]
abbrev gD:=[(lA,8),(mr,8),(lu,9),(i2,9),(iu,9),(kv,6),(kt,6),(20724842496,6),(mt,6),(kQ,6),(kx,6),(nY,6),(27924104832,6),(23628088704,6),(kn,6),(ms,6),(7635468288,5),(119275968,4),(7518028224,4),(31632656192,10)]
abbrev gE:=[(lA,8),(mr,8),(kq,8),(16357786560,8)]
abbrev gF:=[(lA,8),(mr,8),(lu,9),(i2,9),(iu,9),(kv,6),(kt,6),(20724842496,6),(mt,6),(kQ,6),(kx,6),(nY,6),(27924104832,6),(23628088704,6),(kn,6),(ms,6),(7635468288,5),(119275968,4),(7518028224,4)]
abbrev gG:=inpA 2042
abbrev gH:=[(gS,12),(gY,11),(67628687360,11),(1039654720,11),(gO,11),(33806219200,11),(33814343680,11),(903306560,10),(mD,10),(32220243840,10),(mT,10),(ob,10),(49404373888,9),(i6,9),(42530404800,9),(50164067200,9),(50176122880,9),(lC,9),(kw,9),(i2,9),(n0,9),(lB,9),(it,9),(kD,9),(ll,9),(kF,9),(iu,9),(mW,9),(62159822400,9),(lu,9),(51254397888,9),(55848422656,9),(56720834560,9),(1022607360,9),(iX,8),(oa,8),(h7,8),(lw,8),(lz,8),(kf,8),(lA,8),(mC,8),(mq,8),(kG,8),(mL,8),(mr,8),(mM,8),(23997276160,8),(32220241920,8),(57982283136,8),(ke,7),(mH,6),(kE,6),(jC,6),(11717376,6),(620910912,6),(55834578176,5),(886046720,5),(738377728,5),(47982837760,5),(203840,5),(939753472,5),(l3,5)]
abbrev gI:=[(pV,8)]
abbrev gJ:=[(15978240,9),(r6,10),(lC,10),(gS,12),(67612438462,12),(gR,12),(ke,7),(oa,8),(mV,8),(hB,14)]
abbrev gK:=[(67612438462,12),(gS,12),(gR,12),(67628687360,11),(511305630,11),(1039654720,11),(gO,11),(33806219200,11),(33814343680,11),(gY,11),(32220243840,10),(lt,9),(ie,9),(766774125,9),(kw,9),(494260253,9),(lB,9),(h8,9),(50176122880,9),(lh,9),(57996217782,9),(lC,9),(i2,9),(n0,9),(kD,9),(ll,9),(kC,9),(mK,9),(kF,9),(iu,9),(mU,9),(mW,9),(25082032151,9),(42530404800,9),(49404373888,9),(50164067200,9),(ij,9),(lu,9),(h7,8),(mC,8),(mL,8),(mM,8),(ox,8),(pK,8),(lA,8),(lw,8),(lz,8),(kf,8),(41876093376,7),(620910912,6),(ms,6),(vT,6),(jd,6),(11998593024,6),(216372,6),(kt,6),(mH,6),(20724842496,6),(md,6),(7633633287,6),(n6,6),(iJ,6),(184550091,5)]
abbrev gT:=[hU,ir,hX,hW,hQ,h9,kK,jS,ig]
abbrev gV:=[hU,ir,hX,hW,hQ,h9,jS,ig]
abbrev gW:=[iE,hU,ir,hX,hQ,h9,m0,63,ig]
abbrev gX:=[iE,hU,ir,hX,hQ,h9,63,ig]
abbrev gZ:=[hU,ir,hX,hQ,h9,jS,ig]
abbrev ga:=[(oa,8),(63250345600,9),(939753472,5),(687868480,5),(jf,6),(n6,6)]
abbrev gb:=[(iX,8)]
abbrev gc:=[(886259712,8),(j5,11),(jC,7),(j0,7),(51254397888,9),(kw,9),(mh,5),(i1,5),(886046720,5),(613564416,5)]
abbrev ge:=[(lq,8),(pY,7),(24702091287,7),(r5,5)]
abbrev gf:=[(l3,5),(ic,6),(pJ,7),(lp,5)]
abbrev gg:=[(ob,10),(iU,7),(kD,9),(it,9),(62159822400,9),(i6,9),(ll,9),(jf,6),(mH,6),(53448281152,7),(mF,7)]
abbrev gh:=[(ly,9),(kD,10)]
abbrev gi:=[(it,10),(im,10)]
abbrev gj:=[(22906490880,9),(mW,9),(kg,9),(kt,6),(n1,6),(117469632,6),(lj,7)]
abbrev gk:=[(29451204288,11)]
abbrev gl:=[(hk,11)]
abbrev gm:=[(426088000,9)]
abbrev gn:=[(ob,10)]
abbrev gp:=[(kf,8),(lA,8),(mC,8),(lw,8),(ll,9),(kE,6),(jf,6),(ic,6),(n6,6),(939757056,6),(mO,6),(20724842496,6),(kQ,6),(27917395584,6),(vO,6),(lp,5),(688036416,5),(11814044352,5)]
abbrev gq:=[(kq,9),(i3,9)]
abbrev gr:=[(kf,9)]
abbrev gt:=[(33294124992,10)]
abbrev gu:=[(mr,9)]
abbrev gv:=[(ky,5)]
abbrev gw:=[(mr,8),(31146116928,8),(528222144,9),(iu,9),(16106128320,6),(32212256640,6),(kk,6),(22906406208,7),(31632656192,10)]
abbrev gx:=[(lA,8),(mr,8),(iu,9),(6817408,5),(l7,5),(mu,5),(nY,6),(ms,6)]
abbrev gy:=[(lu,10),(iu,10)]
abbrev gz:=[(iu,10),(i2,10)]
abbrev h5:=[hU,ir,hX,hW,jS]
abbrev h6:=[hU,hW]
abbrev hC:=[iE,hU,ir,hX,hQ,h9,kK,m0,63,ig]
abbrev hE:=[iE,hU,ir,hX,hW,h9,m0,jS,ig]
abbrev hG:=[iE,hU,hX,hQ,63,ig]
abbrev hH:=[hU,hW,h9,m0,jS,ig]
abbrev hO:=[iE,hU,ir,hX,hW,h9,kK,m0,jS]
abbrev hV:=[hU,ir,hX,hQ,ig]
abbrev hY:=[hU,ir,h9,kK,m0,jS]
abbrev hZ:=[iE,hU,ir,hW,h9,m0,jS,ig]
abbrev i0:=[hU,ir,hW,hQ]
abbrev i4:=[hU,hX,hW,hQ]
abbrev i8:=[iE,hU,hX,hW]
abbrev i9:=[ir,hX,hW,ig]
abbrev iB:=[h9,m0,jS,ig]
abbrev iF:=[m0,jS]
abbrev iG:=[63,m0,kK,jS,h9,ig,ir,iE,hW,hU,hQ]
abbrev iH:=[hU,ir,hQ]
abbrev iI:=[hU,hX,hQ]
abbrev iK:=[hQ]
abbrev iL:=[ir,hX,ig]
abbrev iN:=[63,kK,jS,h9,ig,ir,hX,iE,hW,hU]
abbrev iP:=[kK,m0,jS,ig]
abbrev iQ:=[hU,h9,m0,jS,ig]
abbrev iR:=[h9,kK,m0,jS]
abbrev iS:=[63,m0,kK,jS,ig,ir,iE,hW,hU,hQ]
abbrev ia:=[h9,m0,jS]
abbrev ib:=[iE,hU,ir,hX,hQ,ig]
abbrev ik:=[iE,hU,hX,hQ]
abbrev il:=[hU,ir,hX,hQ]
abbrev io:=[iE,hU,ir,h9,kK,m0,jS]
abbrev iq:=[hU,ir,hX,jS]
abbrev iw:=[hU,hQ]
abbrev ix:=[63,m0,kK,jS,h9,ig,ir,hX,iE,hW,hU,hQ]
abbrev iz:=[hU]
abbrev j6:=[hU,hX,jS]
abbrev j8:=[h9,m0]
abbrev jG:=[hW,h9,63]
abbrev jH:=[hW,h9,63,ig]
abbrev jI:=[hX,h9,63,ig]
abbrev jK:=[jS]
abbrev jO:=[hU,hW,hQ]
abbrev jP:=[iE,hU,hQ]
abbrev jQ:=[hU,ir]
abbrev jT:=[hU,hX,hW]
abbrev jU:=[hX,h9,ig]
abbrev jW:=[iE,hU,hW]
abbrev jX:=[iE,hU,ir,hX,hW,jS]
abbrev jb:=[hU,h9,kK,m0,jS]
abbrev k0:=[jS,ig]
abbrev k4:=[kK,m0,jS]
abbrev k6:=[hX,jS]
abbrev kL:=[h9,ig]
abbrev kM:=[hW,hQ]
abbrev kN:=[ir,ig]
abbrev kO:=[h9,kK,m0,jS,ig]
abbrev kR:=[hW,h9]
abbrev kY:=[h9]
abbrev kd:=[iE,hU,ir,hW,hQ]
abbrev kh:=[ig]
abbrev lH:=[m0]
abbrev m9:=[kK]
abbrev n7:=[hX,hW]
abbrev ns:=[hW,hU]
abbrev oA:=[hW]
abbrev qQ:=[h9,kK]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jp:((((((((((checkNodeS kP 33554436 335544338 255 0 0 4 [])&&(chkTr (unpackSw 0x38669209e82420c51835e6460527e41cc4d840471011c8a228a59631c6040107a218a496) 738377728 kP af bp))&&(bp.all (fun a=>ak.contains a)))&&(checkNodeS jh 538984448 210927616 rS 32 34 7 dJ))&&((((aA.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x6956d87576566147130950d71530580161148648e37e37a33953d34543573184162152542d61d3197298) 13634868 jh aK aH))&&(aH.all (fun a=>aA.contains a)))&&(chkTr (unpackSw 0x69538320371440228e10859a8a061630419000a49c7a26583461d204c4de7e43ca244758) 357826581 jh aK aH)))&&((((chkTr (unpackSw 0x3a10a136006046416442312331f01f3e20e2) pm jh al aH)&&(chkTr (unpackSw 0x8038468c58847817c26956d87577166136542032452c42861811c25575d73d2451) 886046772 pm aK aH))&&(aH.all (fun a=>al.contains a)))&&(checkNodeS k8 4297067008 42959110400 kV 0 0 6 [])))&&((((chkTr (unpackSw 0x8e21442ca5dc51b49955e59d4da45e39b3193dc41d35a75c) iW k8 ac bq)&&(bq.all (fun a=>ac.contains a)))&&(chkTr (unpackSw lP) md iW ac aL))&&(aL.all (fun a=>ac.contains a))))&&(((((((chkTr (unpackSw k9) lU kP ak bp)&&(chkTr (unpackSw 0x68238520150480671441729310459689860831348a78c3544dc7de3d6852458) m4 lU ai br))&&(br.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x441ca3504994dc51b55a59d5de7e2) nO m4 ai a4))&&((((a4.all (fun a=>ai.contains a))&&(chkTr (unpackSw lD) jB nO ac aI))&&(aI.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x85f8df89f6896c774a70c60b64824b2c75535d35930c11411013cd44d40d) 5452595520 jB ac aI)))&&((((aI.all (fun a=>ac.contains a))&&(checkNodeS me 2181103616 17448312832 511 0 0 3 []))&&(chkTr (unpackSw 0x7de88681284c79805d0910cb01735b3c93156c8614196) vK me INP_ALL cD))&&(chkTr (unpackSw 0x6590a10e216405f02012334d1c74d3) pn vK INP_ALL dK)))&&((((checkNodeS iX 4848617984 44224741696 iA ji 613300321 8 dL)&&(chkTr (unpackSw la) nP iX ai aJ))&&(aJ.all (fun a=>ac.contains a)))&&(chkTr (unpackSw la) jd iW ai aL))))&&(((((((chkTr (unpackSw lQ) nQ jd ai aL)&&(aL.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x81784b8dd7857d16936c775970560164d21824c2c12851861d25585d34834cf0c10503d244d) 834931776 iW an aL))&&(chkTr (unpackSw 0x69c6dd75965d0840c51410458228638df7e338a3cb44734930c4082162572d31d51982945145545d34d7) 419534400 jh aE aH))&&((((chkTr (unpackSw 0x69c7596590841410418228df7df38a3c944734c30840b2162552d31d8194297516) 218157888 jh aE aH)&&(chkTr (unpackSw 0x69c75965908414104181084f8cd7d278e89138a3c944734c30840b2162552d31d81942975d34d3) kk jh aE aH))&&(chkTr (unpackSw jL) jj jd ah aL))&&(chkTr (unpackSw 0x69074a6446167220910e214b04501712381284a8cc7cb79888c4493513154092c81945d44d7) iJ jj ad bI)))&&((((bI.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x6cc84b3c95470c88dd45b5d915a79731501442112008e) iJ iJ aj aV))&&(aV.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6d385f3cd5472590c17478df44d5d92d314171758b6955096544c8) mf iJ aq aV)))&&((((checkNodeS jY 4311826944 27313345856 kb ji 596519074 10 dM)&&(aE.all (fun a=>aj.contains a)))&&(aE.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x8c87ca88780c84978b14a04910b0880cc00745a35c41939e3db31d7546567136986d56172c91c928720a5d54d5593516) lV jY aK bJ))))&&(((((((bJ.all (fun a=>aE.contains a))&&(checkNodeS hI lW lX iv kJ 2238290999523 11 dN))&&(aK.all (fun a=>ai.contains a)))&&(aK.all (fun a=>an.contains a)))&&((((chkTr (unpackSw 0x8cc7c888b80a84978714c04810b0890ca0074583544173963d531369c20a) jk jY aQ bJ)&&(checkNodeS hI lW lX iv 32 32 11 cE))&&(chkTr (unpackSw 0x6dd65d61d0c504500580f8518d27d078e88d3cd35124b1cb18b5574d7497) po jh al aH))&&(chkTr (unpackSw iY) 55848209664 po al bs)))&&((((bs.all (fun a=>al.contains a))&&(chkTr (unpackSw jL) nR nO ah aI))&&(chkTr (unpackSw 0x6846c67436426017050860c68228643963d84553543134172182552d61d4193297) nS nR ai bK))&&(bK.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma r7:X kP ak 4:=O (G (G (G jp))) J (by decide +kernel)
lemma tN:X 738377728 af 4:=U _ (H (G (G jp))) (Z (F (G (G jp))) r7)
lemma oc:X jh aA 7:=O (I (G (G jp))) (E (Z (G (H (G jp))) tN) J) (by decide +kernel)
lemma vZ:X 13634868 aK 7:=U _ (H (H (G jp))) (Z (F (H (G jp))) oc)
lemma v0:X 357826581 aK 7:=U _ (I (H (G jp))) (Z (F (H (G jp))) oc)
lemma tO:X pm al 7:=U _ (G (F (G jp))) (Z (F (H (G jp))) oc)
lemma v2:X 886046772 aK 7:=U _ (H (F (G jp))) (Z (F (F (G jp))) tO)
lemma oW:X k8 ac 6:=O (I (F (G jp))) J (by decide +kernel)
lemma nt:X iW ac 6:=U _ (G (I (G jp))) (Z (H (I (G jp))) oW)
lemma qT:X md ac 6:=U _ (F (I (G jp))) (Z (I (I (G jp))) nt)
lemma r8:X lU ak 4:=U _ (G (G (H jp))) (Z (F (G (G jp))) r7)
lemma qS:X m4 ai 4:=U _ (H (G (H jp))) (Z (F (G (H jp))) r8)
lemma r9:X nO ai 4:=U _ (I (G (H jp))) (Z (G (H (H jp))) qS)
lemma lT:X jB ac 4:=U _ (H (H (H jp))) (Z (F (H (H jp))) r9)
lemma oX:X 5452595520 ac 4:=U _ (I (H (H jp))) (Z (G (F (H jp))) lT)
lemma od:X me INP_ALL 3:=O (H (F (H jp))) J (by decide +kernel)
lemma oB:X vK INP_ALL 3:=U _ (F (F (H jp))) (Y 1204 od)
lemma nu:X pn INP_ALL 3:=U _ (I (F (H jp))) (Y 2449 oB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oe:X iX ac 8:=O (G (I (H jp))) (E nt (E qT (E lT (E oX (E (Y 4063 nu) J))))) (by decide +kernel)
lemma qV:X nP ai 8:=U _ (H (I (H jp))) (Z (F (I (H jp))) oe)
lemma qU:X jd ai 6:=U _ (I (I (H jp))) (Z (I (I (G jp))) nt)
lemma se:X nQ ai 6:=U _ (G (G (F jp))) (Z (H (G (F jp))) qU)
lemma v3:X 834931776 an 6:=U _ (F (G (F jp))) (Z (I (I (G jp))) nt)
lemma vU:X 419534400 aE 7:=U _ (I (G (F jp))) (Z (F (H (G jp))) oc)
lemma vV:X 218157888 aE 7:=U _ (G (H (F jp))) (Z (F (H (G jp))) oc)
lemma vW:X kk aE 7:=U _ (H (H (F jp))) (Z (F (H (G jp))) oc)
lemma sc:X jj ah 6:=U _ (F (H (F jp))) (Z (H (G (F jp))) qU)
lemma oY:X iJ ad 6:=U _ (I (H (F jp))) (Z (G (F (F jp))) sc)
lemma vX:X iJ aj 6:=U _ (H (F (F jp))) (Z (F (F (F jp))) oY)
lemma vY:X mf aq 6:=U _ (I (F (F jp))) (Z (F (F (F jp))) oY)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sd:X jY aE 10:=O (G (I (F jp))) (E vU (E vV (E vW (E (Z (H (I (F jp))) vX) (E (Z (F (I (F jp))) vY) J))))) (by decide +kernel)
lemma v4:X lV aK 10:=U _ (I (I (F jp))) (Z (G (G (I jp))) sd)
lemma w3:T hI aK 11 []:=N (H (G (I jp))) (E vZ (E v0 (E v2 (E (Z (F (G (I jp))) qV) (E (Z (F (G (I jp))) se) (E (Z (I (G (I jp))) v3) (E v4 J))))))) (by decide +kernel)
lemma tP:X jk aQ 10:=U _ (G (H (I jp))) (Z (G (G (I jp))) sd)
lemma w1:T hI aQ 11 iz:=N (H (H (I jp))) (E tP J) (by decide +kernel)
lemma tQ:X po al 7:=U _ (F (H (I jp))) (Z (F (H (G jp))) oc)
lemma sg:X 55848209664 al 7:=U _ (I (H (I jp))) (Z (G (F (I jp))) tQ)
lemma tR:X nR ah 4:=U _ (H (F (I jp))) (Z (F (H (H jp))) r9)
lemma sf:X nS ai 4:=U _ (F (F (I jp))) (Z (I (F (I jp))) tR)
abbrev sn:List St:=(Rq iZ rU dY ac iK kb ks 0x259249249249228a2 9).flatMap (kidsL iZ kb ks 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wc:(Rq iZ rU dY ac iK kb ks 0x259249249249228a2 9).all (fun s=>!isGoalW rU s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v9:(sn.take 60).all (Fn iZ rU pp kb ks 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v8:(sn.drop 60).all (Fn iZ rU pp kb ks 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jn:((((((((((chkTr (unpackSw 0x1231640a00e102205f5915d250e54f4904cd8918d280d84e78f7d071175268f6d060d64e38e3ce30e208248188) mg nS ac bs)&&(bs.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x8c47d68a281085c78a0581040920de00c4583544163943da30865771c69660b2d81d52972142561944d3596) je mg ad bL))&&(bL.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x54a6ca26204134d4c76531df7d91454515cb7572e38dd10140d59f707299893509689221) iC je ad aW)&&(aW.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6e485e3d255824c0c662179b30f495189003723660) 55834578176 iC af ar))&&(ar.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0xc63d255e6d824c86404334f4db6551c97e110340f59571b2898a100330f49b6151897a1) 47982837760 je af aW)&&(checkNodeS 65431146240 4831840768 60599305472 lG kc 2210 7 dO))&&(al.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x3926a409e80620c5183526460647de1cc4d872312361f01f6e20e2) 56706990080 kP af bp)))&&((((checkNodeS kw 4838132224 60608742656 g2 ji 630597794 10 dP)&&(chkTr (unpackSw 0x8443c48c64467813018854058033837c2342) rT kw bl bM))&&(bM.all (fun a=>al.contains a)))&&(checkNodeS hI lW lX iv 32 32 11 dQ)))&&(((((((chkTr (unpackSw 0x8646956d875671761365424c0c63d2) kl jB ac aI)&&(chkTr (unpackSw 0x2de21b19925c29d1da45e39b3193dc41d35a) mh kl ac a1))&&(a1.all (fun a=>ac.contains a)))&&(checkNodeS nT 52428800 135004160 511 0 0 4 []))&&((((chkTr (unpackSw 0x5436c62423c58414db65e0461de35d7d959571810329b41589348960c00619e31b79e50f6922188125d2764) lY nT ai bN)&&(bN.all (fun a=>ad.contains a)))&&(chkTr (unpackSw lD) lc lY ac a5))&&(a5.all (fun a=>ai.contains a))))&&((((checkNodeS jf 2717974528 51808182272 kV 0 0 5 [])&&(chkTr (unpackSw 0x8c57c388280684478114210344b34940838c3ca30774864c70968b6ca6072c91cb2895d74d5595) mi jf INP_ALL bt))&&(chkTr (unpackSw 0x1991da21b25c29d2de4994da51b55c59d5de) jl mi INP_ALL bO))&&(chkTr (unpackSw 0x3a16952153636570457d11dd4cb4647582d870b29731f6131933e26d6256) jZ jl INP_ALL bP)))&&((((chkTr (unpackSw 0x1041445965d68a28e271c75c41045028a2ca) 15036055566 jZ INP_ALL bu)&&(checkNodeS mj 6444548100 42959634474 lG 32 32 6 dR))&&(chkTr (unpackSw 0x990d315f04710d81e8587cc8926d564970f2152562d81931d62903953d4458313356416557) 53448281152 mj af bQ))&&(bQ.all (fun a=>ac.contains a)))))&&(((((((checkNodeS iZ rU pp kb lZ 0x258e59659638a2 10 dS)&&(al.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8c48037858468817c22ca18b5dc51b49d55e5994da450311) jk iZ bn cF))&&(cF.all (fun a=>al.contains a)))&&((((chkTr (unpackSw 0x2152562d82971931d4) mk jB ac aI)&&(checkNodeS ld 4833937920 43160436992 iA hQ 38177486945 8 dT))&&(chkTr (unpackSw 0x81985c8dd89b79e7da68d6d075170f61264e2132562d72951981d45185930910d014d11200f04e) 426088000 ld ah bv))&&(bv.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x81985b8dd89e79c7da6936d575771861665420d24f2d12921901ce5d70900cd15211100f04e451) nU iX ah aJ)&&(chkTr (unpackSw 0x8c48037868428817c51420040c51022ca18a2482885dc51b49e55a5994dd4503103ce40e75a61c6dd71a) nV ld ai bv))&&(chkTr (unpackSw 0x304908f0db11516118920e25a2942e03153543913dd4174634975595df61b69d7627a1823) lv nV ak bR))&&(bR.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x39909a81e21d51c34d65904d7d21d14d045f15f2e35e240710758a3014843c4) 357912597 lv ah bS)&&(bS.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x8df1412d921b19e25c29d1da5d345e39b3193dc41d35a759) rV kl ac a1))&&(chkTr (unpackSw km) 21480080640 jB ac aI))))&&(((((((chkTr (unpackSw 0x8638e36dd75d2152572d62981931d45585d70c51453d1451) ml jB ac aI)&&(checkNodeS kk 4311745024 9865003328 rS kc kc 5 dU))&&(checkNodeS mm 4311745024 27313308992 134217727 32 32 6 dV))&&(chkTr (unpackSw 0x8e07e289f14204410144e35040d7546567136956d86172c81ca2875d64d6) 56922213696 mm ac bT))&&((((bT.all (fun a=>ac.contains a))&&(checkNodeS ps 4850712576 44234440704 lG iD 9050209 6 dW))&&(chkTr (unpackSw 0x8630c524b5573d16dd) 57811402752 ps ac cG))&&(cG.all (fun a=>ac.contains a))))&&((((checkNodeS iZ rU pp kb ks 0x218a2924924924922 9 dX)&&(checkNodeS iZ rU pp kb ks 0x259249249249228a2 9 dY))&&(ac.all (fun a=>a==hQ||al.contains a)))&&(chkTr (unpackSw la) lV iZ ai bw)))&&((((bw.all (fun a=>ac.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma tS:X mg ac 4:=U _ (G (G (G jn))) (Z (H (G (G jn))) sf)
lemma oC:X je ad 4:=U _ (F (G (G jn))) (Z (I (G (G jn))) tS)
lemma l9:X iC ad 4:=U _ (G (H (G jn))) (Z (H (H (G jn))) oC)
lemma qW:X 55834578176 af 4:=U _ (F (H (G jn))) (Z (I (H (G jn))) l9)
lemma tT:X 47982837760 af 4:=U _ (G (F (G jn))) (Z (H (H (G jn))) oC)
lemma v5:X 65431146240 al 7:=O (H (F (G jn))) (E (Z (F (F (G jn))) qW) (E (Z (F (F (G jn))) tT) J)) (by decide +kernel)
lemma sh:X 56706990080 af 4:=U _ (I (F (G jn))) (Z (F (G (G jp))) r7)
lemma tU:X kw al 10:=O (G (I (G jn))) (E sg (E tO (E v5 (E (Z (F (F (G jn))) qW) (E (Z (F (F (G jn))) sh) J))))) (by decide +kernel)
lemma tV:X rT bl 10:=U _ (H (I (G jn))) (Z (F (I (G jn))) tU)
lemma wY:T hI bl 11 jQ:=N (I (I (G jn))) (E tV J) (by decide +kernel)
lemma ng:X kl ac 4:=U _ (G (G (H jn))) (Z (G (F (H jp))) lT)
lemma oh:X mh ac 4:=U _ (H (G (H jn))) (Z (F (G (H jn))) ng)
lemma p3:X nT ad 4:=O (I (G (H jn))) J (by decide +kernel)
lemma qX:X lY ai 4:=U _ (G (H (H jn))) (Z (H (H (H jn))) p3)
lemma qY:X lc ac 4:=U _ (F (H (H jn))) (Z (I (H (H jn))) qX)
lemma lE:X jf INP_ALL 5:=O (G (F (H jn))) J (by decide +kernel)
lemma og:X mi INP_ALL 5:=U _ (H (F (H jn))) (Y 3252 lE)
lemma nv:X jl INP_ALL 5:=U _ (F (F (H jn))) (Y 1415 og)
lemma oZ:X jZ INP_ALL 5:=U _ (I (F (H jn))) (Y 1429 nv)
lemma si:X 15036055566 INP_ALL 5:=U _ (G (I (H jn))) (Y 1449 oZ)
lemma sj:X mj ac 6:=O (H (I (H jn))) (E (Y 4063 si) J) (by decide +kernel)
lemma tW:X 53448281152 af 6:=U _ (F (I (H jn))) (Z (I (I (H jn))) sj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v6:X iZ al 10:=O (G (G (F jn))) (E sg (E tQ (E (Z (H (G (F jn))) qT) (E (Z (H (G (F jn))) oh) (E (Z (F (F (G jn))) qW) (E (Z (H (G (F jn))) qY) (E (Z (F (F (G jn))) sh) (E (Z (F (F (G jn))) tW) (E (Z (H (G (F jn))) ng) J))))))))) (by decide +kernel)
lemma tX:X jk bn 10:=U _ (F (G (F jn))) (Z (I (G (F jn))) v6)
lemma wW:T hI bn 11 iH:=N (H (H (I jp))) (E tX J) (by decide +kernel)
lemma oD:X mk ac 4:=U _ (G (H (F jn))) (Z (G (F (H jp))) lT)
lemma p4:X ld ac 8:=O (H (H (F jn))) (E oW (E nt (E oD (E ng (E oh (E lT J)))))) (by decide +kernel)
lemma sp:X 426088000 ah 8:=U _ (F (H (F jn))) (Z (I (H (F jn))) p4)
lemma wo:X nU ah 8:=U _ (G (F (F jn))) (Z (F (I (H jp))) oe)
lemma tY:X nV ai 8:=U _ (H (F (F jn))) (Z (I (H (F jn))) p4)
lemma sk:X lv ak 8:=U _ (F (F (F jn))) (Z (I (F (F jn))) tY)
lemma wp:X 357912597 ah 8:=U _ (G (I (F jn))) (Z (H (I (F jn))) sk)
lemma o0:X rV ac 4:=U _ (F (I (F jn))) (Z (F (G (H jn))) ng)
lemma qZ:X 21480080640 ac 4:=U _ (I (I (F jn))) (Z (G (F (H jp))) lT)
lemma q0:X ml ac 4:=U _ (G (G (I jn))) (Z (G (F (H jp))) lT)
lemma sl:X kk ac 5:=O (H (G (I jn))) (E oX (E lT J)) (by decide +kernel)
lemma tZ:X mm ac 6:=O (F (G (I jn))) (E sl J) (by decide +kernel)
lemma t0:X 56922213696 ac 6:=U _ (I (G (I jn))) (Z (G (H (I jn))) tZ)
lemma v7:X ps ac 6:=O (H (H (I jn))) (E oD (E o0 (E oh (E (Y 4063 nu) J)))) (by decide +kernel)
lemma t1:X 57811402752 ac 6:=U _ (F (H (I jn))) (Z (I (H (I jn))) v7)
lemma wd:T iZ al 9 []:=N (G (F (I jn))) (E (Z (H (G (F jn))) qT) (E (Z (H (G (F jn))) o0) (E (Z (H (G (F jn))) qZ) (E (Z (H (G (F jn))) q0) (E (Z (H (G (F jn))) ng) (E (Z (H (G (F jn))) oh) (E (Z (H (G (F jn))) oX) (E (Z (H (G (F jn))) qY) (E (Z (H (G (F jn))) t0) (E (Z (H (G (F jn))) t1) (E sg J))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma we:T iZ ac 9 iK:=N (H (F (I jn))) (E t0 (E t1 (E qT (E oX (E ng (E oh (E qY (E o0 (E qZ (E q0 (E (Y 4063 nu) J))))))))))) (expandR iZ rU pp kb ks 6 (Rq iZ rU dY ac iK kb ks 0x259249249249228a2 9) wc (all_first sn (Fn iZ rU pp kb ks 8) 60 v9 v8))
lemma wf:T iZ ac 9 []:=B hQ (F (F (I jn))) wd we
lemma t4:X iZ ac 9:=subRefuteFrom_of_rootFree wf
lemma t5:X lV ai 9:=U _ (I (F (I jn))) (Z (G (I (I jn))) t4)
abbrev m2:List St:=(Rt iT 23151108 d0 ah iv kr 0x239a69a69a69a69a49218628a2 11).flatMap (kidsL iT iv kr 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wn:(Rt iT 23151108 d0 ah iv kr 0x239a69a69a69a69a49218628a2 11).all (fun s=>!isGoalW 23151108 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wm:(m2.take 18).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wl:((m2.drop 18).take 12).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk:((m2.drop 30).take 12).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wj:((m2.drop 42).take 5).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wi:((m2.drop 47).take 2).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wh:((m2.drop 49).take 1).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wg:(m2.drop 50).all (Fn iT 23151108 471111001 iv kr 10)=true:=by decide +kernel
abbrev ma:List St:=(Rq hI lW d1 ai kd iv j7 0x9a69a69248618a2 11).flatMap (kidsL hI iv j7 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wQ:(Rq hI lW d1 ai kd iv j7 0x9a69a69248618a2 11).all (fun s=>!isGoalW lW s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wP:(ma.take 3).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:((ma.drop 3).take 3).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:((ma.drop 6).take 4).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:((ma.drop 10).take 2).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
abbrev sq:List St:=((ma.drop 12).take 1).flatMap (kidsL hI iv j7 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wH:((ma.drop 12).take 1).all (fun s=>!isGoalW lW s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wG:(sq.take 20).all (Fn hI lW lX iv j7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wF:(sq.drop 20).all (Fn hI lW lX iv j7 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:((ma.drop 12).take 1).all (Fn hI lW lX iv j7 10)=true:=(expandR hI lW lX iv j7 7 ((ma.drop 12).take 1) wH (all_first sq (Fn hI lW lX iv j7 9) 20 wG wF))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wK:((ma.drop 13).take 2).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wJ:((ma.drop 15).take 7).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wI:(ma.drop 22).all (Fn hI lW lX iv j7 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jq:((((((((((chkTr (unpackSw 0x1011445995dc51b55e49d4da89f8e240d4502872ca) jk lV ai bw)&&(bw.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x990dc15e01b05a11d81f20738d513) jk jk ah bU))&&(bU.all (fun a=>ai.contains a)))&&((((chkTr (unpackSw 0x990db15e01c05a11d81f85f6876c974c60a64870b3933d5458316354417516553) 486659933 jk ah bU)&&(chkTr (unpackSw 0x8dd7de89a81985c79b15a05d11e09b0dc01945e35a41d3993dc31b75d65d2d71d82942132561955d44d7) nW iW ah aL))&&(chkTr (unpackSw 0x8178538d48957967d868b6c774870960a64c0850c11423913cd44e) kt iW ag aL))&&(chkTr (unpackSw 0x4dd51a49b59955c5de34b3883094073ca44c1d921d19a29b25c2de0450850057e38237a3) 357912576 kt ah a6)))&&((((a6.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x8d38177988558967d41580960130d71150542d921d19e25b29c1da5de51c49955d59b4da45939c31e3dd41b35a) jM kl ag a1))&&(chkTr (unpackSw 0x4da51b49c59955d5de34838930a4073cb44c18b28a61d71c0041047a28a2) 153391104 jM ah ar))&&(ar.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x85e3dd55b2590da4635e12df16030b48900858f10e094) 151032384 iC ah ar)&&(chkTr (unpackSw 0x4da51b49d59955c5de31118b0057a3) jM jM ah ar))&&(chkTr (unpackSw 0x4da51b49d59955c5de3111c22031852812442c67a3) 289669137 jM ah ar))&&(chkTr (unpackSw 0x1a05b0990dc11d15e19b1d921a25c29d2de31935a39b3dc41d45e4944d561a65b7a07e1) 85196805 m4 ah a4)))&&(((((((chkTr (unpackSw 0x1a05b0990dc11d15e18e1cf20d2502912d231b35939a3dc41d45e4944d561a65b7a07e1) 85217280 m4 ah a4)&&(chkTr (unpackSw 0x4da51b49d59955c5de35a39b31941d3dc45e18b61d0057a3) 285283392 jM ah ar))&&(chkTr (unpackSw 0x7596591410418df7df44d34d2c71c75d34d3) 285282321 nR ah bK))&&(chkTr (unpackSw 0xc68646896cc74a60764870b2152582d61931d42973953d8456313354417) tJ lY ai a5))&&((((chkTr (unpackSw 0x1a05c0990db11d15e19c1db21a25929d2de31b35939c3da41d45e4994da51b55c59d5de61a65c69c7a07e2822) 83906565 tJ ah bV)&&(bV.all (fun a=>ai.contains a)))&&(checkNodeS j0 555747840 142868544 kV 0 0 5 []))&&(chkTr (unpackSw 0x6db8553c954f2610c375a8d44485ce2e014261a78e32048819400271b88f42158929510369a80839452020e0827ce4c8) jC j0 INP_ALL cl)))&&((((chkTr (unpackSw 0x39a68e08282020851445d7511458e32cb5d73193dc) mn jC INP_ALL cH)&&(chkTr (unpackSw 0x35265e0467e41cc4d8) jj jl INP_ALL bP))&&(chkTr (unpackSw 0xa10e216406001f123) mo jj INP_ALL cI))&&(checkNodeS h7 rW pt gN iD 8788065 7 dZ)))&&((((chkTr (unpackSw 0x8d07d689c80a78415205811e08c0d001244e35441a3883d631875a65768b6172c81d51954d3) lw h7 INP_ALL bW)&&(chkTr (unpackSw 0x5576c50dd2513cb8634d564305b1cf3497e149561b00318930f7a168320f7462d2) ox lw INP_ALL bX))&&(checkNodeS iT 23151108 471111001 iv kr 0x239a69a69a69a69a49218628a2 11 d0))&&(chkTr (unpackSw 0x6956d576164f6037090970c916305100510b81484f8e07ce7918883963d545635530940a2132572d71d318b518554) hI iT ak bY))))&&(((((((bY.all (fun a=>ah.contains a))&&(bx.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x8e289f14410145040d7566547136956d86172ca287) le iX ac aJ))&&(chkTr (unpackSw lf) 15732540 le ai bz))&&((((bz.all (fun a=>ac.contains a))&&(chkTr (unpackSw lf) 11537196 k8 ai bq))&&(chkTr (unpackSw lf) 9439524 kl ai a1))&&(chkTr (unpackSw 0x10659e5dd51b55c4994da8a441228c) 613416996 nS ai bs)))&&((((checkNodeS hI lW lX iv j7 0x9a69a69248618a2 11 d1)&&(ai.all (fun a=>a==iE||bx.contains a)))&&(ai.all (fun a=>a==hW||bn.contains a)))&&(i0.all (fun r=>[hW,hU,ir,hQ].contains r))))&&((((ai.all (fun a=>a==hQ||bl.contains a))&&(iH.all (fun r=>[hQ,hU,ir].contains r)))&&(ai.all (fun a=>a==ir||aQ.contains a)))&&(jQ.all (fun r=>[ir,hU].contains r)))))&&(((((((ai.all (fun a=>a==hU||aK.contains a))&&(chkTr (unpackSw 0x8e014244e75a2c85d4) ku hI ai bZ))&&(bZ.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x6d50d32573d485864f04d1d17d270910788c60378681e) iT ku aq cJ))&&((((cJ.all (fun a=>ai.contains a))&&(chkKill iT 11 14 cm))&&(cm.all (fun a=>aq.contains a)))&&(chkKill jY 10 14 aE)))&&((((chkKill iT 11 14 cn)&&(cn.all (fun a=>ah.contains a)))&&(chkKill iT 11 14 co))&&(co.all (fun a=>aq.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma so:X jk ai 9:=U _ (G (G (G jq))) (Z (H (G (G jq))) t5)
lemma wq:X jk ah 9:=U _ (F (G (G jq))) (Z (I (G (G jq))) so)
lemma wr:X 486659933 ah 9:=U _ (G (H (G jq))) (Z (I (G (G jq))) so)
lemma wt:X nW ah 6:=U _ (H (H (G jq))) (Z (I (I (G jp))) nt)
lemma p5:X kt ag 6:=U _ (F (H (G jq))) (Z (I (I (G jp))) nt)
lemma wu:X 357912576 ah 6:=U _ (I (H (G jq))) (Z (G (F (G jq))) p5)
lemma oi:X jM ag 4:=U _ (H (F (G jq))) (Z (F (G (H jn))) ng)
lemma wv:X 153391104 ah 4:=U _ (F (F (G jq))) (Z (I (F (G jq))) oi)
lemma ww:X 151032384 ah 4:=U _ (G (I (G jq))) (Z (I (H (G jn))) l9)
lemma wx:X jM ah 4:=U _ (H (I (G jq))) (Z (I (F (G jq))) oi)
lemma wy:X 289669137 ah 4:=U _ (F (I (G jq))) (Z (I (F (G jq))) oi)
lemma wz:X 85196805 ah 4:=U _ (I (I (G jq))) (Z (G (H (H jp))) qS)
lemma wB:X 85217280 ah 4:=U _ (G (G (H jq))) (Z (G (H (H jp))) qS)
lemma wC:X 285283392 ah 4:=U _ (H (G (H jq))) (Z (I (F (G jq))) oi)
lemma wD:X 285282321 ah 4:=U _ (F (G (H jq))) (Z (I (F (I jp))) tR)
lemma t6:X tJ ai 4:=U _ (I (G (H jq))) (Z (I (H (H jn))) qX)
lemma t7:X 83906565 ah 4:=U _ (G (H (H jq))) (Z (H (H (H jq))) t6)
lemma q1:X j0 INP_ALL 5:=O (F (H (H jq))) J (by decide +kernel)
lemma oj:X jC INP_ALL 5:=U _ (I (H (H jq))) (Y 2650 q1)
lemma q2:X mn INP_ALL 5:=U _ (G (F (H jq))) (Y 2484 oj)
lemma o1:X jj INP_ALL 5:=U _ (H (F (H jq))) (Y 1429 nv)
lemma p6:X mo INP_ALL 5:=U _ (F (F (H jq))) (Y 3349 o1)
lemma nh:X h7 INP_ALL 7:=O (I (F (H jq))) (E q2 (E p6 (E oj (E lE J)))) (by decide +kernel)
lemma lO:X lw INP_ALL 7:=U _ (G (I (H jq))) (Y 3508 nh)
lemma o2:X ox INP_ALL 7:=U _ (H (I (H jq))) (Y 1694 lO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oE:X iT ah 11:=O (F (I (H jq))) (E sp (E wo (E wp (E wq (E wr (E wt (E wu (E wv (E ww (E wx (E wy (E wz (E wB (E wC (E wD (E t7 (E (Y 4079 o2) J))))))))))))))))) (expandR iT 23151108 471111001 iv kr 8 (Rt iT 23151108 d0 ah iv kr 0x239a69a69a69a69a49218628a2 11) wn (all_first m2 (Fn iT 23151108 471111001 iv kr 10) 18 wm (all_next m2 (Fn iT 23151108 471111001 iv kr 10) 18 12 wl (all_next m2 (Fn iT 23151108 471111001 iv kr 10) 30 12 wk (all_next m2 (Fn iT 23151108 471111001 iv kr 10) 42 5 wj (all_next m2 (Fn iT 23151108 471111001 iv kr 10) 47 2 wi (all_next m2 (Fn iT 23151108 471111001 iv kr 10) 49 1 wh wg)))))))
lemma wE:X hI ak 11:=U _ (I (I (H jq))) (Z (G (G (F jq))) oE)
lemma wU:T hI bx 11 i0:=rootFree_of_subRefuteFrom _ (Z (H (G (F jq))) wE)
lemma p7:X le ac 8:=U _ (F (G (F jq))) (Z (F (I (H jp))) oe)
lemma wR:X 15732540 ai 8:=U _ (I (G (F jq))) (Z (G (H (F jq))) p7)
lemma wS:X 11537196 ai 6:=U _ (H (H (F jq))) (Z (H (I (G jp))) oW)
lemma wT:X 9439524 ai 4:=U _ (F (H (F jq))) (Z (F (G (H jn))) ng)
lemma t8:X 613416996 ai 4:=U _ (I (H (F jq))) (Z (H (G (G jn))) sf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wV:T hI ai 11 kd:=N (G (F (F jq))) (E wR (E qV (E t5 (E so (E wS (E qU (E wT (E r9 (E sf (E t8 J)))))))))) (expandR hI lW lX iv j7 8 (Rq hI lW d1 ai kd iv j7 0x9a69a69248618a2 11) wQ (all_first ma (Fn hI lW lX iv j7 10) 3 wP (all_next ma (Fn hI lW lX iv j7 10) 3 3 wO (all_next ma (Fn hI lW lX iv j7 10) 6 4 wN (all_next ma (Fn hI lW lX iv j7 10) 10 2 wM (all_next ma (Fn hI lW lX iv j7 10) 12 1 wL (all_next ma (Fn hI lW lX iv j7 10) 13 2 wK (all_next ma (Fn hI lW lX iv j7 10) 15 7 wJ wI))))))))
lemma wX:T hI ai 11 i0:=B iE (H (F (F jq))) wU wV
lemma wZ:T hI ai 11 iH:=B hW (F (F (F jq))) wW (rootFree_reqMono (I (F (F jq))) wX)
lemma w2:T hI ai 11 jQ:=B hQ (G (I (F jq))) wY (rootFree_reqMono (H (I (F jq))) wZ)
lemma w4:T hI ai 11 iz:=B ir (F (I (F jq))) w1 (rootFree_reqMono (I (I (F jq))) w2)
lemma w5:T hI ai 11 []:=B hU (G (G (I jq))) w3 w4
lemma q3:X hI ai 11:=subRefuteFrom_of_rootFree w5
lemma t9:X ku ai 11:=U _ (H (G (I jq))) (Z (F (G (I jq))) q3)
lemma sr:X iT aq 11:=U _ (I (G (I jq))) (Z (G (H (I jq))) t9)
lemma EP:T gN cm 14 [63,m0,kK,h9,ig,hX,iE,hW,hU,hQ]:=killP (H (H (I jq))) (Z (F (H (I jq))) sr)
lemma EQ:T gN aE 14 [63,kK,jS,h9,ig,hX,iE,hW,hU,hQ]:=killP (I (H (I jq))) sd
lemma ER:T gN cn 14 [63,m0,kK,jS,ig,hX,iE,hW,hU,hQ]:=killP (G (F (I jq))) (Z (H (F (I jq))) oE)
lemma ES:T gN co 14 [63,m0,jS,h9,ig,hX,iE,hW,hU,hQ]:=killP (F (F (I jq))) (Z (I (F (I jq))) sr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jr:((((((((((chkKill jk 10 14 aQ)&&(chkTr (unpackSw 0x1231640a10e201f060) pu hI ac bZ))&&(chkKill pu 11 14 cp))&&(cp.all (fun a=>ac.contains a)))&&((((chkKill iT 11 14 aq)&&(chkTr (unpackSw 0x8e214445074a64870b6896cc6075d6) mq h7 INP_ALL bW))&&(chkTr (unpackSw 0x8480a8498cc7877c888b69c3963d5458313354417) mr mq INP_ALL cK))&&(chkTr (unpackSw 0x8e37a31450052d72151982562931d45d349745131175d61d) ms k8 ac bq)))&&((((checkNodeS pv 4301259264 26240615680 lG 32 32 7 d2)&&(chkTr (unpackSw 0x8a28221040844583544163973d531371c69c2d81d4295216257193) ic jf INP_ALL bt))&&(chkTr (unpackSw 0xc63cc55e6d826485204534b4dd6571e37d14642e44232a330749919f38951b221) iU ic INP_ALL a7))&&(chkTr (unpackSw 0x7598df44d5d32c7141) nW iU INP_ALL b2)))&&((((checkNodeS nX 560005120 411471872 iA kc kc 6 d3)&&(chkTr (unpackSw 0x6d384d3df5592470c17598df44d5d32c714161779132349d18b00571488e42059a28810269480e3a051a208082) pw nX INP_ALL cL))&&(chkTr (unpackSw 0x79b7da81985c89d8de49530f189003) 32723435520 pw INP_ALL d4))&&(checkNodeS kW 6357632 566272 kV 0 0 6 [])))&&(((((((chkTr (unpackSw 0x430850c519f1e12232602a22e43133553973d441645849f4e35225615a05e461f6606a16e27237647e1823863) kn kW ac bA)&&(bA.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x6d88643d255e24c0c66177a331149d18b005695654) ke j0 INP_ALL cl))&&(chkTr (unpackSw 0x8e07a075a61a2c81885d449414200244e30e) kv ke INP_ALL cM))&&((((chkTr (unpackSw 0x10b14c0880ca00704951482070b74c6896ca60764840b44c3883ca307349) 23628088704 jZ INP_ALL bu)&&(chkTr (unpackSw 0x11d15e09a0dc01905b51482038e208) mt jZ INP_ALL bu))&&(chkTr (unpackSw 0x81b85c8da89d79e7d975961a2c81885d449414200244e30e) 27924104832 ke INP_ALL cM))&&(chkTr (unpackSw 0x11c15d09a0de01905b5965d65148a28e282071e75c41045038e28a2ca208) kx jZ INP_ALL bu)))&&((((checkNodeS i1 7012876288 34426847232 255 0 0 4 [])&&(chkTr (unpackSw 0x6a46e276166061f72308639220c518) i1 i1 ac cN))&&(cN.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x8646896cc74a70b6076485580c63d2) mu i1 ac aX)))&&((((aX.all (fun a=>ac.contains a))&&(checkNodeS rX 6476005380 67108866 255 0 0 4 []))&&(chkTr (unpackSw 0x1241620a10df0200635a25df5215604a34e48928d080f84d78e7d170e75168f6d261064d28c2ca247188) mv rX ac cO))&&(cO.all (fun a=>ai.contains a)))))&&(((((((chkTr (unpackSw 0x7e38a282204510408444c34b40a3883c930774c64a70968b6c86071c928920a4d7596516) ky mv ac b3)&&(b3.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8e27e28a214404410445035041074a64c7086896cb6072d61d82942152571935d44d7596) 12888048384 lc ac a5))&&(a5.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x81684a8ca88479c7d06946c875070261a64e2152552d62831941cf5185864904d20860c60020513903d230e) px pn INP_ALL d5)&&(chkTr (unpackSw 0xd43c855a6c226084e0553494db6431e17cf14344f5d575b2c98e111540959b7032a188f01b32148361518f789) vL px INP_ALL d6))&&(chkTr (unpackSw 0x3830a134665e0647d21cc4d846416440512330101f3c40e2) lg vL INP_ALL d7))&&(chkTr (unpackSw 0xa00e116302206411f8088498cb78a7cc8876946d575761665871320b24c1883983d4453315357416517558494) mw lg INP_ALL cq)))&&((((checkNodeS i2 6482297472 26241139968 gP j9 lR 9 cP)&&(ay.all (fun a=>ac.contains a)))&&(ac.all (fun a=>a==hU||ay.contains a)))&&(chkTr (unpackSw 0x6d054a74d8df4595c72d31416117a331d48b19700571158b68e82039a508214082) ic iJ ad aV)))&&((((chkTr (unpackSw 0x8168dc8847907ca6946ca75a70260e6482152562d428318f1d551858649208614201139244e) lx i1 ad aX)&&(chkTr (unpackSw qP) l3 lx ad a8))&&(a8.all (fun a=>ad.contains a)))&&(chkTr (unpackSw py) ky lx ad a8))))&&(((((((checkNodeS pA 2720008832 43092803584 iA l5 141472 7 d8)&&(chkTr (unpackSw 0x5616e40e32603df4c964c04b3475957181152894138a14836060151893157a150f6925d2152) ko pA ac cQ))&&(cQ.all (fun a=>ad.contains a)))&&(checkNodeS 50175937408 7014976128 43160961280 hJ kJ 2443376203936 9 d9))&&((((chkTr (unpackSw 0x305508f0c911b1611891d621029c2e230f35341945f49559a5e061b7637a1) kQ kW ad bA)&&(checkNodeS l6 52429440 135004235 iA 32 32 7 ea))&&(chkTr (unpackSw 0xd004e15211100d08f) 187478720 l6 ad bB))&&(bB.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x8e27c489c80a85079615005011e08c0d201835041a38831475c65c68b6172ca1ca1955d64d6) l7 mv ad b3)&&(chkTr (unpackSw 0x6d08507528d261179d32349718b00572389168f80f64e7ce) 104000 iC ad ar))&&(chkTr (unpackSw 0x3dc54a04535d4cb6511d77e31454515d775d2cb8e341d58b31948739b509) 6391296 lx ad a8))&&(chkTr (unpackSw 0x6dd8633cb5572510c57598df4475d32cd141389348) nY iU INP_ALL b2)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ET:T gN aQ 14 [m0,kK,jS,h9,ig,hX,iE,hW,hU,hQ]:=killP (G (G (G jr))) tP
lemma w6:X pu ac 11:=U _ (H (G (G jr))) (Z (F (G (I jq))) q3)
lemma EU:T gN cp 14 [63,m0,kK,jS,h9,hX,iE,hW,hU,hQ]:=killP (F (G (G jr))) (Z (I (G (G jr))) w6)
lemma EV:T gN aq 14 [63,m0,kK,jS,h9,ig,hX,iE,hW,hU,hQ]:=killP (G (H (G jr))) sr
lemma o3:X mq INP_ALL 7:=U _ (H (H (G jr))) (Y 3508 nh)
lemma m6:X mr INP_ALL 7:=U _ (F (H (G jr))) (Y 1958 o3)
lemma q4:X ms ac 6:=U _ (I (H (G jr))) (Z (H (I (G jp))) oW)
lemma q7:X pv ac 7:=O (G (F (G jr))) (E q4 J) (by decide +kernel)
lemma lF:X ic INP_ALL 5:=U _ (H (F (G jr))) (Y 3252 lE)
lemma ol:X iU INP_ALL 5:=U _ (F (F (G jr))) (Y 2744 lF)
lemma oF:X nW INP_ALL 5:=U _ (I (F (G jr))) (Y 3612 ol)
lemma ua:X nX INP_ALL 6:=O (G (I (G jr))) (E oF (E ol J)) (by decide +kernel)
lemma ub:X pw INP_ALL 6:=U _ (H (I (G jr))) (Y 3676 ua)
lemma q8:X 32723435520 INP_ALL 6:=U _ (F (I (G jr))) (Y 1784 ub)
lemma q5:X kW aj 6:=O (I (I (G jr))) J (by decide +kernel)
lemma np:X kn ac 6:=U _ (G (G (H jr))) (Z (H (G (H jr))) q5)
lemma p8:X ke INP_ALL 5:=U _ (F (G (H jr))) (Y 2650 q1)
lemma mZ:X kv INP_ALL 5:=U _ (I (G (H jr))) (Y 3610 p8)
lemma nx:X 23628088704 INP_ALL 5:=U _ (G (H (H jr))) (Y 1449 oZ)
lemma oG:X mt INP_ALL 5:=U _ (H (H (H jr))) (Y 1449 oZ)
lemma ny:X 27924104832 INP_ALL 5:=U _ (F (H (H jr))) (Y 3610 p8)
lemma m7:X kx INP_ALL 5:=U _ (I (H (H jr))) (Y 1449 oZ)
lemma uc:X i1 ah 4:=O (G (F (H jr))) J (by decide +kernel)
lemma nn:X i1 ac 4:=U _ (H (F (H jr))) (Z (F (F (H jr))) uc)
lemma on:X mu ac 4:=U _ (I (F (H jr))) (Z (G (I (H jr))) nn)
lemma ss:X rX ai 4:=O (H (I (H jr))) J (by decide +kernel)
lemma ud:X mv ac 4:=U _ (F (I (H jr))) (Z (I (I (H jr))) ss)
lemma oH:X ky ac 4:=U _ (G (G (F jr))) (Z (H (G (F jr))) ud)
lemma q9:X 12888048384 ac 4:=U _ (F (G (F jr))) (Z (I (G (F jr))) qY)
lemma om:X px INP_ALL 3:=U _ (G (H (F jr))) (Y 2416 nu)
lemma q6:X vL INP_ALL 3:=U _ (H (H (F jr))) (Y 696 om)
lemma o4:X lg INP_ALL 3:=U _ (F (H (F jr))) (Y 405 q6)
lemma oI:X mw INP_ALL 3:=U _ (I (H (F jr))) (Y 2353 o4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w7:T i2 ay 9 []:=N (G (F (F jr))) (E (Y 3039 m6) (E (Z (H (F (F jr))) q7) (E (Y 3039 q8) (E (Z (H (F (F jr))) q4) (E (Z (H (F (F jr))) np) (E (Y 3039 mZ) (E (Y 3039 nx) (E (Y 3039 oG) (E (Y 3039 ny) (E (Y 3039 m7) (E (Z (H (F (F jr))) lT) (E (Z (H (F (F jr))) oD) (E (Z (H (F (F jr))) qZ) (E (Z (H (F (F jr))) q0) (E (Z (H (F (F jr))) on) (E (Z (H (F (F jr))) oH) (E (Z (H (F (F jr))) q9) (E (Y 3039 om) (E (Y 3039 oI) J))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w8:T i2 ac 9 iz:=N (G (F (F jr))) (E (Y 4063 m6) (E q7 (E (Y 4063 q8) (E q4 (E np (E (Y 4063 mZ) (E (Y 4063 nx) (E (Y 4063 oG) (E (Y 4063 ny) (E (Y 4063 m7) (E lT (E oD (E qZ (E q0 (E on (E oH (E q9 (E (Y 4063 om) (E (Y 4063 oI) J))))))))))))))))))) (by decide +kernel)
lemma w9:T i2 ac 9 []:=B hU (F (F (F jr))) w7 w8
lemma rA:X i2 ac 9:=subRefuteFrom_of_rootFree w9
lemma oJ:X ic ad 6:=U _ (I (F (F jr))) (Z (F (F (F jp))) oY)
lemma nz:X lx ad 4:=U _ (G (I (F jr))) (Z (G (I (H jr))) nn)
lemma ra:X l3 ad 4:=U _ (H (I (F jr))) (Z (F (I (F jr))) nz)
lemma su:X ky ad 4:=U _ (I (I (F jr))) (Z (F (I (F jr))) nz)
lemma sv:X pA ad 7:=O (G (G (I jr))) (E oJ (E ra (E su J))) (by decide +kernel)
lemma sw:X ko ac 7:=U _ (H (G (I jr))) (Z (F (G (I jr))) sv)
lemma uQ:X 50175937408 ac 9:=O (I (G (I jr))) (E p4 (E np (E sw (E oH (E nn (E (Y 4063 lF) (E (Y 4063 m7) J))))))) (by decide +kernel)
lemma oK:X kQ ad 6:=U _ (G (H (I jr))) (Z (H (G (H jr))) q5)
lemma sx:X l6 ad 7:=O (H (H (I jr))) (E oK J) (by decide +kernel)
lemma ue:X 187478720 ad 7:=U _ (F (H (I jr))) (Z (I (H (I jr))) sx)
lemma p9:X l7 ad 4:=U _ (G (F (I jr))) (Z (H (G (F jr))) ud)
lemma sy:X 104000 ad 4:=U _ (H (F (I jr))) (Z (I (H (G jn))) l9)
lemma o5:X 6391296 ad 4:=U _ (F (F (I jr))) (Z (F (I (F jr))) nz)
lemma nA:X nY INP_ALL 5:=U _ (I (F (I jr))) (Y 3612 ol)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js:((((((((((chkTr (unpackSw 0x8ce7d288f81185078d15204e11108f0d000d44e40f75a71b2c82895d4595) ly iX ap aJ)&&(checkNodeS im 56689280 vM gP jD pB 9 eb))&&(aN.all (fun a=>ad.contains a)))&&(aN.all (fun a=>ap.contains a)))&&((((checkNodeS im 56689280 vM gP jD pB 9 ec)&&(ax.all (fun a=>ad.contains a)))&&(ax.all (fun a=>ah.contains a)))&&(checkNodeS im 56689280 vM gP j7 0x8e48e4924924862 9 ed)))&&((((ad.all (fun a=>a==h9||ax.contains a))&&(ad.all (fun a=>a==kK||aN.contains a)))&&(chkTr (unpackSw 0xe23e45606e326185f0643524d26511cf7cd15f45f5e47452c38c11234235a329b89900d49f1950a13a1521) jE im ac b4))&&(b4.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw iY) mx jE ac a9)&&(a9.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x4d051648458a55c5e23903024083da46020a18525d2e369c60376108415f822) oy kt ad a6))&&(chkTr (unpackSw 0x6c464270549560301b18930f7a1746) 1820 iC ad ar)))&&(((((((chkTr (unpackSw 0x55c6c40ca4dd64504b1d73517e358570b49b60300919530f7a15036895de74614c) 3670030 iC ad ar)&&(checkNodeS 7866270 6292100 1574170 iA kc 2210 7 ee))&&(chkTr (unpackSw 0x130540970d611515820b39169d823) m5 mi INP_ALL bO))&&(chkTr (unpackSw 0x4d559634938830740a3cb44c65b71c0431047e18a2) 3728256 m5 INP_ALL b5))&&((((checkNodeS jc tK tL gP iD 9058402 9 ef)&&(aF.all (fun a=>ad.contains a)))&&(aF.all (fun a=>aj.contains a)))&&(chkTr (unpackSw jR) 7456512 kQ ad bC)))&&((((bC.all (fun a=>ad.contains a))&&(chkTr (unpackSw jR) 7454720 l7 ad cR))&&(cR.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6d085054a7528d25cc60f79b32148919500370e89a4205882941026a180f6607ce) 3727360 iC ad ar)))&&((((chkTr (unpackSw 0x704908a0c810b14c1ca20a3133553963d44174584d651665b69c7e1822) 7341852 mi INP_ALL bO)&&(checkNodeS vN 33555072 402654234 rS 0 0 3 []))&&(checkNodeS nZ 39846528 403178522 iA kc 2208 6 eg))&&(chkTr (unpackSw 0x54a6d04cb6510451d735d7e348760d50968f5cc752) tM nZ INP_ALL cS))))&&(((((((chkTr (unpackSw 0x54a6d00d04cb65105d1d73457e370511148760d00d50968f08f5cc752152) kW kv INP_ALL cT)&&(chkTr (unpackSw 0xdd3c55516cb25786304b35d4c56571d17e315744b5dd7512c58e311b40358f7092958a100330f49561b1897a109b39b51b689) 7454748 kW INP_ALL eh))&&(chkTr (unpackSw 0x7e186330734944c3883cb40a65b6dd0430c54d5557) my kn ac aM))&&(aM.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x7947da81a84888e8c26136536946c770d7414974cd50e54b5915c530e3913c944318b1cb20b2c4005045085) mn my ae b6)&&(b6.all (fun a=>ac.contains a)))&&(checkNodeS jC 7012892672 34426986496 kV 0 0 6 []))&&(chkTr (unpackSw 0xc23d45606da24884e0453574e365d1cb7d14585e431349f395521) mz je ae aW)))&&((((checkNodeS h7 rW pt gN l5 145505 8 ei)&&(ao.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x39168b09d81720552335064a05c7d61c44e245074414a8e22dc5d670510b31061c00479618a4a26ca0ca) lz h7 aB bD))&&(bD.all (fun a=>ao.contains a))))&&((((checkNodeS jc tK tL gP jD 0x8238a38e49249218a2 9 ej)&&(aB.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0xd83d46d525785305264f1d17cd7432c58c170988700330f49561b18979b6a1) lz lw INP_ALL bX))&&(chkTr (unpackSw 0x130550960d71141581931d62172542952d83133573943d541645865b69c6dd7e1822863) kX mi INP_ALL bO))))&&(((((((checkNodeS jc tK tL gP mA 0x9249249238e38e38e38a28a1861 9 ek)&&(ad.all (fun a=>a==jS||aB.contains a)))&&(iF.all (fun r=>[jS,m0].contains r)))&&(ad.all (fun a=>a==m0||aF.contains a)))&&((((chkTr (unpackSw 0xc93cb54a6cc24884705b35d4cc65e1de7d91434455c97432db8c111541758370929b8930213134876211a108f51b) l8 jc aj b7)&&(b7.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0xcc3c75486cb8490583536577d54417458c341989b78f) im im aj b4))&&(checkNodeS gY kp j1 gM kc kc 10 cU)))&&((((chkTr (unpackSw 0x8d47d889681785579314210408444e41039075a71c69c2d81d42952162571935d4) kq iX ag aJ)&&(checkNodeS lh 6496976900 18590990355 g2 32 32 9 cV))&&(chkTr (unpackSw 0x4dd51c49b59955a5de3453843034013c24461e32221a129f2602e46416826047036c574605f0a00221210e31647e38227a28a2) n0 lh ah cW))&&(cW.all (fun a=>ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rb:X ly ap 8:=U _ (G (G (G js))) (Z (F (I (H jp))) oe)
lemma xe:T im aN 9 []:=N (H (G (G js))) (E (Z (F (G (G js))) oK) (E (Z (F (G (G js))) ue) (E (Y 3579 lO) (E (Z (F (G (G js))) l9) (E (Z (F (G (G js))) p9) (E (Z (F (G (G js))) sy) (E (Z (F (G (G js))) o5) (E (Z (F (G (G js))) nz) (E (Y 3579 oF) (E (Z (F (G (G js))) p3) (E (Y 3579 nA) (E (Z (I (G (G js))) rb) J)))))))))))) (by decide +kernel)
lemma xc:T im ax 9 m9:=N (G (H (G js))) (E (Z (H (H (G js))) oK) (E (Z (H (H (G js))) ue) (E (Y 3567 lO) (E (Z (H (H (G js))) l9) (E (Z (H (H (G js))) p9) (E (Z (H (H (G js))) sy) (E (Z (H (H (G js))) o5) (E (Z (H (H (G js))) nz) (E (Y 3567 oF) (E (Z (H (H (G js))) p3) (E (Y 3567 nA) (E (Z (F (H (G js))) sp) J)))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xd:T im ad 9 qQ:=N (I (H (G js))) (E oK (E (Y 3583 lO) (E l9 (E p9 (E sy (E o5 (E nz (E (Y 3583 oF) (E p3 (E (Y 3583 nA) J)))))))))) (by decide +kernel)
lemma xf:T im ad 9 m9:=B h9 (G (F (G js))) xc xd
lemma xg:T im ad 9 []:=B kK (H (F (G js))) xe xf
lemma sB:X im ad 9:=subRefuteFrom_of_rootFree xg
lemma qa:X jE ac 9:=U _ (F (F (G js))) (Z (I (F (G js))) sB)
lemma uR:X mx ac 9:=U _ (G (I (G js))) (Z (H (I (G js))) qa)
lemma sC:X oy ad 6:=U _ (F (I (G js))) (Z (G (F (G jq))) p5)
lemma uf:X 1820 ad 4:=U _ (I (I (G js))) (Z (I (H (G jn))) l9)
lemma rc:X 3670030 ad 4:=U _ (G (G (H js))) (Z (I (H (G jn))) l9)
lemma rd:X 7866270 ad 7:=O (H (G (H js))) (E uf (E rc J)) (by decide +kernel)
lemma nq:X m5 INP_ALL 5:=U _ (F (G (H js))) (Y 1415 og)
lemma oo:X 3728256 INP_ALL 5:=U _ (I (G (H js))) (Y 1422 nq)
lemma xj:T jc aF 9 []:=N (G (H (H js))) (E (Z (H (H (H js))) sC) (E (Z (H (H (H js))) rd) (E (Y 3581 oo) (E (Z (F (H (H js))) q5) J)))) (by decide +kernel)
lemma uj:X 7456512 ad 6:=U _ (I (H (H js))) (Z (G (F (H js))) oK)
lemma uk:X 7454720 ad 4:=U _ (H (F (H js))) (Z (F (F (H js))) p9)
lemma ul:X 3727360 ad 4:=U _ (I (F (H js))) (Z (I (H (G jn))) l9)
lemma sG:X 7341852 INP_ALL 5:=U _ (G (I (H js))) (Y 1415 og)
lemma ug:X vN INP_ALL 3:=O (H (I (H js))) J (by decide +kernel)
lemma sD:X nZ INP_ALL 6:=O (F (I (H js))) (E mZ (E ug J)) (by decide +kernel)
lemma qb:X tM INP_ALL 6:=U _ (I (I (H js))) (Y 1691 sD)
lemma nB:X kW INP_ALL 5:=U _ (G (G (F js))) (Y 1690 mZ)
lemma um:X 7454748 INP_ALL 5:=U _ (H (G (F js))) (Y 1678 nB)
lemma sE:X my ac 6:=U _ (F (G (F js))) (Z (I (G (F js))) np)
lemma uh:X mn ae 6:=U _ (G (H (F js))) (Z (H (H (F js))) sE)
lemma ui:X jC ao 6:=O (F (H (F js))) J (by decide +kernel)
lemma re:X mz ae 4:=U _ (I (H (F js))) (Z (H (H (G jn))) oC)
lemma sF:X h7 ao 8:=O (G (F (F js))) (E (Z (H (F (F js))) uh) (E ui (E (Z (H (F (F js))) re) J))) (by decide +kernel)
lemma un:X lz aB 8:=U _ (F (F (F js))) (Z (I (F (F js))) sF)
lemma xh:T jc aB 9 lH:=N (G (I (F js))) (E (Z (H (I (F js))) sC) (E (Z (H (I (F js))) uj) (E (Z (H (I (F js))) rd) (E (Z (H (I (F js))) uk) (E (Z (H (I (F js))) ul) (E (Z (H (I (F js))) rc) (E (Z (H (I (F js))) o5) (E (Y 3575 oo) (E (Y 3575 sG) (E (Y 3575 qb) (E (Y 3575 um) (E un J)))))))))))) (by decide +kernel)
lemma oq:X lz INP_ALL 7:=U _ (F (I (F js))) (Y 1694 lO)
lemma uo:X kX INP_ALL 5:=U _ (I (I (F js))) (Y 1415 og)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xi:T jc ad 9 iF:=N (G (G (I js))) (E (Y 3583 o2) (E rd (E (Y 3583 oq) (E (Y 3583 qb) (E sC (E uj (E (Y 3583 og) (E (Y 3583 nB) (E (Y 3583 nq) (E (Y 3583 oo) (E (Y 3583 sG) (E (Y 3583 um) (E (Y 3583 uo) (E o5 (E uf (E rc (E uk (E ul J)))))))))))))))))) (by decide +kernel)
lemma xk:T jc ad 9 lH:=B jS (H (G (I js))) xh (rootFree_reqMono (F (G (I js))) xi)
lemma xl:T jc ad 9 []:=B m0 (I (G (I js))) xj xk
lemma up:X jc ad 9:=subRefuteFrom_of_rootFree xl
lemma uq:X l8 aj 9:=U _ (G (H (I js))) (Z (H (H (I js))) up)
lemma ur:X im aj 9:=U _ (F (H (I js))) (Z (I (F (G js))) sB)
lemma yh:T gY aj 10 []:=N (I (H (I js))) (E uq (E ur J)) (by decide +kernel)
lemma sH:X kq ag 8:=U _ (G (F (I js))) (Z (F (I (H jp))) oe)
lemma xm:X lh ag 9:=O (H (F (I js))) (E sH J) (by decide +kernel)
lemma xp:X n0 ah 9:=U _ (F (F (I js))) (Z (I (F (I js))) xm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jm:((((((((((chkTr (unpackSw 0x8088498cb88c7877ca6946d575771861365620a2485165540820c214538e3ce451) 6817408 i1 aj aX)&&(chkTr (unpackSw 0x704808a0c910b14c3133543963d541745869c822) 49932 tJ aj bV))&&(chkTr (unpackSw 0x8e37e38a114504510345d35e41b39a3dc31975b65d2d71d82952142561935d54d7) jF iW ac aL))&&(chkTr (unpackSw 0x7817c38058428848c66016456846c37027464874c950b54858a5cc30734b38a3c940844c1811c42022452832c6045084) kX jF ai bA))&&((((bA.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x704b08a0c910814c18d1d121024f28e2d23133573963d541445865d69c7e3822) oy kX aj aM))&&(aM.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x70490880cb10a14c18d1cf20e2512902d231935b39a3dd41c45e4d55577e1863) 5858710 nV aj bR)))&&((((checkNodeS jc tK tL gP nc 0x8229248e38e2 9 el)&&(chkTr (unpackSw 0x1a0880ce11416019b24f2952e131c41646249d5e375f) jc jc ak cX))&&(cX.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x39a21d09951c81e40810758a88c3024847864d07d2858) im jc ah bE)))&&((((bE.all (fun a=>ak.contains a))&&(checkNodeS gY kp j1 gM kc kc 10 em))&&(chkTr (unpackSw 0x8498d589b7837cf6cb7576056512d61841d05035445d35854814cd14105244d) pC jE ak a9))&&(chkTr (unpackSw 0x69439721309881670e28d11289061a30e19a01e49479c64804c7ca6cc3d225e0c6558846164) l8 pC ag cY)))&&(((((((cY.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0xd33d46d825785504d6521d17cf14144d5d37412c58c310770788901f30f4956031897a16a1) im jc ag b7))&&(chkTr (unpackSw 0x8f0d014e00d05211180f8508d278d7ce89175a2c844e5d4) lv nP ap aJ))&&(aJ.all (fun a=>ai.contains a)))&&((((checkNodeS gY kp j1 gM kc 2145 10 en)&&(chkTr (unpackSw 0x69d39120b085517823) ly lv an bS))&&(checkNodeS gY kp j1 gM 32 33 10 cZ))&&(chkTr (unpackSw 0x8dc81678488a7d015e09801e0dc10c0522da2141922502881ce5db49b5944cf45d31a40e759) i3 ld ad bv)))&&((((chkTr (unpackSw 0x5596d30c12473df84d4dd6570451cb3637d151b3a15de464) nU i3 aq a2)&&(a2.all (fun a=>ad.contains a)))&&(checkNodeS gY kp j1 gM 32 33 10 eo))&&(checkNodeS gY kp j1 gM 32 33 10 ep)))&&((((chkTr (unpackSw 0xc83c754c6cb8490543534d86571cc7d51584417458c311741989b01378f095) kf lw INP_ALL bX)&&(chkTr (unpackSw 0x8e075a2c85d414244e) lA kf INP_ALL c0))&&(chkTr (unpackSw 0x8c0c914a00704810b81e85b8dc7997da89d6926cf75060d64e71120f2502d218d1ce2913983d5456313354417) j2 kn ah aM))&&(checkNodeS ie lI li g2 l5 137378 8 er))))&&(((((((chkTr (unpackSw 0x470930df10d15921426028e2da3973e345d5615db61f6606a16e2723762864) lj tM INP_ALL bE)&&(chkTr (unpackSw 0x68e39a20208851482071241e28610c5988a461031c18400a4967a26de3d224c0c6558864) mB lj INP_ALL cr))&&(checkNodeS ie lI li g2 l5 145505 8 es))&&(checkNodeS ie lI li g2 iD 9320546 8 et))&&((((checkNodeS kz 6478102532 8792834058 iA kc 2274 7 eu)&&(checkNodeS ie lI li g2 ji 545667170 8 ev))&&(chkTr (unpackSw 0x6dd61d0c50058637a33d131124b18b557497) pD mB INP_ALL c1))&&(chkTr (unpackSw 0x8c289481a84e78811809e0d200c45835441739d3d730b7156d56092d81d4296215257197593) 41449685030 pD INP_ALL ew)))&&((((checkNodeS ie lI li g2 ji 562440354 8 ex)&&(INP_ALL.all (fun a=>a==ig||ac.contains a)))&&(jH.all (fun r=>[ig,hW,h9,63].contains r)))&&(INP_ALL.all (fun a=>a==63||ai.contains a))))&&((((jG.all (fun r=>[63,hW,h9].contains r))&&(INP_ALL.all (fun a=>a==hW||ad.contains a)))&&(INP_ALL.all (fun a=>a==h9||ah.contains a)))&&(chkTr (unpackSw 0x69c7590960d515305401811780a8498c77c878c88b3953d64583543134175165d3) lB ie INP_ALL ey))))&&(((((((chkTr (unpackSw 0x4cb50748958854a5cc35d39931b41a3dc45e0450817e381f) n0 lB INP_ALL b8)&&(chkTr (unpackSw 0x4db51c49959a55d5de34938a3074083cb44c1ca20b65c69d0430841047e18228a2) 234939264 m5 INP_ALL b5))&&(chkTr (unpackSw 0x1da21b19929d25c2de) 374956032 m5 INP_ALL b5))&&(chkTr (unpackSw 0xc53d15576dd26384b1e014144d5d37592df8c7221) kt ic INP_ALL a7))&&((((chkTr (unpackSw 0xc53d75516dd26384b3541e01414535cd7592df8c7395221) n1 ic INP_ALL a7)&&(chkTr (unpackSw 0x4ce51048f59154d5d238d3101da21c19b29d2592de69961c0840048227a2) vO m5 INP_ALL b5))&&(chkTr (unpackSw 0x54a6d00ca4cb6510571c535d7e358510b48760d00750968f0895cc75214c) n2 vO INP_ALL ez))&&(chkTr (unpackSw 0x6986c666460c71209606200a1108158568d87d578988f39735730b2142562d81d5195297513) iU jj af bI)))&&((((chkTr (unpackSw 0x1452d745d5cb7518e310229441a58870e8a02563dc08221439a50868e820193319) n2 iU an b9)&&(b9.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x704b0880c910a14c18d1d120e24f2902d23133573943d541645865d69d6dd7e3823863) mi kX aj aM))&&(checkNodeS iV pE n3 g2 l5 141474 9 eA)))&&((((aR.all (fun a=>aj.contains a))&&(aR.all (fun a=>an.contains a)))&&true)&&true)))=true:=by decide +kernel
lemma sI:X 6817408 aj 4:=U _ (G (G (G jm))) (Z (G (I (H jr))) nn)
lemma ut:X 49932 aj 4:=U _ (H (G (G jm))) (Z (H (H (H jq))) t6)
lemma rf:X jF ac 6:=U _ (F (G (G jm))) (Z (I (I (G jp))) nt)
lemma qc:X kX ai 6:=U _ (I (G (G jm))) (Z (G (H (G jm))) rf)
lemma sJ:X oy aj 6:=U _ (H (H (G jm))) (Z (F (H (G jm))) qc)
lemma xn:X 5858710 aj 8:=U _ (I (H (G jm))) (Z (I (F (F jn))) tY)
lemma xo:X jc aj 9:=O (G (F (G jm))) (E q5 (E (Y 4093 uo) (E (Y 4093 oo) (E (Y 4093 sG) (E sI (E ut (E sJ (E xn J)))))))) (by decide +kernel)
lemma uu:X jc ak 9:=U _ (H (F (G jm))) (Z (F (F (G jm))) xo)
lemma xq:X im ah 9:=U _ (I (F (G jm))) (Z (G (I (G jm))) uu)
lemma yf:T gY ah 10 lH:=N (H (I (G jm))) (E xp (E xq J)) (by decide +kernel)
lemma xr:X pC ak 9:=U _ (F (I (G jm))) (Z (H (I (G js))) qa)
lemma uv:X l8 ag 9:=U _ (I (I (G jm))) (Z (G (G (H jm))) xr)
lemma sK:X im ag 9:=U _ (H (G (H jm))) (Z (H (H (I js))) up)
lemma yd:T gY ag 10 j8:=N (I (H (I js))) (E uv (E sK J)) (by decide +kernel)
lemma xt:X lv ap 8:=U _ (F (G (H jm))) (Z (I (G (H jm))) qV)
lemma yb:T gY ap 10 ia:=N (G (H (H jm))) (E xt (E rb J)) (by decide +kernel)
lemma uw:X ly an 8:=U _ (H (H (H jm))) (Z (H (I (F jn))) sk)
lemma x9:T gY an 10 iR:=N (F (H (H jm))) (E uw J) (by decide +kernel)
lemma oL:X i3 ad 8:=U _ (I (H (H jm))) (Z (I (H (F jn))) p4)
lemma xu:X nU aq 8:=U _ (G (F (H jm))) (Z (H (F (H jm))) oL)
lemma xZ:T gY aq 10 jb:=N (F (F (H jm))) (E xu J) (by decide +kernel)
lemma xX:T gY ak 10 hY:=N (I (F (H jm))) (E sk J) (by decide +kernel)
lemma qd:X kf INP_ALL 7:=U _ (G (I (H jm))) (Y 1694 lO)
lemma ni:X lA INP_ALL 7:=U _ (H (I (H jm))) (Y 3674 qd)
lemma sL:X j2 ah 6:=U _ (F (I (H jm))) (Z (I (G (F js))) np)
lemma xC:T ie ah 8 []:=N (I (I (H jm))) (E (Y 4079 lF) (E (Y 4079 m7) (E sL J))) (by decide +kernel)
lemma oM:X lj INP_ALL 6:=U _ (G (G (F jm))) (Y 1679 qb)
lemma nC:X mB INP_ALL 6:=U _ (H (G (F jm))) (Y 1510 oM)
lemma xA:T ie ad 8 kY:=N (F (G (F jm))) (E (Y 3583 nC) (E oJ (E rc J))) (by decide +kernel)
lemma xy:T ie ai 8 kR:=N (I (G (F jm))) (E (Y 4094 si) (E (Y 4094 nC) (E t8 (E ss J)))) (by decide +kernel)
lemma qe:X kz ac 7:=O (G (H (F jm))) (E oD (E (Y 4063 om) J)) (by decide +kernel)
lemma xw:T ie ac 8 jG:=N (H (H (F jm))) (E (Y 4063 lF) (E (Y 4063 nC) (E oh (E sj (E qe J))))) (by decide +kernel)
lemma oN:X pD INP_ALL 6:=U _ (F (H (F jm))) (Y 2993 nC)
lemma xv:X 41449685030 INP_ALL 6:=U _ (I (H (F jm))) (Y 3505 oN)
lemma xx:T ie INP_ALL 8 jH:=N (G (F (F jm))) (E lF (E si (E m7 (E nC (E xv J))))) (by decide +kernel)
lemma xz:T ie INP_ALL 8 jG:=B ig (H (F (F jm))) xw (rootFree_reqMono (F (F (F jm))) xx)
lemma xB:T ie INP_ALL 8 kR:=B 63 (I (F (F jm))) xy (rootFree_reqMono (G (I (F jm))) xz)
lemma xD:T ie INP_ALL 8 kY:=B hW (H (I (F jm))) xA xB
lemma xE:T ie INP_ALL 8 []:=B h9 (F (I (F jm))) xC xD
lemma ux:X ie INP_ALL 8:=subRefuteFrom_of_rootFree xE
lemma nD:X lB INP_ALL 8:=U _ (I (I (F jm))) (Y 3001 ux)
lemma qh:X n0 INP_ALL 8:=U _ (G (G (I jm))) (Y 990 nD)
lemma sM:X 234939264 INP_ALL 5:=U _ (H (G (I jm))) (Y 1422 nq)
lemma rj:X 374956032 INP_ALL 5:=U _ (F (G (I jm))) (Y 1422 nq)
lemma nr:X kt INP_ALL 5:=U _ (I (G (I jm))) (Y 2744 lF)
lemma nG:X n1 INP_ALL 5:=U _ (G (H (I jm))) (Y 2744 lF)
lemma qf:X vO INP_ALL 5:=U _ (H (H (I jm))) (Y 1422 nq)
lemma nF:X n2 INP_ALL 5:=U _ (F (H (I jm))) (Y 1692 qf)
lemma rg:X iU af 6:=U _ (I (H (I jm))) (Z (G (F (F jp))) sc)
lemma xF:X n2 an 6:=U _ (G (F (I jm))) (Z (H (F (I jm))) rg)
lemma uy:X mi aj 6:=U _ (F (F (I jm))) (Z (F (H (G jm))) qc)
lemma xM:T iV aR 9 []:=N (I (F (I jm))) (E (Z (G (I (I jm))) sJ) (E (Z (H (I (I jm))) xF) (E (Z (G (I (I jm))) uy) J))) (by decide +kernel)
abbrev sN:List St:=(Rq gY kp eH INP_ALL hO gM jN 0x249249249249249218628a2 10).flatMap (kidsL gY gM jN 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xS:(Rq gY kp eH INP_ALL hO gM jN 0x249249249249249218628a2 10).all (fun s=>!isGoalW kp s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xR:(sN.take 25).all (Fn gY kp j1 gM jN 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xQ:(sN.drop 25).all (Fn gY kp j1 gM jN 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jt:((((((((((chkTr (unpackSw 0x809a0ce1141601891da21b24f2952e131b35a3993db41345f49551d55d5e369c7627a1822) kP m4 ae a4)&&(checkNodeS jl 33636356 335552530 kV 32 34 7 eB))&&(aS.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x441931d62152542972d83504994dc51b55a59d5de65c7e2) oy jl aF aY))&&((((aY.all (fun a=>aS.contains a))&&(checkNodeS iV pE n3 g2 32 33 9 eC))&&(chkTr (unpackSw 0x1931d42152562972d84994da51b55c59d5de) mi jl aT aY))&&(checkNodeS iV pE n3 g2 32 33 9 eD)))&&((((chkTr (unpackSw 0x11b15d09e0d901a05c59e5db51d55a49c4d98898cb80c8477887ca40c44938b3c830a347) jd jZ INP_ALL bu)&&(chkTr (unpackSw 0x1420028e07a075a61a2c818844e30e5d4494) 234881934 jd INP_ALL bo))&&(checkNodeS iV pE n3 g2 hQ 39234451682 9 eE))&&(aj.all (fun a=>a==hX||aT.contains a))))&&((((jT.all (fun r=>[hX,hU,hW].contains r))&&(aj.all (fun a=>a==hW||aF.contains a)))&&(h6.all (fun r=>ns.contains r)))&&(aj.all (fun a=>a==hU||aR.contains a))))&&(((((((chkTr (unpackSw 0x1304d0990d310715f1951cf21b25929b2e131439a3d441a46049651c5995e269d7637a2823) j3 iV ak ca)&&(ca.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x69439721309681870e28d11089262031219f0224987a41e005c7de6de3d22640e455884c164) kA j3 ag bd))&&(bd.all (fun a=>ak.contains a)))&&((((chkTr (unpackSw 0x4ce50248e59a5485e034d3814193c745f1c720429c2e265968576305f0860201230e2164824) kg kA ae bf)&&(bf.all (fun a=>ag.contains a)))&&(checkNodeS gY kp j1 gM kr m1 10 eF))&&(checkNodeS gY kp j1 gM kr m1 10 eG)))&&((((checkNodeS gY kp j1 gM jN 0x249249249249249218628a2 10 eH)&&(hO.all (fun r=>[hW,iE,hU,ir,hX,h9,kK,m0,jS].contains r)))&&(INP_ALL.all (fun a=>a==hX||ae.contains a)))&&(g0.all (fun r=>[hX,iE,hU,ir,h9,kK,m0,jS].contains r))))&&((((INP_ALL.all (fun a=>a==iE||ak.contains a))&&(INP_ALL.all (fun a=>a==ir||aq.contains a)))&&(hY.all (fun r=>[ir,hU,h9,kK,m0,jS].contains r)))&&(INP_ALL.all (fun a=>a==hU||an.contains a)))))&&(((((((INP_ALL.all (fun a=>a==kK||ap.contains a))&&(iR.all (fun r=>[kK,h9,m0,jS].contains r)))&&(INP_ALL.all (fun a=>a==jS||ag.contains a)))&&(ia.all (fun r=>[jS,h9,m0].contains r)))&&((((INP_ALL.all (fun a=>a==m0||aj.contains a))&&(chkTr (unpackSw 0xc33d554f6db2618493541e01414535cd7592df8c74172a3) 67628687360 gY INP_ALL cb))&&(chkTr (unpackSw py) mC lw INP_ALL bX))&&(checkNodeS n4 39912064 403219482 vQ l5 137312 8 eI)))&&((((chkTr (unpackSw 0xe20643524d865e1cc7c612301f0a1) 61083979264 n4 ad cc)&&(cc.all (fun a=>ad.contains a)))&&(checkNodeS 357913920 21053440 336860480 lG 32 33 6 eJ))&&(checkNodeS kg 54608000 337392960 g2 iD 8792225 8 eK)))&&((((chkTr (unpackSw 0x4d852449259e54c5c63463a030641a3c84421cc22218c29c2c465e6a361e7450640a10201230e21617e481f) it kg af bF)&&(bF.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1442ca4625dc7568d010228842059a71488e3a151b31f499) it it ad c2))&&(c2.all (fun a=>af.contains a)))))&&(((((((chkTr (unpackSw 0x49861e00618c3127a451869e08620c392824) 715653120 nT ad bN)&&(chkTr (unpackSw 0x8e282214408445039074a64870b68c6c96072c920a5d6516) 27917395584 jf INP_ALL bt))&&(chkTr (unpackSw 0x6e27608da44e5d42c814261a7a030e4941880027236a081a38e514208082) jF iU INP_ALL b2))&&(chkTr (unpackSw 0x69238c22409e50681871040a2a211c58489660a32219601049c78464c3641d80524de7c66e23d62447644582c6) mD j3 af bd))&&((((chkTr (unpackSw 0x6e43e355f2600e145d5d92da15b61a7a030b48718800958b28e10f69a82038e5082140881c2) it mD ah cd)&&(cd.all (fun a=>af.contains a)))&&(checkNodeS hk kZ kB gQ 0x820820820820820820820 0x8249249259659618628a2 10 eL))&&(chkTr (unpackSw 0x3833424464053013c4) j2 jC INP_ALL cH)))&&((((chkTr (unpackSw 0x6dd8633c55512570cb4465c62c661a7a030248e19400871b8a140358f2951093955092033484c2) vR nX INP_ALL cL)&&(checkNodeS kC 7012958212 51875291186 gP kJ 2306960140448 8 eM))&&(chkTr (unpackSw 0x68b6dd75165760572308c0d115205801212480a8638d07d67913883d744e35431841624b2c81d51955574d3) kD kC INP_ALL ce))&&(chkTr (unpackSw iY) pF j2 INP_ALL cs)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uz:X kP ae 4:=U _ (G (G (G jt))) (Z (G (H (H jp))) qS)
lemma rh:X jl aS 7:=O (H (G (G jt))) (E (Z (F (G (G jt))) uz) J) (by decide +kernel)
lemma xG:X oy aF 7:=U _ (I (G (G jt))) (Z (G (H (G jt))) rh)
lemma xK:T iV aF 9 iz:=N (H (H (G jt))) (E xG J) (by decide +kernel)
lemma xH:X mi aT 7:=U _ (F (H (G jt))) (Z (G (H (G jt))) rh)
lemma xI:T iV aT 9 h6:=N (I (H (G jt))) (E xH J) (by decide +kernel)
lemma m8:X jd INP_ALL 5:=U _ (G (F (G jt))) (Y 1449 oZ)
lemma nE:X 234881934 INP_ALL 5:=U _ (H (F (G jt))) (Y 2835 m8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xJ:T iV aj 9 jT:=N (F (F (G jt))) (E uy (E (Y 4093 nE) (E (Y 4093 sM) (E (Y 4093 nF) (E sJ (E ut J)))))) (by decide +kernel)
lemma xL:T iV aj 9 h6:=B hX (I (F (G jt))) xI (rootFree_reqMono (G (I (G jt))) xJ)
lemma xN:T iV aj 9 iz:=B hW (H (I (G jt))) xK (rootFree_reqMono (F (I (G jt))) xL)
lemma xO:T iV aj 9 []:=B hU (I (I (G jt))) xM xN
lemma uA:X iV aj 9:=subRefuteFrom_of_rootFree xO
lemma qg:X j3 ak 9:=U _ (G (G (H jt))) (Z (H (G (H jt))) uA)
lemma ri:X kA ag 9:=U _ (F (G (H jt))) (Z (I (G (H jt))) qg)
lemma xP:X kg ae 9:=U _ (G (H (H jt))) (Z (H (H (H jt))) ri)
lemma xV:T gY ae 10 io:=N (F (H (H jt))) (E (Y 3967 oq) (E (Y 3967 ni) (E (Y 3967 lO) (E (Y 3967 qh) (E (Y 3967 nD) (E (Y 3967 sM) (E (Y 3967 nq) (E (Y 3967 oo) (E (Y 3967 rj) (E (Y 3967 nr) (E (Y 3967 nA) (E (Y 3967 nG) (E (Y 3967 oF) (E (Y 3967 mZ) (E (Y 3967 nF) (E (Y 3967 nB) (E xP J))))))))))))))))) (by decide +kernel)
lemma xT:T gY ad 10 g0:=N (I (H (H jt))) (E (Y 3583 oq) (E (Y 3583 ni) (E (Y 3583 lO) (E (Y 3583 qh) (E (Y 3583 nD) (E (Y 3583 sM) (E (Y 3583 nq) (E (Y 3583 oo) (E (Y 3583 rj) (E (Y 3583 nr) (E (Y 3583 nA) (E (Y 3583 nG) (E (Y 3583 oF) (E (Y 3583 mZ) (E (Y 3583 nF) (E (Y 3583 nB) (E sB J))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xU:T gY INP_ALL 10 hO:=N (G (F (H jt))) (E oq (E ni (E lO (E qh (E nD (E nq (E oo (E rj (E nr (E nA (E nG (E oF (E mZ (E nF (E nB J))))))))))))))) (expandR gY kp j1 gM jN 7 (Rq gY kp eH INP_ALL hO gM jN 0x249249249249249218628a2 10) xS (all_first sN (Fn gY kp j1 gM jN 9) 25 xR xQ))
lemma xW:T gY INP_ALL 10 g0:=B hW (H (I (F jm))) xT (rootFree_reqMono (H (F (H jt))) xU)
lemma xY:T gY INP_ALL 10 io:=B hX (F (F (H jt))) xV (rootFree_reqMono (I (F (H jt))) xW)
lemma x8:T gY INP_ALL 10 hY:=B iE (G (I (H jt))) xX xY
lemma ya:T gY INP_ALL 10 jb:=B ir (H (I (H jt))) xZ (rootFree_reqMono (F (I (H jt))) x8)
lemma yc:T gY INP_ALL 10 iR:=B hU (I (I (H jt))) x9 ya
lemma ye:T gY INP_ALL 10 ia:=B kK (G (G (F jt))) yb (rootFree_reqMono (H (G (F jt))) yc)
lemma yg:T gY INP_ALL 10 j8:=B jS (F (G (F jt))) yd (rootFree_reqMono (I (G (F jt))) ye)
lemma yi:T gY INP_ALL 10 lH:=B h9 (F (I (F jm))) yf yg
lemma yj:T gY INP_ALL 10 []:=B m0 (G (H (F jt))) yh yi
lemma o6:X gY INP_ALL 10:=subRefuteFrom_of_rootFree yj
lemma rB:X 67628687360 INP_ALL 10:=U _ (H (H (F jt))) (Y 2014 o6)
lemma nj:X mC INP_ALL 7:=U _ (F (H (F jt))) (Y 1694 lO)
lemma uB:X n4 ad 8:=O (I (H (F jt))) (E (Y 3583 lO) (E (Y 3583 qb) (E (Y 3583 sD) J))) (by decide +kernel)
lemma uC:X 61083979264 ad 8:=U _ (G (F (F jt))) (Z (H (F (F jt))) uB)
lemma yk:X 357913920 ag 6:=O (F (F (F jt))) (E oi J) (by decide +kernel)
lemma sO:X kg ag 8:=O (I (F (F jt))) (E p5 (E (Y 4087 rj) (E (Y 4087 nq) (E yk J)))) (by decide +kernel)
lemma sP:X it af 8:=U _ (G (I (F jt))) (Z (H (I (F jt))) sO)
lemma sQ:X it ad 8:=U _ (F (I (F jt))) (Z (I (I (F jt))) sP)
lemma uD:X 715653120 ad 4:=U _ (G (G (I jt))) (Z (H (H (H jn))) p3)
lemma nH:X 27917395584 INP_ALL 5:=U _ (H (G (I jt))) (Y 3252 lE)
lemma rl:X jF INP_ALL 5:=U _ (F (G (I jt))) (Y 3612 ol)
lemma rk:X mD af 9:=U _ (I (G (I jt))) (Z (I (G (H jt))) qg)
lemma yl:X it ah 9:=U _ (G (H (I jt))) (Z (H (H (I jt))) rk)
lemma yx:T hk ax 10 []:=N (F (H (I jt))) (E (Y 3567 nj) (E (Y 3567 lO) (E (Z (H (H (G js))) sv) (E (Z (H (H (G js))) uC) (E (Z (H (H (G js))) sQ) (E (Z (H (H (G js))) su) (E (Z (H (H (G js))) nz) (E (Z (H (H (G js))) uD) (E (Z (H (H (G js))) ra) (E (Y 3567 nH) (E (Y 3567 nF) (E (Y 3567 rl) (E (Y 3567 ol) (E (Z (F (H (G js))) yl) J)))))))))))))) (by decide +kernel)
lemma nl:X j2 INP_ALL 5:=U _ (I (H (I jt))) (Y 2484 oj)
lemma qi:X vR INP_ALL 6:=U _ (G (F (I jt))) (Y 3676 ua)
lemma nI:X kC INP_ALL 8:=O (H (F (I jt))) (E nh (E nv (E o1 (E nl (E oN (E oB (E qi J))))))) (by decide +kernel)
lemma pa:X kD INP_ALL 8:=U _ (F (F (I jt))) (Y 3509 nI)
lemma oO:X pF INP_ALL 5:=U _ (I (F (I jt))) (Y 2481 nl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ju:((((((((((chkTr (unpackSw 0xc68646896cc74a60764870b3d2558) 15032386446 j2 INP_ALL cs)&&(chkTr (unpackSw lD) iW jd INP_ALL bo))&&(checkNodeS ko 7012878976 43150999808 iA 32 32 6 eN))&&(chkTr (unpackSw 0x7cc88681285e79814c04810808e0da0143494093db31564a70a6161cb1974d7) 2860 me INP_ALL cD))&&((((chkTr (unpackSw 0x9e0dc15b01905a11d80c84a8c97877c888b6896ca74c60764870b392518) lc lg INP_ALL cq)&&(chkTr (unpackSw 0x6896ca74c60764870b) 38654708004 lg INP_ALL cq))&&(checkNodeS pG 2717908992 43083890730 rS 0 0 3 []))&&(chkTr (unpackSw 0x6896cf74366161570908a0d015006201610f80884e8ce79488838c3d231840a2072582d61d4193295558497) 47982840620 vR INP_ALL eO)))&&((((checkNodeS h8 lJ lk hJ jN 0x208649249248618a28a28a2 8 eP)&&(checkNodeS h8 lJ lk hJ iD 8788130 8 eQ))&&(checkNodeS mE 2149583488 42958585856 kV 0 0 4 []))&&(chkTr (unpackSw 0x15d0970e301104b5db56148f4c98dc7907ca61264c347) 15267267456 mE ae cf)))&&((((cf.all (fun a=>aj.contains a))&&(checkNodeS 41439725952 7012878464 34426847488 rS 32 32 4 eR))&&(checkNodeS ko 7012878976 43150999808 iA kc 2145 6 eS))&&(checkNodeS h8 lJ lk hJ iD 8792226 8 eT)))&&(((((((checkNodeS h8 lJ lk hJ jN 0x218649249248618a28a28a2 8 eU)&&(checkNodeS h8 lJ lk hJ j7 0x9249218a28a28a2 8 eV))&&(jI.all (fun r=>[63,hX,h9,ig].contains r)))&&(chkTr (unpackSw 0x8dc7ca88481679015d04b09701145b3494173953d631564c698618214194513) ll h8 INP_ALL ct))&&((((chkTr (unpackSw 0xe26e20643524d86461cc7de15e76412372301f61f0a16a1) mF tM INP_ALL bE)&&(chkTr (unpackSw 0xe23e24d865e0641cc3467d212342349861e01218c32478651869e08620c392824164464) pH nZ INP_ALL cS))&&(chkTr (unpackSw qR) mG ic INP_ALL a7))&&(chkTr (unpackSw lS) mH ic INP_ALL a7)))&&((((chkTr (unpackSw iY) kE jf INP_ALL bt)&&(chkTr (unpackSw 0x6d054a7518e345d5cb2d714560d48768f50964e4c8) 939757056 iU INP_ALL b2))&&(chkTr (unpackSw 0xe33c55516cb25785d0643464d264c1d87de15d4635c57572d18cb11740b59d2a301f31f49f60719f0a13a1521689221) pI pG INP_ALL eW))&&(checkNodeS 63250108032 2717911680 60532196352 gN 32 32 4 eX)))&&((((checkNodeS hk kZ kB gQ 0x20820820820820820820820820820820820820820820820820820 0x269a69a59659659659249249249249249249248e38e28a2861861 10 eY)&&(chkTr (unpackSw 0x38568608480120250435d65e05c7d91de4c644b74c14a8c75dc70b11088d59031061c01679318a4846ca0e2) lm hk ac c3))&&(c3.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x7a20042de21b19c25929d1da496310) 67612438400 lm ac c4))))&&(((((((c4.all (fun a=>ac.contains a))&&(checkNodeS it 2724265984 60541280256 g2 ji 596523170 9 eZ))&&(checkNodeS hk kZ kB gQ 32 32 10 e0))&&(aD.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw lS) mH ic an bg)&&(bg.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0xc53d75516cb25d86335464845874c313607395689) kE ic an bg))&&(chkTr (unpackSw 0xc53dd5516cb25786304534b4dd6571d17e345e5de74c10141958d70729389f39b51b689) kW kQ an bC)))&&((((chkTr (unpackSw 0x5516cb0e32573dd8454dd6570451d134b7e358b71112329149260c02419831e78651e69808621238c8245cc7521642d2) mF l6 an bB)&&(chkTr (unpackSw 0xc53d75516dd24b863354458313395) mz je an aW))&&(checkNodeS kD 2153843328 60138628096 gP hQ 39217146018 9 e1))&&(checkNodeS hk kZ kB gQ 32 32 10 e2)))&&((((ay.all (fun a=>an.contains a))&&(chkTr (unpackSw 0xd04e0910cf11015218d1ce21025128f2d23133543973d541645851755761f6606a36e1722764822863) jF jl ao aY))&&(checkNodeS hk kZ kB gQ 32 34 10 e3))&&(chkTr (unpackSw 0x6e28643df5632600e17644595dd2da15b62379d31349719401541728e10f6a081a39450e2080881c2) mI iC ac ar))))&&(((((((checkNodeS hk kZ kB gQ 0x820820820820820820820820820820820820820820 0x9a69a69659649249249249249249249238e38a2861 10 e4)&&(ac.all (fun a=>a==hX||ao.contains a)))&&(i4.all (fun r=>[hX,hU,hW,hQ].contains r)))&&(ac.all (fun a=>a==hW||aD.contains a)))&&((((chkTr (unpackSw 0x8f0d015211100d04e) mJ kz ac bh)&&(bh.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x4c25054865815435c43423813044063c54431e02231a429f2612e269d61e71e6de0860061040c681f7a28a4864) mK lB INP_ALL b8))&&(chkTr (unpackSw 0x8d07d189280f84e78d14e05211008f0d100d4513504107566577186956d46132ca1cb28a5d4596) kF mK INP_ALL c5)))&&((((chkTr (unpackSw 0x11015108f0d200d04e5965d68a28e271275068f6d160d64e28a2ca) 15036112896 jZ INP_ALL bu)&&(chkTr (unpackSw 0x6d585b3c956124f0c37578dd44b5e32d114562179530f49b1890037238973896547d4348) 30072225792 j0 INP_ALL cl))&&(chkTr (unpackSw 0x86489f6956d875671361765424c2870c61013d240d) pJ pH INP_ALL e5))&&(chkTr (unpackSw 0x6d58583d32570d474f8d244d5d32d114e62178d1a302071b88f42159529b11a6890886487ce) 64440483840 pJ INP_ALL e6)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qj:X 15032386446 INP_ALL 5:=U _ (G (G (G ju))) (Y 2481 nl)
lemma o7:X iW INP_ALL 5:=U _ (H (G (G ju))) (Y 2835 m8)
lemma rm:X ko INP_ALL 6:=O (F (G (G ju))) (E o7 J) (by decide +kernel)
lemma sR:X 2860 INP_ALL 3:=U _ (I (G (G ju))) (Y 1204 od)
lemma nJ:X lc INP_ALL 3:=U _ (G (H (G ju))) (Y 2353 o4)
lemma qk:X 38654708004 INP_ALL 3:=U _ (H (H (G ju))) (Y 2353 o4)
lemma rn:X pG INP_ALL 3:=O (F (H (G ju))) J (by decide +kernel)
lemma uE:X 47982840620 INP_ALL 6:=U _ (I (H (G ju))) (Y 3477 qi)
lemma yu:T h8 ac 8 []:=N (G (F (G ju))) (E (Y 4063 oO) (E (Y 4063 nE) (E (Y 4063 qj) (E (Y 4063 o7) (E (Y 4063 m8) (E (Y 4063 nl) (E (Y 4063 rm) (E (Y 4063 nC) (E (Y 4063 sR) (E (Y 4063 nJ) (E (Y 4063 qk) (E (Y 4063 oB) (E (Y 4063 rn) (E (Y 4063 uE) (E sw J))))))))))))))) (by decide +kernel)
lemma yq:T h8 ah 8 kh:=N (H (F (G ju))) (E (Y 4079 nE) (E (Y 4079 m8) (E (Y 4079 rm) (E sL J)))) (by decide +kernel)
lemma uF:X mE aj 4:=O (F (F (G ju))) J (by decide +kernel)
lemma sS:X 15267267456 ae 4:=U _ (I (F (G ju))) (Z (G (I (G ju))) uF)
lemma o8:X 41439725952 INP_ALL 4:=O (H (I (G ju))) (E nJ J) (by decide +kernel)
lemma ro:X ko ae 6:=O (F (I (G ju))) (E sS (E (Y 3967 o8) J)) (by decide +kernel)
lemma yo:T h8 ae 8 kL:=N (I (I (G ju))) (E (Y 3967 nE) (E (Y 3967 qj) (E (Y 3967 nl) (E ro J)))) (by decide +kernel)
lemma ym:T h8 ai 8 jU:=N (G (G (H ju))) (E (Y 4094 oO) (E (Y 4094 nE) (E (Y 4094 qj) (E (Y 4094 o7) (E (Y 4094 m8) (E (Y 4094 nl) (E (Y 4094 rm) (E (Y 4094 nC) (E (Y 4094 sR) (E (Y 4094 nJ) (E (Y 4094 qk) (E (Y 4094 oB) (E (Y 4094 rn) (E (Y 4094 uE) (E qU J))))))))))))))) (by decide +kernel)
lemma yn:T h8 INP_ALL 8 jI:=N (H (G (H ju))) (E oO (E nE (E qj (E o7 (E m8 (E nl (E nC (E sR (E nJ (E rn J)))))))))) (by decide +kernel)
lemma yp:T h8 INP_ALL 8 jU:=B 63 (I (F (F jm))) ym (rootFree_reqMono (F (G (H ju))) yn)
lemma yr:T h8 INP_ALL 8 kL:=B hX (F (F (H jt))) yo yp
lemma yv:T h8 INP_ALL 8 kh:=B h9 (F (I (F jm))) yq yr
lemma yw:T h8 INP_ALL 8 []:=B ig (H (F (F jm))) yu yv
lemma rp:X h8 INP_ALL 8:=subRefuteFrom_of_rootFree yw
lemma os:X ll INP_ALL 8:=U _ (I (G (H ju))) (Y 2995 rp)
lemma rq:X mF INP_ALL 6:=U _ (G (H (H ju))) (Y 1679 qb)
lemma ql:X pH INP_ALL 6:=U _ (H (H (H ju))) (Y 1691 sD)
lemma rr:X mG INP_ALL 5:=U _ (F (H (H ju))) (Y 2744 lF)
lemma pb:X mH INP_ALL 5:=U _ (I (H (H ju))) (Y 2744 lF)
lemma nK:X kE INP_ALL 5:=U _ (G (F (H ju))) (Y 3252 lE)
lemma rs:X 939757056 INP_ALL 5:=U _ (H (F (H ju))) (Y 3612 ol)
lemma o9:X pI INP_ALL 3:=U _ (F (F (H ju))) (Y 2737 rn)
lemma sT:X 63250108032 INP_ALL 4:=O (I (F (H ju))) (E o9 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yy:T hk ad 10 kY:=N (G (I (H ju))) (E sQ (E (Y 3583 pa) (E (Y 3583 os) (E uC (E (Y 3583 lO) (E sv (E (Y 3583 nj) (E (Y 3583 rq) (E (Y 3583 ql) (E oJ (E (Y 3583 lE) (E (Y 3583 p8) (E (Y 3583 mZ) (E (Y 3583 nB) (E (Y 3583 ol) (E (Y 3583 ny) (E (Y 3583 rl) (E (Y 3583 qf) (E (Y 3583 nF) (E (Y 3583 nH) (E (Y 3583 rr) (E (Y 3583 pb) (E (Y 3583 nK) (E (Y 3583 rs) (E (Y 3583 sT) (E oC (E su (E nz (E ra (E o5 (E uD (E (Y 3583 o9) (E (Y 3583 od) (E (Y 3583 om) (E (Y 3583 oI) J))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma yz:T hk ad 10 []:=B h9 (G (F (G js))) yx yy
lemma uG:X hk ad 10:=subRefuteFrom_of_rootFree yz
lemma uH:X lm ac 10:=U _ (H (I (H ju))) (Z (F (I (H ju))) uG)
lemma uS:X 67612438400 ac 10:=U _ (I (I (H ju))) (Z (G (G (F ju))) uH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yA:X it al 9:=O (H (G (F ju))) (E (Z (H (G (F jn))) rf) (E (Z (F (F (G jn))) rg) (E (Y 2015 rr) (E (Y 2015 lE) (E (Y 2015 lF) J))))) (by decide +kernel)
lemma yL:T hk al 10 []:=N (F (G (F ju))) (E yA J) (by decide +kernel)
lemma yJ:T hk aD 10 iK:=rootFree_of_subRefuteFrom _ (Z (I (G (F ju))) uG)
lemma uI:X mH an 6:=U _ (G (H (F ju))) (Z (H (H (F ju))) oJ)
lemma yB:X kE an 6:=U _ (F (H (F ju))) (Z (H (H (F ju))) oJ)
lemma yC:X kW an 6:=U _ (I (H (F ju))) (Z (G (F (H js))) oK)
lemma yD:X mF an 7:=U _ (G (F (F ju))) (Z (I (H (I jr))) sx)
lemma yE:X mz an 4:=U _ (H (F (F ju))) (Z (H (H (G jn))) oC)
lemma rt:X kD an 9:=O (F (F (F ju))) (E uI (E yB (E yC (E yD (E (Y 3071 nj) (E yE J)))))) (by decide +kernel)
lemma yH:T hk ay 10 kM:=N (I (F (F ju))) (E (Z (G (I (F ju))) rt) J) (by decide +kernel)
lemma sU:X jF ao 7:=U _ (H (I (F ju))) (Z (G (H (G jt))) rh)
lemma yF:T hk ao 10 jO:=N (F (I (F ju))) (E sU J) (by decide +kernel)
lemma ru:X mI ac 4:=U _ (I (I (F ju))) (Z (I (H (G jn))) l9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yG:T hk ac 10 i4:=N (G (G (I ju))) (E (Y 4063 pa) (E (Y 4063 os) (E (Y 4063 lO) (E (Y 4063 nj) (E (Y 4063 rq) (E (Y 4063 ql) (E rf (E (Y 4063 lE) (E (Y 4063 p8) (E (Y 4063 mZ) (E (Y 4063 nB) (E (Y 4063 lF) (E (Y 4063 ol) (E (Y 4063 ny) (E (Y 4063 qf) (E (Y 4063 nF) (E (Y 4063 nH) (E (Y 4063 rr) (E (Y 4063 pb) (E (Y 4063 nK) (E (Y 4063 rs) (E (Y 4063 sT) (E oH (E ru (E (Y 4063 o9) (E (Y 4063 od) (E (Y 4063 om) (E (Y 4063 oI) J)))))))))))))))))))))))))))) (by decide +kernel)
lemma yI:T hk ac 10 jO:=B hX (H (G (I ju))) yF (rootFree_reqMono (F (G (I ju))) yG)
lemma yK:T hk ac 10 kM:=B hU (F (F (F jr))) yH yI
lemma yM:T hk ac 10 iK:=B hW (I (G (I ju))) yJ yK
lemma yN:T hk ac 10 []:=B hQ (F (F (I jn))) yL yM
lemma rC:X hk ac 10:=subRefuteFrom_of_rootFree yN
lemma s4:X mJ ac 7:=U _ (G (H (I ju))) (Z (H (H (I ju))) qe)
lemma sV:X mK INP_ALL 8:=U _ (F (H (I ju))) (Y 990 nD)
lemma ot:X kF INP_ALL 8:=U _ (I (H (I ju))) (Y 3513 sV)
lemma sY:X 15036112896 INP_ALL 5:=U _ (G (F (I ju))) (Y 1449 oZ)
lemma sZ:X 30072225792 INP_ALL 5:=U _ (H (F (I ju))) (Y 2650 q1)
lemma qm:X pJ INP_ALL 6:=U _ (F (F (I ju))) (Y 3642 ql)
lemma uT:X 64440483840 INP_ALL 6:=U _ (I (F (I ju))) (Y 2682 qm)
abbrev s3:List St:=(Rq g3 lK fh ag i8 gQ 0x820820820820820820820820 0x9659a69a69a38e3924861862 11).flatMap (kidsL g3 gQ 0x820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y3:(Rq g3 lK fh ag i8 gQ 0x820820820820820820820820 0x9659a69a69a38e3924861862 11).all (fun s=>!isGoalW lK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2:(s3.take 5).all (Fn g3 lK ln gQ 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y1:(s3.drop 5).all (Fn g3 lK ln gQ 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jv:((((((((((chkTr (unpackSw 0x7937d78168558948d860d6516906cf70e7521cb20a045084) mt jF aZ bi)&&(bi.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x6db8493d556124f0c37598c74535df2cd14161a7883144a018e00288b41758b80f5097d43484c8) kf h7 aw bD))&&(chkTr (unpackSw 0x319531b48960f7a10431c934f4d565b7e108621839e50c6928242563dc10628c41259871e8a42d845e) lz kf aZ bG))&&((((bG.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0xce3d254f6d225184d3464c36461c57c11434585d574f2d78d31014135a170d2a389f32148960919f51b221) kG kf aZ bG))&&(checkNodeS g3 lK ln gQ iD 9316515 11 e7))&&(chkTr (unpackSw 0x7937d68178558948d860d6506916cf70e7524d555734f3d11ca20b24b0440850c5) kx jF aB bi)))&&((((chkTr (unpackSw 0x38868b08980a20c5073546570477d61d84d34537511588d02d35cd41672310a8a229059f31f62201079c1964a23d66ca0e2) mC h7 aB bD)&&(chkTr (unpackSw 0x1f0600a10e212316461f6606a16e2723764) kG ox INP_ALL cu))&&(checkNodeS g3 lK ln gQ iD 9316515 11 e8))&&(chkTr (unpackSw 0x6d88643d254c25e0c674c5cc61348771758b6955096544c8) mo iJ af aV)))&&((((checkNodeS h7 rW pt gN iD 9058529 8 e9)&&(chkTr (unpackSw 0x7937d78168588948d560d6516906d270e74f51855830734b38a3cc4084491cb0450840c6) lz h7 aO a3))&&(a3.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x1151580970d60130548a171b40f289) 817892352 lY ag a5)))&&(((((((chkTr (unpackSw 0x6d88643d255e24c0c6613717695654) l3 l3 af c6)&&(c6.all (fun a=>ad.contains a)))&&(checkNodeS ke 543164928 411042816 kV kc 2210 7 fa))&&(aG.all (fun a=>ag.contains a)))&&((((aG.all (fun a=>af.contains a))&&(checkNodeS vS 543230464 411206656 gN 32 32 8 fb))&&(chkTr (unpackSw 0x7997da81e85d89c8db51855730734838c3cb40a4490860c5) kG vS aO c7))&&(c7.all (fun a=>aG.contains a))))&&((((chkTr (unpackSw 0x79b7cf8438898d561d6516896c570b75748b4cd5095415875cb3113c24084481851c22032442842c10050c6) mL h7 aO a3)&&(chkTr (unpackSw 0x39769809681321435d65e05c7d91de4d84457461448c12dc5d670511088d29031061c00a7871844966ca0e2) kH jc ag bE))&&(chkTr (unpackSw jV) kx kt ag a6))&&(chkTr (unpackSw 0x7937d78168558948d86136546956d67177584d751630734b38a3c940844c045084) kv my ag b6)))&&((((checkNodeS g3 lK ln gQ kJ 2512094898338 11 fc)&&(aO.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x7e182465b69e4d551834f3921c920c043086) kv ke az c8))&&(c8.all (fun a=>aG.contains a)))))&&(((((((chkTr (unpackSw 0x79a7c880884288e8d461c64a6826c47107564844c750a54158d5c43023493883c340844a1831cb2452c20c6) mM h7 az a3)&&(chkTr (unpackSw 0x6ce8503d255124f0cd7608d25e32e115f61a78e32049d19b01a71489129511468880f088642) 23997276160 kf INP_ALL c0))&&(checkNodeS g3 lK ln gQ iD 9312419 11 fd))&&(az.all (fun a=>ag.contains a)))&&((((chkTr (unpackSw 0x6d40d72533d88554d56600631df3647e17232814068834956210031a131e79b5186a408621e3928127642d2) mJ i3 ag a2)&&(chkTr (unpackSw 0x704a0880cb10914c1931d62142572952d831f3623a03e342146449f4e35225615a05e461f6626a06e37217647e3822) mL ox INP_ALL cu))&&(chkTr (unpackSw 0x451931d72152562942d831f3633a13e242046461f6606a16e27237647e3) pK ox INP_ALL cu))&&(chkTr (unpackSw 0x15208f00d0d011104e) mM pK INP_ALL fe)))&&((((chkTr (unpackSw 0x4580f8508d278d7d188e65d2152562d81931d7294) 32220241920 mq INP_ALL cK)&&(chkTr (unpackSw 0x8e37e18a282214504310408444b34940a38c3c830774a64c70868b6c96072c81cb28920a5d74d5596516) iJ jf INP_ALL bt))&&(chkTr (unpackSw km) ms iW INP_ALL cv))&&(chkTr (unpackSw 0x8c980a78c84788b7c81550960180d31170542ca2075d651344f39031075b69c61c) kn pF INP_ALL ff)))&&((((checkNodeS 32220243840 6448824960 25771418880 hJ lL 0x258e38e38e38e38e38e3861861861861 9 fg)&&(chkTr (unpackSw 0xcc3cb54a6c72488490643634c965f1e07e115e45d5c77592df8db1074175a171328989501930749f19b7833a1509) i2 kD ag cg))&&(cg.all (fun a=>an.contains a)))&&(checkNodeS n5 37748864 268960768 511 0 0 4 []))))&&(((((((chkTr (unpackSw 0x6606a161f7236e27640600a101f1230e2164) mw n5 ag ch)&&(ch.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x4d551359634938730840a3cb44c1c720766169f6207226e376405f0a00211230e21648a2) mI jM ag ar))&&(chkTr (unpackSw 0x51338d1da21919b29d25c2de66069f6217236e276406009f0211230e2164) ml jM ag ar))&&((((chkTr (unpackSw 0x1da21b19929d25c2de6606a161f7236e27640600a101f1230e2164) 19634061312 n5 ag ch)&&(chkTr (unpackSw jV) mk jM ag ar))&&(checkNodeS g3 lK ln gQ 0x820820820820820820820820 0x9659a69a69a38e3924861862 11 fh))&&(ag.all (fun a=>a==hX||az.contains a))))&&((((i8.all (fun r=>[hX,iE,hU,hW].contains r))&&(ag.all (fun a=>a==iE||aO.contains a)))&&(ag.all (fun a=>a==hW||aB.contains a)))&&(ag.all (fun a=>a==hU||aZ.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yO:X mt aZ 7:=U _ (G (G (G jv))) (Z (H (G (G jv))) sU)
lemma qn:X kf aw 8:=U _ (F (G (G jv))) (Z (I (F (F js))) sF)
lemma yP:X lz aZ 8:=U _ (I (G (G jv))) (Z (G (H (G jv))) qn)
lemma yQ:X kG aZ 8:=U _ (H (H (G jv))) (Z (G (H (G jv))) qn)
lemma zk:T g3 aZ 11 []:=N (F (H (G jv))) (E yO (E yP (E yQ (E (Y 3063 nj) J)))) (by decide +kernel)
lemma yR:X kx aB 7:=U _ (I (H (G jv))) (Z (H (G (G jv))) sU)
lemma yS:X mC aB 8:=U _ (G (F (G jv))) (Z (I (F (F js))) sF)
lemma qo:X kG INP_ALL 7:=U _ (H (F (G jv))) (Y 1807 o2)
lemma zi:T g3 aB 11 iz:=N (F (F (G jv))) (E yR (E un (E yS (E (Y 3575 qo) J)))) (by decide +kernel)
lemma yT:X mo af 6:=U _ (I (F (G jv))) (Z (F (F (F jp))) oY)
lemma qp:X h7 al 8:=O (G (I (G jv))) (E (Z (F (F (G jn))) yT) (E (Z (F (F (G jn))) sh) (E (Z (H (G (F jn))) nn) (E (Y 2015 lE) J)))) (by decide +kernel)
lemma yW:X lz aO 8:=U _ (H (I (G jv))) (Z (F (I (G jv))) qp)
lemma yU:X 817892352 ag 4:=U _ (I (I (G jv))) (Z (I (H (H jn))) qX)
lemma qq:X l3 af 4:=U _ (G (G (H jv))) (Z (H (G (H jv))) ra)
lemma uJ:X ke aG 7:=O (F (G (H jv))) (E (Z (I (G (H jv))) yU) (E (Z (G (H (H jv))) qq) J)) (by decide +kernel)
lemma yV:X vS aG 8:=O (H (H (H jv))) (E uJ J) (by decide +kernel)
lemma yX:X kG aO 8:=U _ (F (H (H jv))) (Z (I (H (H jv))) yV)
lemma yY:X mL aO 8:=U _ (G (F (H jv))) (Z (F (I (G jv))) qp)
lemma uK:X kH ag 9:=U _ (H (F (H jv))) (Z (G (I (G jm))) uu)
lemma uL:X kx ag 6:=U _ (F (F (H jv))) (Z (G (F (G jq))) p5)
lemma uM:X kv ag 6:=U _ (I (F (H jv))) (Z (H (H (F js))) sE)
lemma zg:T g3 aO 11 h6:=N (G (I (H jv))) (E yW (E yX (E yY (E (Z (H (I (H jv))) uK) (E (Z (H (I (H jv))) uL) (E (Y 3831 m6) (E (Z (H (I (H jv))) uM) J))))))) (by decide +kernel)
lemma yZ:X kv az 7:=U _ (F (I (H jv))) (Z (I (I (H jv))) uJ)
lemma y0:X mM az 8:=U _ (G (G (F jv))) (Z (F (I (G jv))) qp)
lemma rv:X 23997276160 INP_ALL 7:=U _ (H (G (F jv))) (Y 3674 qd)
lemma ze:T g3 az 11 jW:=N (F (G (F jv))) (E yZ (E y0 (E (Z (I (G (F jv))) uK) (E (Y 3959 rv) J)))) (by decide +kernel)
lemma y4:X mJ ag 8:=U _ (G (H (F jv))) (Z (H (F (H jm))) oL)
lemma rx:X mL INP_ALL 7:=U _ (H (H (F jv))) (Y 1807 o2)
lemma uN:X pK INP_ALL 7:=U _ (F (H (F jv))) (Y 1807 o2)
lemma ry:X mM INP_ALL 7:=U _ (I (H (F jv))) (Y 939 uN)
lemma sW:X 32220241920 INP_ALL 7:=U _ (G (F (F jv))) (Y 1958 o3)
lemma sX:X iJ INP_ALL 5:=U _ (H (F (F jv))) (Y 3252 lE)
lemma pc:X ms INP_ALL 5:=U _ (F (F (F jv))) (Y 2866 o7)
lemma oP:X kn INP_ALL 5:=U _ (I (F (F jv))) (Y 2467 oO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rz:X 32220243840 INP_ALL 9:=O (G (I (F jv))) (E oq (E nj (E o3 (E qo (E rx (E m6 (E ry (E sW (E sX (E pc (E nB (E oP (E nx (E ny (E nq (E oo (E rl (E nH (E sY (E sZ (E oI J))))))))))))))))))))) (by decide +kernel)
lemma y5:X i2 ag 9:=U _ (H (I (F jv))) (Z (F (I (F jv))) rt)
lemma uO:X n5 ag 4:=O (I (I (F jv))) J (by decide +kernel)
lemma y6:X mw ag 4:=U _ (G (G (I jv))) (Z (H (G (I jv))) uO)
lemma y7:X mI ag 4:=U _ (F (G (I jv))) (Z (I (F (G jq))) oi)
lemma y8:X ml ag 4:=U _ (I (G (I jv))) (Z (I (F (G jq))) oi)
lemma y9:X 19634061312 ag 4:=U _ (G (H (I jv))) (Z (H (G (I jv))) uO)
lemma zd:X mk ag 4:=U _ (H (H (I jv))) (Z (I (F (G jq))) oi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf:T g3 ag 11 i8:=N (F (H (I jv))) (E y4 (E uv (E (Y 4087 rz) (E y5 (E uM (E uL (E (Y 4087 qo) (E (Y 4087 nj) (E (Y 4087 rv) (E y6 (E y7 (E y8 (E y9 (E zd (E (Y 4087 qf) (E (Y 4087 rl) J)))))))))))))))) (expandR g3 lK ln gQ 0x820820820820820820820820 8 (Rq g3 lK fh ag i8 gQ 0x820820820820820820820820 0x9659a69a69a38e3924861862 11) y3 (all_first s3 (Fn g3 lK ln gQ 0x820820820820820820820820 10) 5 y2 y1))
lemma zh:T g3 ag 11 jW:=B hX (I (H (I jv))) ze (rootFree_reqMono (G (F (I jv))) zf)
lemma zj:T g3 ag 11 h6:=B iE (H (F (I jv))) zg zh
lemma zl:T g3 ag 11 iz:=B hW (F (F (I jv))) zi (rootFree_reqMono (F (I (G jt))) zj)
lemma zm:T g3 ag 11 []:=B hU (I (F (I jv))) zk zl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jw:((((((((((chkTr (unpackSw 0x4c949b58f5615c334b31d3e344519a2602c264268361e7056e47460060df7a4) j4 g3 ak bj)&&(bj.all (fun a=>ag.contains a)))&&(checkNodeS ii 7019252352 60609438976 k5 0x820820820820820820820820820820820820 0x8259a69a69e79e79e78e39249618618a28a3 12 fj))&&(aC.all (fun a=>ac.contains a)))&&((((aC.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x590930df10d1471991da21426028e2da35d3973e345d4db5615db65e6e47e4) jE l8 ae bH))&&(bH.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x39168e09281120d5103636600647d11df4e245d7511518e32d95dc41772211c89029359631c6100167a21964843c46e2256) kH jE ac c9)))&&((((c9.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x6e385d3cb5572510c57618db4495d52cf14361f307660348) kw kF INP_ALL ci))&&(chkTr (unpackSw 0x38a68908c80820b5073626480641e34df45074a1508e22d15cd41670710d89f29759331c61300a3c46d6256) 49404373888 kC INP_ALL ce))&&(chkTr (unpackSw pL) 50164067200 h8 INP_ALL ct)))&&((((chkTr (unpackSw 0x11015208f0d100d04e5968a271c28a) 50176122880 mK INP_ALL c5)&&(chkTr (unpackSw iY) 57982283136 h7 INP_ALL bW))&&(checkNodeS ii 7019252352 60609438976 k5 g9 0x279e79e79e69a69a69a69a69a69a69a59659659659659649249249249249249249248e38e38e38e38e28a28a28a1861 12 fk))&&(ac.all (fun a=>a==iE||aC.contains a))))&&(((((((chkTr (unpackSw 0x8dc7ca89081678415904710d09345d34b39764c698214) ii ii ad da)&&(da.all (fun a=>ac.contains a)))&&(chkKill ii 12 14 aB))&&(chkTr (unpackSw 0x4d559634938830740a3cb44c6436826017046c57467e18a2) i5 g3 ag bj))&&((((chkTr (unpackSw 0x1025885cc50954a4874cb88e8d280f85078d7d171a) i5 i5 aj db)&&(db.all (fun a=>ag.contains a)))&&(chkKill i5 11 14 aF))&&(chkKill iT 11 14 ax)))&&((((chkKill ii 12 14 aN)&&(chkKill jk 10 14 bn))&&(chkKill ii 12 14 aD))&&(aD.all (fun a=>ac.contains a))))&&((((chkKill ii 12 14 ad)&&(chkTr (unpackSw 0x4ce50e48258855a5e035039a30440a3dc4621c42021812812592df69c6037027610430840051637e28227a3) ku iT ak bY))&&(chkKill ku 11 14 aO))&&(aO.all (fun a=>ak.contains a)))))&&(((((((chkKill i5 11 14 aU)&&(aU.all (fun a=>aj.contains a)))&&(chkKill iT 11 14 cw))&&(cw.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw kS) g3 g3 ap bj)&&(chkKill g3 11 14 cx))&&(cx.all (fun a=>ap.contains a)))&&(chkKill ku 11 14 bx)))&&((((chkKill ii 12 14 aC)&&(chkKill j4 11 14 ak))&&(chkTr (unpackSw 0x4cb52349d5915515c53493a131b4213e34431ca22219c2a32612c46446a461e7036c574604509f0061240df7e18a2) j4 g3 an bj))&&(chkKill j4 11 14 aZ)))&&((((aZ.all (fun a=>an.contains a))&&(chkKill i5 11 14 aR))&&(chkKill iT 11 14 cy))&&(cy.all (fun a=>ah.contains a)))))&&(((((((chkKill g3 11 14 cz)&&(cz.all (fun a=>ap.contains a)))&&(chkKill hI 11 14 aK))&&(chkKill j4 11 14 ay))&&((((chkKill j4 11 14 an)&&(chkKill g3 11 14 az))&&(chkKill i5 11 14 aT))&&(aT.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x55a6d40c22483e084e4dd6570451cb3637d159971310128741f88d51b3a15de464) 511303680 i3 ae a2)&&(chkTr (unpackSw 0xce3c255a6d42488601525de10d40159971328789f00f30349b6151897a108f51b) ly 7866270 ae bk))&&(bk.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0xdb16100f04911581b85c8dc7907ca8966de61264c71824c18e2943953d8456311354417497) pM mE ae cf)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qr:X g3 ag 11:=subRefuteFrom_of_rootFree zm
lemma uU:X j4 ak 11:=U _ (G (G (G jw))) (Z (H (G (G jw))) qr)
lemma zn:T ii aC 12 []:=N (F (G (G jw))) (E (Z (I (G (G jw))) p7) (E (Z (I (G (G jw))) rA) (E (Z (I (G (G jw))) uQ) (E (Z (I (G (G jw))) uR) (E (Y 3807 rB) (E (Z (I (G (G jw))) uS) (E (Z (I (G (G jw))) rC) (E (Z (I (G (G jw))) oW) (E (Z (I (G (G jw))) s4) (E (Y 3807 o3) (E (Y 3807 os) (E (Y 3807 ot) (E (Z (I (G (G jw))) nn) (E (Z (I (G (G jw))) lT) (E (Z (I (G (G jw))) oh) (E (Z (I (G (G jw))) ru) (E (Z (I (G (G jw))) ng) (E (Z (I (G (G jw))) on) (E (Y 3807 nH) (E (Y 3807 sY) (E (Y 3807 sZ) (E (Y 3807 nx) (E (Y 3807 uT) (E (Z (G (H (G jw))) uU) J)))))))))))))))))))))))) (by decide +kernel)
lemma uV:X jE ae 9:=U _ (H (H (G jw))) (Z (F (H (G jw))) uq)
lemma s5:X kH ac 9:=U _ (I (H (G jw))) (Z (G (F (G jw))) uV)
lemma rD:X kw INP_ALL 8:=U _ (H (F (G jw))) (Y 3900 ot)
lemma s6:X 49404373888 INP_ALL 8:=U _ (F (F (G jw))) (Y 3509 nI)
lemma s7:X 50164067200 INP_ALL 8:=U _ (I (F (G jw))) (Y 2995 rp)
lemma s8:X 50176122880 INP_ALL 8:=U _ (G (I (G jw))) (Y 3513 sV)
lemma qs:X 57982283136 INP_ALL 7:=U _ (H (I (G jw))) (Y 3508 nh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zo:T ii ac 12 [iE]:=N (F (I (G jw))) (E (Y 4063 rB) (E uS (E rC (E rA (E uQ (E uR (E qa (E s5 (E (Y 4063 rz) (E (Y 4063 os) (E (Y 4063 ot) (E (Y 4063 rD) (E (Y 4063 pa) (E (Y 4063 s6) (E (Y 4063 s7) (E (Y 4063 s8) (E p7 (E p4 (E s4 (E (Y 4063 o3) (E (Y 4063 nh) (E (Y 4063 lO) (E sw (E (Y 4063 oq) (E (Y 4063 nj) (E (Y 4063 qo) (E (Y 4063 rx) (E (Y 4063 m6) (E (Y 4063 ry) (E (Y 4063 rv) (E (Y 4063 sW) (E (Y 4063 qs) (E q7 (E (Y 4063 uT) (E (Y 4063 q8) (E (Y 4063 rq) (E (Y 4063 ql) (E oW (E nt (E q4 (E np (E sE (E rf (E (Y 4063 nH) (E (Y 4063 sY) (E (Y 4063 sZ) (E (Y 4063 nx) (E (Y 4063 sX) (E (Y 4063 lE) (E (Y 4063 oj) (E (Y 4063 q2) (E (Y 4063 p6) (E (Y 4063 p8) (E (Y 4063 mZ) (E (Y 4063 nB) (E (Y 4063 oG) (E (Y 4063 lF) (E nn (E lT (E oh (E ru (E ng (E on J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma zp:T ii ac 12 []:=B iE (I (I (G jw))) zn zo
lemma pd:X ii ac 12:=subRefuteFrom_of_rootFree zp
lemma s9:X ii ad 12:=U _ (G (G (H jw))) (Z (H (G (H jw))) pd)
lemma EW:T gN aB 14 [63,m0,kK,h9,ig,ir,hX,iE,hU,hQ]:=killP (F (G (H jw))) (Z (H (I (F js))) s9)
lemma uW:X i5 ag 11:=U _ (I (G (H jw))) (Z (H (G (G jw))) qr)
lemma qt:X i5 aj 11:=U _ (G (H (H jw))) (Z (H (H (H jw))) uW)
lemma EX:T gN aF 14 [63,kK,jS,h9,ig,ir,hX,iE,hU,hQ]:=killP (F (H (H jw))) (Z (F (H (H js))) qt)
lemma EY:T gN ax 14 [63,m0,kK,jS,ig,ir,hX,iE,hU,hQ]:=killP (I (H (H jw))) (Z (F (H (G js))) oE)
lemma EZ:T gN aN 14 [63,m0,jS,h9,ig,ir,hX,iE,hU,hQ]:=killP (G (F (H jw))) (Z (F (G (G js))) s9)
lemma E0:T gN bn 14 [m0,kK,jS,h9,ig,ir,hX,iE,hU,hQ]:=killP (H (F (H jw))) tX
lemma E1:T gN aD 14 [63,m0,kK,jS,h9,ir,hX,iE,hU,hQ]:=killP (F (F (H jw))) (Z (I (F (H jw))) pd)
lemma E2:T gN ad 14 [63,m0,kK,jS,h9,ig,ir,hX,iE,hU,hQ]:=killP (G (I (H jw))) s9
lemma uX:X ku ak 11:=U _ (H (I (H jw))) (Z (G (G (F jq))) oE)
lemma E3:T gN aO 14 [63,m0,kK,h9,ig,ir,hX,hW,hU,hQ]:=killP (F (I (H jw))) (Z (I (I (H jw))) uX)
lemma E4:T gN aU 14 [63,kK,jS,h9,ig,ir,hX,hW,hU,hQ]:=killP (G (G (F jw))) (Z (H (G (F jw))) qt)
lemma E5:T gN cw 14 [63,m0,kK,jS,ig,ir,hX,hW,hU,hQ]:=killP (F (G (F jw))) (Z (I (G (F jw))) oE)
lemma rE:X g3 ap 11:=U _ (G (H (F jw))) (Z (H (G (G jw))) qr)
lemma E6:T gN cx 14 [63,m0,jS,h9,ig,ir,hX,hW,hU,hQ]:=killP (H (H (F jw))) (Z (F (H (F jw))) rE)
lemma E7:T gN bx 14 [m0,kK,jS,h9,ig,ir,hX,hW,hU,hQ]:=killP (I (H (F jw))) (Z (H (G (F jq))) uX)
lemma E8:T gN aC 14 [63,m0,kK,jS,h9,ir,hX,hW,hU,hQ]:=killP (G (F (F jw))) (Z (I (G (G jw))) pd)
lemma E9:T gN ak 14 [63,m0,kK,jS,h9,ig,ir,hX,hW,hU,hQ]:=killP (H (F (F jw))) uU
lemma ta:X j4 an 11:=U _ (F (F (F jw))) (Z (H (G (G jw))) qr)
lemma Fa:T gN aZ 14 [63,m0,kK,h9,ig,ir,hX,iE,hW,hQ]:=killP (I (F (F jw))) (Z (G (I (F jw))) ta)
lemma Fb:T gN aR 14 [63,kK,jS,h9,ig,ir,hX,iE,hW,hQ]:=killP (H (I (F jw))) (Z (G (I (I jm))) qt)
lemma Fc:T gN cy 14 [63,m0,kK,jS,ig,ir,hX,iE,hW,hQ]:=killP (F (I (F jw))) (Z (I (I (F jw))) oE)
lemma Fd:T gN cz 14 [63,m0,jS,h9,ig,ir,hX,iE,hW,hQ]:=killP (G (G (I jw))) (Z (H (G (I jw))) rE)
lemma Fe:T gN aK 14 [m0,kK,jS,h9,ig,ir,hX,iE,hW,hQ]:=killP (F (G (I jw))) (Z (F (G (I jp))) q3)
lemma Ff:T gN ay 14 [63,m0,kK,jS,h9,ir,hX,iE,hW,hQ]:=killP (I (G (I jw))) (Z (G (I (F ju))) ta)
lemma Fg:T gN an 14 [63,m0,kK,jS,h9,ig,ir,hX,iE,hW,hQ]:=killP (G (H (I jw))) ta
lemma Fh:T gN az 14 [63,m0,kK,h9,ig,ir,iE,hW,hU,hQ]:=killP (H (H (I jw))) (Z (I (G (F jv))) qr)
lemma Fi:T gN aT 14 [63,kK,jS,h9,ig,ir,iE,hW,hU,hQ]:=killP (F (H (I jw))) (Z (I (H (I jw))) qt)
lemma vb:X 511303680 ae 8:=U _ (G (F (I jw))) (Z (H (F (H jm))) oL)
lemma u0:X ly ae 7:=U _ (H (F (I jw))) (Z (F (F (I jw))) rd)
lemma oQ:X pM ae 4:=U _ (I (F (I jw))) (Z (G (I (G ju))) uF)
abbrev mb:List St:=(Rq j5 rY fq ae m9 gM lL 0x269a59659659659249249249248e28a1 10).flatMap (kidsL j5 gM lL 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zA:(Rq j5 rY fq ae m9 gM lL 0x269a59659659659249249249248e28a1 10).all (fun s=>!isGoalW rY s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zz:(mb.take 15).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zy:((mb.drop 15).take 15).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zx:((mb.drop 30).take 15).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zw:((mb.drop 45).take 20).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zv:((mb.drop 65).take 15).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zu:((mb.drop 80).take 19).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zt:((mb.drop 99).take 16).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zr:(mb.drop 115).all (Fn j5 rY pR gM lL 9)=true:=by decide +kernel
abbrev nm:List St:=(Rt 59992968640 7033849984 fu ae gM 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10).flatMap (kidsL 59992968640 gM 0x20820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zK:(Rt 59992968640 7033849984 fu ae gM 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10).all (fun s=>!isGoalW 7033849984 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zJ:(nm.take 20).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zI:((nm.drop 20).take 14).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zH:((nm.drop 34).take 30).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zG:((nm.drop 64).take 13).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:((nm.drop 77).take 16).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zE:(nm.drop 93).all (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jo:((((((((((checkNodeS 46892321472 2734688896 44157632576 iA 32 33 6 fl)&&(chkTr (unpackSw 0x81a8548c888278e6d574970360f2152562d62841901d45035575c45854914c21450123d1451) mN kz ae bh))&&(chkTr (unpackSw pN) kq mN ae cj))&&(cj.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw 0x55a6d40c22483ce86059b71510328940f8a149561b00318930f7a151b5de) 5768576 iC ae ar)&&(chkTr (unpackSw 0x5556db0c32613cf8491e059571b10328940f8a119f2212e4) 7633633728 pM ae dc))&&(dc.all (fun a=>ae.contains a)))&&(checkNodeS pO 6496977024 18590991680 g2 iD 9316576 8 fm)))&&((((chkTr (unpackSw 0x8419f1e02222612a32e43133543963d541745869c) 29444126400 pO ae dd)&&(dd.all (fun a=>ae.contains a)))&&(checkNodeS oz 4276228 1314833 kV 0 0 4 []))&&(chkTr (unpackSw 0x4d0990d310715f1991cf21b25529b2e139a3d441a46051c59c5e269d763823) 184550091 oz INP_ALL cA)))&&((((checkNodeS pP 2197815936 9797894219 iA kc kc 5 fn)&&(checkNodeS pQ 2734688896 44157632619 gP l5 141408 7 fo))&&(chkTr (unpackSw pL) 46892497600 pQ ae de))&&(de.all (fun a=>ae.contains a))))&&(((((((chkTr (unpackSw iO) 79040 lU ae br)&&(chkTr (unpackSw 0x5546ce0c225a3c88604d364d0411d93477df59371910128740d89f60d18d68f20f7522d2) 436314112 iC ae ar))&&(chkTr (unpackSw 0xc53d75516dd24b8633541414535cd7592c78df395) mO ic INP_ALL a7))&&(checkNodeS j5 rY pR gM jN 0x219249649249259658a18e2 10 fp))&&((((aP.all (fun a=>ae.contains a))&&(aP.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0xc53d75516dd26384b0463584d265e1e47cc1414535cd7592df8c731319f395221) n6 ic INP_ALL a7))&&(chkTr (unpackSw 0x1f05f0990cd1071531a01df21a24e29f2d432435339e3d24144584a24e451c5585a26216616de7217a3864) lp oz INP_ALL cA)))&&((((chkTr (unpackSw 0x8508d278d89180f7ce) 688036416 lp INP_ALL cB)&&(checkNodeS j5 rY pR gM lL 0x269a59659659659249249249248e28a1 10 fq))&&(ae.all (fun a=>a==kK||aP.contains a)))&&(chkTr (unpackSw 0x6c785f3cd5532590c174c70b689648) 42530245056 ko ae cv)))&&((((cv.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x5436db0d52613cf8494c21e059571b10328940f8a148119f5032215c62e4) 7635468736 pP ae df))&&(df.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6e48583de55224c0c67608d445a5ce2c814262179531b48f18900370e89a4145a028810269580f) 40812153216 lp INP_ALL cB))))&&(((((((chkTr (unpackSw 0x8168558d48987937d769c75a71a2152562d72941931d851608414210239044e40e) 7635468288 lp INP_ALL cB)&&(checkNodeS 42540468672 7029655680 35510812992 gP iD 9054304 7 fr))&&(chkTr (unpackSw 0x8638e36896cb74a70c60764824c2cb5575d70c51453d1451) lq kz ac bh))&&(chkTr (unpackSw 0x8c280878e85a89408c0120de11818f25b29549155d3d9) mP lq ae bk))&&((((bk.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0xa10df1640220601236896c774c60a64870b3cd553) md jd INP_ALL bo))&&(chkTr (unpackSw 0xc53d15576dd24b86314144d5d37592c78df) 20724842496 ic INP_ALL a7))&&(chkTr (unpackSw kT) 4981952 iC ae ar)))&&((((chkTr (unpackSw 0x5416c70d32593cd85f4c264858370911529b40f8a15c674c) 119275968 vN INP_ALL fs)&&(chkTr (unpackSw 0x8168558d48937987d768a6c974870760c64b2152562d72981941d308414210100239044e40d30e) 7518028224 pI INP_ALL ft))&&(checkNodeS 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10 fu))&&(chkTr (unpackSw 0x8c282078884e8947da14309a0090cf11505b2c920824d2931d95cf50e48d5505904dc45a39b3193da41b35e69c71a) i3 lq ae bk)))&&((((checkNodeS 16357786560 6492783232 9865003328 gN l5 141474 7 fv)&&(chkTr (unpackSw 0x8c281a78884e89409e00c0d21182de21b19b24f2951da5d251c48f5505904ce45e39931b3db41935a69d61c) 50175934464 lq ae bk))&&(chkTr (unpackSw 0x82085a8d488278e7c869a75670461064a2082d528318f51458649208201138e) ky i1 ae aX))&&(chkTr (unpackSw kT) kQ kv INP_ALL cT))))&&(((((((chkTr (unpackSw 0x8df8a281f1411040814533544163983d731575971c6992d51d4297213256198596) 11998593024 jf INP_ALL bt)&&(checkNodeS i6 nd mQ hJ iD 9054433 8 fw))&&(chkTr (unpackSw 0x8d481a7a08428887ce15809e0140d810c0522d621c1922582981d05d551b49a55e59c4cf45a39930e3d941a75c69d) 238551040 kl ae a1))&&(chkTr (unpackSw 0xc23ce5606da2488545e45a349f521) je je ae aW))&&((((chkTr (unpackSw 0x59641028a71c1048a2) i3 kq ag dg)&&(dg.all (fun a=>ag.contains a)))&&(checkNodeS jJ rZ pS gQ jD 0x8649259628638a38a2 10 fx))&&(az.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x5616e20df2603e38644c966004734b7cc59b72411928c42489e49562101518931b7985036983a18065c6464) pT l6 ac bB)&&(chkTr (unpackSw 0x1418df7592c744d5d3) 7633633280 i1 ac aX))&&(checkNodeS iu r3 r4 gP 0x20820820820820820820 0x209238e4924924924862 9 fy))&&(checkNodeS iu r3 r4 gP hQ 35996715298 9 fz)))&&((((ao.all (fun a=>ac.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma oR:X 46892321472 ae 6:=O (G (G (G jo))) (E oQ J) (by decide +kernel)
lemma tb:X mN ae 7:=U _ (H (G (G jo))) (Z (H (H (I ju))) qe)
lemma tc:X kq ae 7:=U _ (F (G (G jo))) (Z (I (G (G jo))) tb)
lemma uY:X 5768576 ae 4:=U _ (G (H (G jo))) (Z (I (H (G jn))) l9)
lemma qu:X 7633633728 ae 4:=U _ (H (H (G jo))) (Z (F (H (G jo))) oQ)
lemma uZ:X pO ae 8:=O (I (H (G jo))) (E tc (E uY (E (Y 3967 nr) (E qu J)))) (by decide +kernel)
lemma u2:X 29444126400 ae 8:=U _ (G (F (G jo))) (Z (H (F (G jo))) uZ)
lemma td:X oz INP_ALL 4:=O (F (F (G jo))) J (by decide +kernel)
lemma rF:X 184550091 INP_ALL 4:=U _ (I (F (G jo))) (Y 1357 td)
lemma te:X pP ae 5:=O (G (I (G jo))) (E oQ (E (Y 3967 rF) J)) (by decide +kernel)
lemma zq:X pQ ae 7:=O (H (I (G jo))) (E oR (E te (E (Y 3967 rF) J))) (by decide +kernel)
lemma u3:X 46892497600 ae 7:=U _ (F (I (G jo))) (Z (I (I (G jo))) zq)
lemma tf:X 79040 ae 4:=U _ (G (G (H jo))) (Z (F (G (H jp))) r8)
lemma u4:X 436314112 ae 4:=U _ (H (G (H jo))) (Z (I (H (G jn))) l9)
lemma oS:X mO INP_ALL 5:=U _ (F (G (H jo))) (Y 2744 lF)
lemma zB:T j5 aP 10 []:=N (I (G (H jo))) (E (Z (G (H (H jo))) u0) (E (Z (G (H (H jo))) oR) (E (Z (G (H (H jo))) u2) (E (Z (G (H (H jo))) u3) (E (Z (G (H (H jo))) tf) (E (Z (G (H (H jo))) re) (E (Z (G (H (H jo))) u4) (E (Y 3963 nK) (E (Y 3963 nH) (E (Y 3963 nG) (E (Y 3963 nF) (E (Z (G (H (H jo))) oQ) (E (Y 3963 oS) (E (Y 3963 lE) (E (Z (H (H (H jo))) rb) J))))))))))))))) (by decide +kernel)
lemma oT:X n6 INP_ALL 5:=U _ (F (H (H jo))) (Y 2744 lF)
lemma nL:X lp INP_ALL 4:=U _ (I (H (H jo))) (Y 1357 td)
lemma u5:X 688036416 INP_ALL 4:=U _ (G (F (H jo))) (Y 2674 nL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zC:T j5 ae 10 m9:=N (H (F (H jo))) (E u2 (E u3 (E u0 (E oR (E (Y 3967 lE) (E (Y 3967 nG) (E (Y 3967 nF) (E (Y 3967 nH) (E (Y 3967 nK) (E (Y 3967 oS) (E (Y 3967 oT) (E (Y 3967 rs) (E (Y 3967 sT) (E oQ (E (Y 3967 nL) (E (Y 3967 u5) (E re (E tf (E u4 (E (Y 3967 o9) (E (Y 3967 od) J))))))))))))))))))))) (expandR j5 rY pR gM lL 7 (Rq j5 rY fq ae m9 gM lL 0x269a59659659659249249249248e28a1 10) zA (all_first mb (Fn j5 rY pR gM lL 9) 15 zz (all_next mb (Fn j5 rY pR gM lL 9) 15 15 zy (all_next mb (Fn j5 rY pR gM lL 9) 30 15 zx (all_next mb (Fn j5 rY pR gM lL 9) 45 20 zw (all_next mb (Fn j5 rY pR gM lL 9) 65 15 zv (all_next mb (Fn j5 rY pR gM lL 9) 80 19 zu (all_next mb (Fn j5 rY pR gM lL 9) 99 16 zt zr))))))))
lemma zD:T j5 ae 10 []:=B kK (F (F (H jo))) zB zC
lemma vc:X j5 ae 10:=subRefuteFrom_of_rootFree zD
lemma rG:X 42530245056 ae 6:=U _ (I (F (H jo))) (Z (G (I (H jo))) ro)
lemma tg:X 7635468736 ae 5:=U _ (H (I (H jo))) (Z (F (I (H jo))) te)
lemma th:X 40812153216 INP_ALL 4:=U _ (I (I (H jo))) (Y 2674 nL)
lemma pe:X 7635468288 INP_ALL 4:=U _ (G (G (F jo))) (Y 2674 nL)
lemma rI:X 42540468672 ae 7:=O (H (G (F jo))) (E rG (E tg (E (Y 3967 th) (E (Y 3967 pe) J)))) (by decide +kernel)
lemma rH:X lq ac 7:=U _ (F (G (F jo))) (Z (H (H (I ju))) qe)
lemma zL:X mP ae 7:=U _ (I (G (F jo))) (Z (G (H (F jo))) rH)
lemma pf:X md INP_ALL 5:=U _ (H (H (F jo))) (Y 2835 m8)
lemma pg:X 20724842496 INP_ALL 5:=U _ (F (H (F jo))) (Y 2744 lF)
lemma zM:X 4981952 ae 4:=U _ (I (H (F jo))) (Z (I (H (G jn))) l9)
lemma qv:X 119275968 INP_ALL 3:=U _ (G (F (F jo))) (Y 1683 ug)
lemma qw:X 7518028224 INP_ALL 3:=U _ (H (F (F jo))) (Y 3634 o9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd:X 59992968640 ae 10:=O (F (F (F jo))) (E uZ (E rI (E tc (E tb (E zL (E rG (E tg (E (Y 3967 pf) (E (Y 3967 nr) (E (Y 3967 nx) (E (Y 3967 oG) (E (Y 3967 rr) (E (Y 3967 pb) (E (Y 3967 pg) (E (Y 3967 o8) (E qu (E (Y 3967 th) (E (Y 3967 pe) (E uY (E zM (E (Y 3967 qv) (E (Y 3967 qw) (E (Y 3967 nu) (E (Y 3967 nJ) (E (Y 3967 oI) J))))))))))))))))))))))))) (expandR 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 7 (Rt 59992968640 7033849984 fu ae gM 0x20820820820820820820820820820820820820 0x269a69a69659659659249249249248e28a28a1 10) zK (all_first nm (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9) 20 zJ (all_next nm (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9) 20 14 zI (all_next nm (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9) 34 30 zH (all_next nm (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9) 64 13 zG (all_next nm (Fn 59992968640 7033849984 52959118656 gM 0x20820820820820820820820820820820820820 9) 77 16 zF zE))))))
lemma rJ:X i3 ae 7:=U _ (I (F (F jo))) (Z (G (H (F jo))) rH)
lemma pj:X 16357786560 ae 7:=O (G (I (F jo))) (E oQ (E qu (E sS J))) (by decide +kernel)
lemma ti:X 50175934464 ae 7:=U _ (H (I (F jo))) (Z (G (H (F jo))) rH)
lemma u6:X ky ae 4:=U _ (F (I (F jo))) (Z (G (I (H jr))) nn)
lemma ou:X kQ INP_ALL 5:=U _ (I (I (F jo))) (Y 1690 mZ)
lemma ph:X 11998593024 INP_ALL 5:=U _ (G (G (I jo))) (Y 3252 lE)
lemma tj:X i6 ae 8:=O (H (G (I jo))) (E oR (E u6 (E (Y 3967 ou) (E (Y 3967 ph) J)))) (by decide +kernel)
lemma tk:X 238551040 ae 4:=U _ (F (G (I jo))) (Z (F (G (H jn))) ng)
lemma tm:X je ae 4:=U _ (I (G (I jo))) (Z (H (H (G jn))) oC)
lemma u7:X i3 ag 8:=U _ (G (H (I jo))) (Z (H (H (I jo))) sH)
lemma Aa:T jJ az 10 []:=N (F (H (I jo))) (E (Z (I (H (I jo))) rJ) (E (Z (I (H (I jo))) pj) (E (Z (I (H (I jo))) oR) (E (Z (I (H (I jo))) ti) (E (Z (I (H (I jo))) ro) (E (Z (I (H (I jo))) tj) (E (Z (I (H (I jo))) rI) (E (Z (I (H (I jo))) tk) (E (Z (I (H (I jo))) tm) (E (Y 3959 ou) (E (Y 3959 oP) (E (Z (I (G (F jv))) u7) J)))))))))))) (by decide +kernel)
lemma tn:X pT ac 7:=U _ (G (F (I jo))) (Z (I (H (I jr))) sx)
lemma qx:X 7633633280 ac 4:=U _ (H (F (I jo))) (Z (G (I (H jr))) nn)
lemma zP:T iu aD 9 []:=N (F (F (I jo))) (E (Z (I (F (H jw))) np) (E (Z (I (F (H jw))) tn) (E (Z (I (F (H jw))) on) (E (Z (I (F (H jw))) oH) (E (Z (I (F (H jw))) oX) (E (Z (I (F (H jw))) lT) (E (Z (I (F (H jw))) qx) (E (Z (I (F (H jw))) o0) (E (Z (I (F (H jw))) oD) (E (Y 3551 ph) (E (Y 3551 m7) (E (Z (I (F (H jw))) q9) (E (Z (I (G (F ju))) oL) J))))))))))))) (by decide +kernel)
lemma zN:T iu ao 9 oA:=N (I (F (I jo))) (E (Z (G (I (I jo))) np) (E (Z (G (I (I jo))) on) (E (Z (G (I (I jo))) oH) (E (Z (G (I (I jo))) qx) (E (Z (H (F (F js))) rJ) (E (Z (H (F (F js))) pj) J)))))) (by decide +kernel)
abbrev qC:List St:=(Rq jJ rZ fJ ae k0 gQ 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10).flatMap (kidsL jJ gQ 0x820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7:(Rq jJ rZ fJ ae k0 gQ 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10).all (fun s=>!isGoalW rZ s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z6:(qC.take 12).all (Fn jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z5:((qC.drop 12).take 19).all (Fn jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4:(qC.drop 31).all (Fn jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx:((((((((((checkNodeS iu r3 r4 gP ks 0x248e3924924924862 9 fA)&&(checkNodeS jJ rZ pS gQ jD 0x8249259628638a38a2 10 fB))&&(chkTr (unpackSw 0x69a38820208e51482071e40c2861125988a43071813421c26de3c62520cc558864) mR lj INP_ALL cr))&&(chkTr (unpackSw 0x8e21442ca5d645075c) 16106128335 mR INP_ALL dh))&&((((chkTr (unpackSw pU) 16357785615 mB INP_ALL c1)&&(checkNodeS ij lM lN gP ji 596519009 8 fC))&&(chkTr (unpackSw 0xc114285f8e06896c774860a64c70b3cd44e5535d4) n8 jd INP_ALL bo))&&(chkTr (unpackSw 0x8198478df8937817cd6c975971560364f2c72961841d05035445c15814864d210105144d40d) 218104640 jB aq aI)))&&((((checkNodeS ij lM lN gP iD 9312354 8 fD)&&(checkNodeS ij lM lN gP hQ 34938951842 8 fE))&&(checkNodeS ij lM lN gP iD 9312354 8 fF))&&(chkTr (unpackSw pU) 7633633287 j2 INP_ALL cs)))&&((((checkNodeS ij lM lN gP ji 596256930 8 fG)&&(i9.all (fun r=>[hW,ir,hX,ig].contains r)))&&(iL.all (fun r=>[hX,ir,ig].contains r)))&&(chkTr (unpackSw 0x1171580960d501305488b8cc80a8497877c869c390) iu ij INP_ALL fH)))&&(((((((chkTr (unpackSw 0x69a3a020e08850281471a4142a010e58888231f19f01f49f3421d40604e03e22620e25624642e41645e4) r5 oz INP_ALL cA)&&(chkTr (unpackSw 0x8cc80a78784988b7c81580960130d511705439069c) 11814044352 r5 INP_ALL fI))&&(chkTr (unpackSw 0x7947da81a84e8888c261665c68e6d070a7444d651654d5875c13904094431ca20a2c5044084) 11814043648 rV ae di))&&(di.all (fun a=>ac.contains a)))&&((((checkNodeS jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10 fJ)&&(ae.all (fun a=>a==ig||ao.contains a)))&&(k0.all (fun r=>[ig,jS].contains r)))&&(ae.all (fun a=>a==jS||az.contains a))))&&((((checkNodeS gN nf mS g4 iD 9320677 14 fK)&&(chkKill g3 11 14 aP))&&(chkKill ku 11 14 cC))&&(cC.all (fun a=>ai.contains a))))&&((((chkKill ii 12 14 ao)&&(chkTr (unpackSw 0x50248e59a5485e03814193c745f20429c2e2685763161) im im ae dj))&&(dj.all (fun a=>ag.contains a)))&&(chkTr (unpackSw iO) j3 j3 ae bd))))&&(((((((chkTr (unpackSw 0x8c289480884e79a11808c0d201e41638a31c74c6487156896ca609293207513) 32220120990 jE ae a9)&&(chkTr (unpackSw 0x4d25184a459e54c5c634d3a431f4193c74411df2011a029a25f2c26646866217066c17430600a00221220df15f7e17a3864) mT kA af bf))&&(chkTr (unpackSw 0x39e69208c82420651835265e0467e41cc4d845e14c41970d10789f2815933dc0ca) n9 j3 af bd))&&(checkNodeS gR ja iM gL kc 2145 11 fL))&&((((chkTr (unpackSw 0xd0520910ce10f1501991de21d25a29b2dc3503d249f4e45235605a15e265c6de7e2864) jf kX ap aM)&&(chkTr (unpackSw 0xe04d0910d210f15019a1d921d25e29b2dc4994da51b55c59d5de61a69d6de7a0823864) n6 kX ap aM))&&(chkTr (unpackSw 0xd03d25516ce24f84d04e35e4dd1db7d914f44c5cb75b2c98c710940f58971b28388100f30348961b195789395221) n1 ic ap bg))&&(chkTr (unpackSw 0x1522d044d5ce7518cf11129c41959a89b0cf2623df5606db86108d20f38150269980d05f1cd3474cd6597c1007313) mO iU ap b9)))&&((((chkTr (unpackSw 0xd0520910ce10f1501cc20b24c3503d249f4e45235605a15e261f6626a16e4723760823) kE kX ap aM)&&(checkNodeS lr 2734753920 52881929280 gP ji 579479714 9 fM))&&(chkTr (unpackSw 0x2105b0d510f1491a41de25829232335d3d74a24dc620) lr lr an dk))&&(dk.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw iY) mU kC INP_ALL ce)&&(chkTr (unpackSw 0x4dd50548b5915515e335b3833094033c54611d92012812412df65e68661f7216e37640640a401f1060e11607e3864) n9 kg an bF))&&(chkTr (unpackSw 0x7a38630050c518b24b4975573113d161d6dd) mV mR INP_ALL dh))&&(chkTr (unpackSw 0xd73c55516dd26384b0543541e01534415cd7592df8c711540358f71b2a188900330f49561b1a178908f395221) j3 it an dl))))&&(((((((dl.all (fun a=>ad.contains a))&&(checkNodeS gR ja iM gL nc 0x8a29249628a1 11 fN))&&(chkTr (unpackSw 0x4db48958f5615c335d30b3e34451da21b19a29d2602c265e6836027056e47460640a10201230e21627e47a2) mT kA ak bf))&&(checkNodeS gR ja iM gL kc 2145 11 fO))&&((((chkTr (unpackSw 0x39a68e08882020251445d75114b8e32c55d741970d10789f2815933190073dc0ca) mW kC INP_ALL ce)&&(chkTr (unpackSw iO) 25082032151 mW INP_ALL dm))&&(chkTr (unpackSw lP) lt h8 INP_ALL ct))&&(chkTr (unpackSw 0xd04e08f0d0111152) 42530404800 lt INP_ALL fP)))&&((((chkTr (unpackSw pN) 25082032128 h7 INP_ALL bW)&&(chkTr (unpackSw 0x69a38820e08251482071e40c2921065988a43076de3d224c0c655886444c) 41876093376 lj INP_ALL cr))&&(chkTr (unpackSw lQ) nQ jd INP_ALL bo))&&(chkTr (unpackSw k9) vT jl INP_ALL bP)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zO:T iu ac 9 n7:=N (G (G (G jx))) (E np (E tn (E on (E oX (E lT (E qx (E o0 (E oD (E (Y 4063 ph) (E (Y 4063 m7) (E q9 J))))))))))) (by decide +kernel)
lemma zQ:T iu ac 9 oA:=B hX (H (G (I ju))) zN zO
lemma zR:T iu ac 9 []:=B hW (I (G (I ju))) zP zQ
lemma tp:X iu ac 9:=subRefuteFrom_of_rootFree zR
lemma z8:T jJ ao 10 jK:=N (H (G (G jx))) (E (Z (H (F (F js))) rJ) (E (Z (H (F (F js))) pj) (E (Z (H (F (F js))) oR) (E (Z (H (F (F js))) ti) (E (Z (H (F (F js))) ro) (E (Z (H (F (F js))) tj) (E (Z (H (F (F js))) rI) (E (Z (H (F (F js))) tk) (E (Z (H (F (F js))) tm) (E (Y 3935 ou) (E (Y 3935 oP) (E (Z (G (I (I jo))) tp) J)))))))))))) (by decide +kernel)
lemma qy:X mR INP_ALL 6:=U _ (F (G (G jx))) (Y 1510 oM)
lemma rK:X 16106128335 INP_ALL 6:=U _ (I (G (G jx))) (Y 2531 qy)
lemma rL:X 16357785615 INP_ALL 6:=U _ (G (H (G jx))) (Y 2993 nC)
lemma zY:T ij ac 8 []:=N (H (H (G jx))) (E (Y 4063 rK) (E (Y 4063 rL) (E sl (E on (E qx J))))) (by decide +kernel)
lemma qz:X n8 INP_ALL 5:=U _ (F (H (G jx))) (Y 2835 m8)
lemma u8:X 218104640 aq 4:=U _ (I (H (G jx))) (Z (G (F (H jp))) lT)
lemma zW:T ij aq 8 kh:=N (G (F (G jx))) (E (Y 4031 qz) (E (Y 4031 rK) (E (Y 4031 rL) (E u8 J)))) (by decide +kernel)
lemma zU:T ij ae 8 kN:=N (H (F (G jx))) (E (Y 3967 qz) (E (Y 3967 nE) (E (Y 3967 rK) (E (Y 3967 rL) (E te (E pj J)))))) (by decide +kernel)
lemma zS:T ij ad 8 iL:=N (F (F (G jx))) (E (Y 3583 nE) (E (Y 3583 rK) (E (Y 3583 rL) (E p9 J)))) (by decide +kernel)
lemma qA:X 7633633287 INP_ALL 5:=U _ (I (F (G jx))) (Y 2481 nl)
lemma zT:T ij INP_ALL 8 i9:=N (G (I (G jx))) (E qj (E qA (E qz (E nE (E rF J))))) (by decide +kernel)
lemma zV:T ij INP_ALL 8 iL:=B hW (H (I (F jm))) zS (rootFree_reqMono (H (I (G jx))) zT)
lemma zX:T ij INP_ALL 8 kN:=B hX (F (F (H jt))) zU (rootFree_reqMono (F (I (G jx))) zV)
lemma zZ:T ij INP_ALL 8 kh:=B ir (H (I (H jt))) zW zX
lemma z3:T ij INP_ALL 8 []:=B ig (H (F (F jm))) zY zZ
lemma u9:X ij INP_ALL 8:=subRefuteFrom_of_rootFree z3
lemma ov:X iu INP_ALL 8:=U _ (I (I (G jx))) (Y 1011 u9)
lemma qB:X r5 INP_ALL 4:=U _ (G (G (H jx))) (Y 1357 td)
lemma tq:X 11814044352 INP_ALL 4:=U _ (H (G (H jx))) (Y 483 qB)
lemma va:X 11814043648 ae 4:=U _ (F (G (H jx))) (Z (I (G (H jx))) o0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9:T jJ ae 10 k0:=N (G (H (H jx))) (E tj (E (Y 3967 ov) (E rI (E rJ (E pj (E ti (E (Y 3967 rm) (E (Y 3967 qm) (E oR (E rG (E tg (E (Y 3967 o7) (E (Y 3967 pf) (E (Y 3967 q1) (E (Y 3967 oP) (E (Y 3967 lF) (E (Y 3967 m7) (E (Y 3967 ou) (E (Y 3967 ph) (E sS (E (Y 3967 o8) (E oQ (E qu (E (Y 3967 nL) (E (Y 3967 th) (E (Y 3967 pe) (E (Y 3967 tq) (E tm (E u6 (E tk (E va (E (Y 3967 qv) (E (Y 3967 qw) (E (Y 3967 nu) (E (Y 3967 nJ) (E (Y 3967 om) J)))))))))))))))))))))))))))))))))))) (expandR jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 7 (Rq jJ rZ fJ ae k0 gQ 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a59659659659659659649249249249248e38e38a28a2861 10) z7 (all_first qC (Fn jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 9) 12 z6 (all_next qC (Fn jJ rZ pS gQ 0x820820820820820820820820820820820820820820820820820820 9) 12 19 z5 z4)))
lemma Ab:T jJ ae 10 jK:=B ig (H (H (H jx))) z8 (rootFree_reqMono (F (H (H jx))) z9)
lemma Ac:T jJ ae 10 []:=B jS (I (H (H jx))) Aa Ab
lemma ve:X jJ ae 10:=subRefuteFrom_of_rootFree Ac
lemma Fj:T gN aS 14 iS:=N (G (F (H jx))) (E (Z (F (G (G jt))) vb) (E (Z (F (G (G jt))) vc) (E (Z (F (G (G jt))) vd) (E (Z (F (G (G jt))) ve) J)))) (by decide +kernel)
lemma Fk:T gN aP 14 [63,m0,jS,h9,ig,ir,iE,hW,hU,hQ]:=killP (H (F (H jx))) (Z (H (H (H jo))) rE)
lemma Fl:T gN cC 14 [m0,kK,jS,h9,ig,ir,iE,hW,hU,hQ]:=killP (F (F (H jx))) (Z (I (F (H jx))) t9)
lemma Fm:T gN ao 14 [63,m0,kK,jS,h9,ir,iE,hW,hU,hQ]:=killP (G (I (H jx))) (Z (G (I (I jo))) pd)
lemma vl:X im ae 9:=U _ (H (I (H jx))) (Z (F (I (H jx))) sK)
lemma vh:X j3 ae 9:=U _ (I (I (H jx))) (Z (I (G (H jt))) qg)
lemma A4:X 32220120990 ae 9:=U _ (G (G (F jx))) (Z (H (I (G js))) qa)
lemma vf:X mT af 9:=U _ (H (G (F jx))) (Z (H (H (H jt))) ri)
lemma Ad:X n9 af 9:=U _ (F (G (F jx))) (Z (I (G (H jt))) qg)
lemma AZ:T gR af 11 []:=N (I (G (F jx))) (E vf (E Ad J)) (by decide +kernel)
lemma Ae:X jf ap 6:=U _ (G (H (F jx))) (Z (F (H (G jm))) qc)
lemma Af:X n6 ap 6:=U _ (H (H (F jx))) (Z (F (H (G jm))) qc)
lemma Ag:X n1 ap 6:=U _ (F (H (F jx))) (Z (H (H (F ju))) oJ)
lemma Ah:X mO ap 6:=U _ (I (H (F jx))) (Z (H (F (I jm))) rg)
lemma Ai:X kE ap 6:=U _ (G (F (F jx))) (Z (F (H (G jm))) qc)
lemma vg:X lr ap 9:=O (H (F (F jx))) (E Ae (E Af (E Ag (E Ah (E Ai J))))) (by decide +kernel)
lemma Aj:X lr an 9:=U _ (F (F (F jx))) (Z (I (F (F jx))) vg)
lemma qD:X mU INP_ALL 8:=U _ (G (I (F jx))) (Y 3509 nI)
lemma Ak:X n9 an 8:=U _ (H (I (F jx))) (Z (H (I (F jt))) sO)
lemma qE:X mV INP_ALL 6:=U _ (F (I (F jx))) (Y 2531 qy)
lemma Al:X j3 an 8:=U _ (I (I (F jx))) (Z (G (G (I jx))) sQ)
lemma AX:T gR an 11 iK:=N (H (G (I jx))) (E Aj (E (Y 3071 qD) (E Ak (E (Y 3071 nv) (E (Y 3071 oN) (E (Y 3071 qE) (E (Y 3071 nI) (E Al J)))))))) (by decide +kernel)
lemma Am:X mT ak 9:=U _ (F (G (I jx))) (Z (H (H (H jt))) ri)
lemma AV:T gR ak 11 iw:=N (I (G (I jx))) (E Am (E qg J)) (by decide +kernel)
lemma ow:X mW INP_ALL 8:=U _ (G (H (I jx))) (Y 3509 nI)
lemma rM:X 25082032151 INP_ALL 8:=U _ (H (H (I jx))) (Y 1526 ow)
lemma pk:X lt INP_ALL 8:=U _ (F (H (I jx))) (Y 2995 rp)
lemma qG:X 42530404800 INP_ALL 8:=U _ (I (H (I jx))) (Y 2547 pk)
lemma rN:X 25082032128 INP_ALL 7:=U _ (G (F (I jx))) (Y 3508 nh)
lemma rO:X 41876093376 INP_ALL 6:=U _ (H (F (I jx))) (Y 1510 oM)
lemma vi:X nQ INP_ALL 5:=U _ (F (F (I jx))) (Y 2835 m8)
lemma qF:X vT INP_ALL 5:=U _ (I (F (I jx))) (Y 1429 nv)
abbrev m3:List St:=(Rq gR ja f0 INP_ALL hC gL 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11).flatMap (kidsL gR gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AG:(Rq gR ja f0 INP_ALL hC gL 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11).all (fun s=>!isGoalW ja s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AF:(m3.take 3).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AE:((m3.drop 3).take 10).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AD:((m3.drop 13).take 3).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev ts:List St:=((m3.drop 16).take 1).flatMap (kidsL gR gL 0x820820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ay:((m3.drop 16).take 1).all (fun s=>!isGoalW ja s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ax:(ts.take 17).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Aw:(ts.drop 17).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AC:((m3.drop 16).take 1).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=(expandR gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 7 ((m3.drop 16).take 1) Ay (all_first ts (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 9) 17 Ax Aw))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AB:((m3.drop 17).take 8).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA:((m3.drop 25).take 18).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Az:(m3.drop 43).all (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jy:((((((((((chkTr (unpackSw 0xa15211235a301f49f0604e00e25621645e4) mf vT INP_ALL fQ)&&(chkTr (unpackSw 0x8f0cd15201004e11180f8508d278d7ce8916896c774c60a64870b3cd553) 620910912 jd INP_ALL bo))&&(chkTr (unpackSw 0x39a68e0888022205140607c845e14c8cc41970d10788129f59301f7873dc0ca84a) 117469632 jl INP_ALL bP))&&(chkTr (unpackSw 0x6896ca74c64860770b80984a8cc7c878788b) 216372 jj INP_ALL cI))&&((((checkNodeS gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a69a69a59659659659659659659659659659659249249249248e38e28a28a28a1 11 fR)&&(checkNodeS gR ja iM gL 32 32 11 dn))&&(chkTr (unpackSw qR) mG ic an bg))&&(checkNodeS ll 2724203136 60541109248 hJ ji 597043362 9 fS)))&&((((chkTr (unpackSw 0x39169209080d20e51135d65e05c7d91de4d244b74c14a8c75dd40570a10488129c59031060a01679319c4843d60e2) lt ll aQ dp)&&(dp.all (fun a=>ay.contains a)))&&(checkNodeS mX 7029655684 52948895091 gM 32 32 10 fT))&&(checkNodeS gR ja iM gL 32 32 11 fU)))&&((((chkTr (unpackSw 0x4c25054815835445c63423833014053c444620b69d085823) n8 kt ai a6)&&(checkNodeS mX 7029655684 52948895091 gM iD 9054370 9 fV))&&(checkNodeS gR ja iM gL 0x20820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69659659659659659659659659659659249249249248e38e28a28a28a1 11 fW))&&(ib.all (fun r=>[ir,iE,hU,hX,hQ,ig].contains r))))&&(((((((chkTr (unpackSw 0x405c0960e211014a19c1da21426028e2da31035d3973e345d4964db5615db62065e6e47a2) lm hk aq dq)&&(dq.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8f0d015204e00d111) jC j2 ah dr))&&(dr.all (fun a=>ah.contains a)))&&((((checkNodeS gR ja iM gL hQ 39301830819 11 fX)&&(chkTr (unpackSw 0x6e28633e45602610df75f8c54465c22c314162379d31d49a19b02372188b40358828911b6a080838251421409a6603541c2) mU kD aj cg))&&(checkNodeS gR ja iM gL 32 33 11 fY))&&(checkNodeS gR ja iM gL 32 33 11 fZ)))&&((((checkNodeS gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11 f0)&&(hC.all (fun r=>[kK,iE,hU,ir,hX,hQ,h9,m0,63,ig].contains r)))&&(gW.all (fun r=>[m0,iE,hU,ir,hX,hQ,h9,63,ig].contains r)))&&(gX.all (fun r=>[h9,iE,hU,ir,hX,hQ,63,ig].contains r))))&&((((g5.all (fun r=>[ir,iE,hU,hX,hQ,63,ig].contains r))&&(hG.all (fun r=>[63,iE,hU,hX,hQ,ig].contains r)))&&(g1.all (fun r=>[ig,iE,hU,hX,hQ].contains r)))&&(ik.all (fun r=>[hX,iE,hU,hQ].contains r)))))&&(((((((INP_ALL.all (fun a=>a==hQ||af.contains a))&&(chkTr (unpackSw 0x68964874c70b31060a0047a219c496) 67612438462 gR INP_ALL aB))&&(checkNodeS gN nf mS g4 lZ 9726524212267301 14 f1))&&(chkTr (unpackSw 0x39669c08482220a510354458417313) jh jh aG aH))&&((((chkTr (unpackSw 0x8d47d689381785879514204410108144e35040d38d7566587156936d46172c81ca287207) mP iX ag aJ)&&(chkTr (unpackSw 0x81e7868528987cc0990cd1130472de21b19924f2951db51d5514dd39c35c69a) 56720834560 le af bz))&&(chkTr (unpackSw 0x49831218c61e0067a4) it kA ag bf))&&(checkNodeS hB k3 kI gU iD 9324837 13 f2)))&&((((chkTr (unpackSw 0x460c61cc24c3523d24d855865e6de7e4864) jj jl au aY)&&(chkTr (unpackSw 0x1101520910cf00d04e58f5d251055148d4ce8a282271c69c28a20a) iU jj au aY))&&(aY.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x6c985b3d554f2610c374c8cc45862178930f49519b00370b88b4173956487c8354) pV iU aw bi)))&&((((bi.all (fun a=>au.contains a))&&(chkTr (unpackSw 0x1f6070e26ca0a168916474c06064812370b) 55834791168 jj aw aY))&&(chkTr (unpackSw 0x39669c09080a20452235865e0527cc1c64e445375914d8c72c15df42271c11688429058a30701f7871933ca0e284a256) j0 jC aw ds))&&(ds.all (fun a=>ao.contains a)))))&&(((((((chkTr (unpackSw 0x19f31f49f0441e234a4d065c7d608522338b51169d8170c52573e354b6dd8511062a440c59271e8982e44645e4) 7633661952 j0 ao dt)&&(dt.all (fun a=>aw.contains a)))&&(checkNodeS pW 6494896128 9866883072 g2 hQ 38194530402 9 f3))&&(chkTr (unpackSw 0x7877cc80a8498888cb65e69c71e48d4d251054f58e5d13514121cb28c046084106) lC pW aw du))&&((((du.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0xc63d255e6d824c8640463524d865e1cc7e45de10140d59971328789f51b) ke kQ af bC))&&(checkNodeS 1022365440 543164928 479200512 iA 32 32 7 f4))&&(chkTr (unpackSw 0x81e8528987867cc69c6d075271660464a21024f2d22951831d05165514854d10840cd04d3ce) oa kz af bh)))&&((((checkNodeS hB k3 kI gU hQ 40358529381 13 f5)&&(aw.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x55e6d80c624c3e48524dd6570451cb3637d149861e00618c3127a451b3a15de464) 1022607360 i3 af a2))&&(chkTr (unpackSw 0x910d015200d04f10e80e8508d278d7d188f69d65d20b1cb5174d7) oa nP ap aJ)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma tr:X mf INP_ALL 5:=U _ (G (G (G jy))) (Y 1365 qF)
lemma qH:X 620910912 INP_ALL 5:=U _ (H (G (G jy))) (Y 2835 m8)
lemma rP:X 117469632 INP_ALL 5:=U _ (F (G (G jy))) (Y 1429 nv)
lemma rQ:X 216372 INP_ALL 5:=U _ (I (G (G jy))) (Y 3349 o1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AT:T gR ae 11 jP:=N (G (H (G jy))) (E vh (E (Y 3967 nI) (E (Y 3967 qD) (E (Y 3967 ow) (E (Y 3967 rM) (E (Y 3967 pk) (E (Y 3967 qG) (E (Y 3967 nh) (E (Y 3967 qs) (E (Y 3967 rN) (E (Y 3967 oM) (E (Y 3967 oN) (E (Y 3967 qi) (E rG (E (Y 3967 qy) (E (Y 3967 qE) (E (Y 3967 rO) (E uh (E (Y 3967 pf) (E (Y 3967 vi) (E (Y 3967 o1) (E (Y 3967 tr) (E (Y 3967 lE) (E (Y 3967 og) (E (Y 3967 nv) (E (Y 3967 oj) (E (Y 3967 p6) (E (Y 3967 nl) (E (Y 3967 nG) (E (Y 3967 nK) (E (Y 3967 oO) (E (Y 3967 oS) (E (Y 3967 oT) (E (Y 3967 qz) (E (Y 3967 qF) (E (Y 3967 qA) (E (Y 3967 qH) (E (Y 3967 rP) (E (Y 3967 rQ) (E (Y 3967 o8) (E qu (E (Y 3967 qB) (E uz (E re (E tf (E (Y 3967 od) (E (Y 3967 oB) (E (Y 3967 nu) (E (Y 3967 nJ) (E (Y 3967 q6) (E (Y 3967 o4) (E (Y 3967 qk) J)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma AR:T gR ac 11 ik:=N (H (H (G jy))) (E uH J) (by decide +kernel)
lemma An:X mG an 6:=U _ (F (H (G jy))) (Z (H (H (F ju))) oJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ao:X ll ay 9:=O (I (H (G jy))) (E (Z (G (I (F ju))) uI) (E (Z (G (I (F ju))) An) (E (Y 3039 ql) (E (Y 3039 o9) (E (Y 3039 ny) J))))) (by decide +kernel)
lemma Ap:X lt aQ 9:=U _ (G (F (G jy))) (Z (H (F (G jy))) Ao)
lemma Aq:X mX aQ 10:=O (F (F (G jy))) (E Ap J) (by decide +kernel)
lemma As:T gR aQ 11 g1:=N (I (F (G jy))) (E Aq J) (by decide +kernel)
lemma vj:X n8 ai 6:=U _ (G (I (G jy))) (Z (G (F (G jq))) p5)
lemma Ar:X mX ai 9:=O (H (I (G jy))) (E se (E vj (E (Y 4094 oN) (E (Y 4094 qE) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma At:T gR ai 11 ib:=N (F (I (G jy))) (E Ar (E (Y 4094 nI) (E (Y 4094 qD) (E (Y 4094 ow) (E (Y 4094 rM) (E (Y 4094 pk) (E (Y 4094 qG) (E (Y 4094 nh) (E (Y 4094 qs) (E (Y 4094 rN) (E (Y 4094 oM) (E (Y 4094 oN) (E (Y 4094 qi) (E (Y 4094 qy) (E (Y 4094 qE) (E (Y 4094 rO) (E se (E vj (E (Y 4094 pf) (E (Y 4094 o1) (E (Y 4094 tr) (E (Y 4094 lE) (E (Y 4094 og) (E (Y 4094 nv) (E (Y 4094 oj) (E (Y 4094 q2) (E (Y 4094 p6) (E (Y 4094 nl) (E (Y 4094 nG) (E (Y 4094 nK) (E (Y 4094 oO) (E (Y 4094 oS) (E (Y 4094 oT) (E (Y 4094 qF) (E (Y 4094 qA) (E (Y 4094 qH) (E (Y 4094 rP) (E (Y 4094 rQ) (E (Y 4094 o8) (E (Y 4094 qB) (E qX (E ss (E (Y 4094 od) (E (Y 4094 oB) (E (Y 4094 nu) (E (Y 4094 nJ) (E (Y 4094 q6) (E (Y 4094 o4) (E (Y 4094 qk) J))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma AP:T gR ai 11 g1:=B ir (F (I (F jq))) As (rootFree_reqMono (I (I (G jy))) At)
lemma Au:X lm aq 10:=U _ (G (G (H jy))) (Z (H (G (H jy))) rC)
lemma AN:T gR aq 11 hG:=N (H (H (G jy))) (E Au J) (by decide +kernel)
lemma vk:X jC ah 6:=U _ (F (G (H jy))) (Z (I (G (H jy))) sL)
lemma AL:T gR ah 11 g5:=N (G (H (H jy))) (E (Y 4079 rN) (E (Y 4079 pk) (E (Y 4079 oS) (E sc (E t7 (E vk J)))))) (by decide +kernel)
lemma Av:X mU aj 9:=U _ (H (H (H jy))) (Z (F (I (F jv))) rt)
lemma AJ:T gR aj 11 gX:=N (F (H (H jy))) (E Av J) (by decide +kernel)
lemma AH:T gR ap 11 gW:=N (I (H (H jy))) (E vg J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AI:T gR INP_ALL 11 hC:=N (G (F (H jy))) (E nI (E qD (E ow (E rM (E pk (E qG (E nh (E qs (E rN (E oM (E oN (E qi (E qy (E qE (E rO (E pf (E vi (E o1 (E tr (E lE (E og (E nv (E oj (E q2 (E p6 (E nl (E nG (E nK (E oO (E oS (E oT (E qz (E qF (E qA (E qH (E rP (E rQ (E o8 (E qB (E od (E oB (E nu (E nJ (E q6 (E o4 (E qk J)))))))))))))))))))))))))))))))))))))))))))))) (expandR gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 8 (Rq gR ja f0 INP_ALL hC gL 0x820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e69a59659659659659659659659659659659649249249238e38a28a28a2 11) AG (all_first m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 3 AF (all_next m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 3 10 AE (all_next m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 13 3 AD (all_next m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 16 1 AC (all_next m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 17 8 AB (all_next m3 (Fn gR ja iM gL 0x820820820820820820820820820820820820820820820820820820820820820820820 10) 25 18 AA Az)))))))
lemma AK:T gR INP_ALL 11 gW:=B kK (G (G (F jt))) AH (rootFree_reqMono (H (F (H jy))) AI)
lemma AM:T gR INP_ALL 11 gX:=B m0 (G (H (F jt))) AJ (rootFree_reqMono (F (F (H jy))) AK)
lemma AO:T gR INP_ALL 11 g5:=B h9 (F (I (F jm))) AL (rootFree_reqMono (I (F (H jy))) AM)
lemma AQ:T gR INP_ALL 11 hG:=B ir (H (I (H jt))) AN (rootFree_reqMono (G (I (H jy))) AO)
lemma AS:T gR INP_ALL 11 g1:=B 63 (I (F (F jm))) AP (rootFree_reqMono (H (I (H jy))) AQ)
lemma AU:T gR INP_ALL 11 ik:=B ig (H (F (F jm))) AR (rootFree_reqMono (F (I (H jy))) AS)
lemma AW:T gR INP_ALL 11 jP:=B hX (F (F (H jt))) AT (rootFree_reqMono (I (I (H jy))) AU)
lemma AY:T gR INP_ALL 11 iw:=B iE (G (I (H jt))) AV AW
lemma A0:T gR INP_ALL 11 iK:=B hU (I (I (H jt))) AX AY
lemma A3:T gR INP_ALL 11 []:=B hQ (G (G (F jy))) AZ A0
lemma tu:X gR INP_ALL 11:=subRefuteFrom_of_rootFree A3
lemma tv:X 67612438462 INP_ALL 11:=U _ (H (G (F jy))) (Y 3575 tu)
lemma Fo:T gN ae 14 iG:=N (F (G (F jy))) (E vb (E vl (E vh (E uV (E A4 (E vc (E vd (E ve (E (Y 3967 tv) J))))))))) (by decide +kernel)
lemma A5:X jh aG 7:=U _ (I (G (F jy))) (Z (F (H (G jp))) oc)
lemma A6:X mP ag 8:=U _ (G (H (F jy))) (Z (F (I (H jp))) oe)
lemma vm:X 56720834560 af 8:=U _ (H (H (F jy))) (Z (G (H (F jq))) p7)
lemma A7:X it ag 9:=U _ (F (H (F jy))) (Z (H (H (H jt))) ri)
lemma DF:T hB aG 13 []:=N (I (H (F jy))) (E A5 (E (Z (I (G (H jv))) A6) (E (Z (G (H (H jv))) vm) (E (Z (I (G (H jv))) A7) J)))) (by decide +kernel)
lemma vn:X jj au 7:=U _ (G (F (F jy))) (Z (G (H (G jt))) rh)
lemma vo:X iU au 7:=U _ (H (F (F jy))) (Z (F (F (F jy))) vn)
lemma vq:X pV aw 7:=U _ (I (F (F jy))) (Z (G (I (F jy))) vo)
lemma Ba:X 55834791168 aw 7:=U _ (H (I (F jy))) (Z (F (F (F jy))) vn)
lemma vp:X j0 aw 6:=U _ (F (I (F jy))) (Z (I (I (F jy))) ui)
lemma A8:X 7633661952 ao 6:=U _ (G (G (I jy))) (Z (H (G (I jy))) vp)
lemma A9:X pW ao 9:=O (F (G (I jy))) (E A8 (E (Z (G (I (I jo))) s4) (E (Z (G (I (I jo))) ru) (E (Z (H (F (F js))) va) (E (Z (G (I (I jo))) qx) (E (Y 3935 m7) J)))))) (by decide +kernel)
lemma vr:X lC aw 9:=U _ (I (G (I jy))) (Z (G (H (I jy))) A9)
lemma tw:X ke af 6:=U _ (H (H (I jy))) (Z (G (F (H js))) oK)
lemma Bb:X 1022365440 af 7:=O (F (H (I jy))) (E tw J) (by decide +kernel)
lemma rR:X oa af 7:=U _ (I (H (I jy))) (Z (H (H (I ju))) qe)
lemma DD:T hB aw 13 jK:=N (G (F (I jy))) (E vq (E Ba (E qn (E vr (E (Z (H (F (I jy))) Bb) (E (Z (H (F (I jy))) rR) J)))))) (by decide +kernel)
lemma vs:X 1022607360 af 8:=U _ (F (F (I jy))) (Z (H (F (H jm))) oL)
lemma Bd:X oa ap 8:=U _ (I (F (I jy))) (Z (I (G (H jm))) qV)
abbrev qI:List St:=(Rt j5 rY ga au gM hQ 39268538466 10).flatMap (kidsL j5 gM hQ 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bk:(Rt j5 rY ga au gM hQ 39268538466 10).all (fun s=>!isGoalW rY s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bj:(qI.take 10).all (Fn j5 rY pR gM hQ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi:((qI.drop 10).take 11).all (Fn j5 rY pR gM hQ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bh:(qI.drop 21).all (Fn j5 rY pR gM hQ 9)=true:=by decide +kernel
abbrev ty:List St:=(Rq hB k3 gc au iP gU j7 0xa28a289249a68a5 13).flatMap (kidsL hB gU j7 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bp:(Rq hB k3 gc au iP gU j7 0xa28a289249a68a5 13).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bo:(ty.take 13).all (Fn hB k3 kI gU j7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bn:(ty.drop 13).all (Fn hB k3 kI gU j7 12)=true:=by decide +kernel
abbrev tz:List St:=(Rt p0 6497058944 gj aq gM kJ 2444449945697 10).flatMap (kidsL p0 gM kJ 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BE:(Rt p0 6497058944 gj aq gM kJ 2444449945697 10).all (fun s=>!isGoalW 6497058944 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BD:(tz.take 20).all (Fn p0 6497058944 18591003968 gM kJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BC:(tz.drop 20).all (Fn p0 6497058944 18591003968 gM kJ 9)=true:=by decide +kernel
abbrev nM:List St:=(Rq gS jg gp INP_ALL g8 gL mA 0x9a69a59659659659659628e38e3 11).flatMap (kidsL gS gL mA 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BP:(Rq gS jg gp INP_ALL g8 gL mA 0x9a69a59659659659659628e38e3 11).all (fun s=>!isGoalW jg s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BO:(nM.take 16).all (Fn gS jg i7 gL mA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BN:((nM.drop 16).take 8).all (Fn gS jg i7 gL mA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BM:((nM.drop 24).take 1).all (Fn gS jg i7 gL mA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BL:((nM.drop 25).take 1).all (Fn gS jg i7 gL mA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BK:(nM.drop 26).all (Fn gS jg i7 gL mA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jz:((((((((((chkTr (unpackSw 0x8d07d188e80f85278d1440457566577146956d86132d81d42972152561935d64d7) mx kH ap bH)&&(bH.all (fun a=>ac.contains a)))&&(checkNodeS pX 4850715136 44234441024 g2 32 32 9 f6))&&(chkTr (unpackSw 0x78d7ce80f8508918d2) lC pX ap dv))&&((((dv.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x6de8583d256424c0c679371b89540f5a12891037d4) pV iJ af aV))&&(checkNodeS hB k3 kI gU hQ 41398712612 13 f7))&&(aA.all (fun a=>ap.contains a))))&&((((checkNodeS hB k3 kI gU 32 32 13 f8)&&(chkTr (unpackSw 0x6db8613d554f2490c345861b7a130f495189003417395354) 886259712 iU au bi))&&(chkTr (unpackSw 0x7de89280684c79814c05c1100840ca01635d3903cb31769c6c861420a195516) 939753472 mg af bL))&&(checkNodeS 63250345600 2717977216 60532368384 gP kc 2211 8 f9)))&&((((au.all (fun a=>af.contains a))&&(chkTr (unpackSw 0xda3dd55925e85b04834b4c765e1cc7c914c4455c18c310b58d88f007795089) 687868480 lx ah a8))&&(checkNodeS j5 rY pR gM hQ 39268538466 10 ga))&&(au.all (fun a=>ah.contains a))))&&(((((((chkTr (unpackSw 0x81985c8db89d79a7de69a7592072c71885135d349408114100238d44d30e) j0 kn ah aM)&&(chkTr (unpackSw 0x39069c08480a21652235265e0467cc1d84e444d7591418c72d35df41071c1048962a258a) iX mN af cj))&&(checkNodeS 51254397888 7029656192 44224741696 0xffffffffffffff 32 32 8 gb))&&(chkTr (unpackSw 0x39d21909e51a81c71a41729311859489661c31619f0244a07a23541d60527d02620cc4582e4) mh lU ah br))&&((((chkTr (unpackSw 0x81e85888c7867d26d570960364f2571851d14844d004d) 886046720 jB af aI)&&(chkTr (unpackSw 0xdc3da55e6dd25985b05a4d26511cd7cf15e7572d38d511d28188301978909b) 613564416 je ah aW))&&(checkNodeS hB k3 kI gU j7 0xa28a289249a68a5 13 gc))&&(chkTr (unpackSw 0x7de89880c85278615e05a1140880ce01a35c41638a31c6597136871c72954d3) ob kH af bH)))&&((((chkTr (unpackSw 0x8df82086314708800c0cb10a0495d351455744d38e3d175969a6dd) pY mj ac bQ)&&(chkTr (unpackSw 0x82069a2022442c62851811c351438e) 24702091287 pY ac dw))&&(dw.all (fun a=>ac.contains a)))&&(checkNodeS pZ 6446645380 18255447379 kb iD 9312352 8 ge)))&&((((chkTr (unpackSw 0x81e8588c68927867cc6d574370f6036492152562c42901981d650f5575c55914924d00d214110d04d44d40e) 62159822400 pZ af dx)&&(dx.all (fun a=>ac.contains a)))&&(checkNodeS i6 nd mQ hJ ji 562960547 8 dy))&&(checkNodeS i6 nd mQ hJ iD 9312419 8 gf))))&&(((((((af.all (fun a=>a==h9||au.contains a))&&(af.all (fun a=>a==m0||aw.contains a)))&&(checkNodeS gS jg i7 gL ks 0x249259628a28a2921 11 gg))&&(checkNodeS gS jg i7 gL kc 2146 11 gh))&&((((chkTr (unpackSw 0x405c0960e211014a19c1da21426028e2da31035d3973e345d4a24d952255f5a35dc62065e69c6e47e4822) it iV ae ca)&&(checkNodeS gS jg i7 gL kc 2145 11 gi))&&(chkTr (unpackSw 0x8198538cd8877c16d574f7096432572d11c55d04c408f0d015211100d05244e) 22906490880 iX aq aJ))&&(chkTr (unpackSw 0x4cd5075995415df38841a3c246029b2432e16c5763162) kg kg aq bF)))&&((((checkNodeS p0 6497058944 18591003968 gM kJ 2444449945697 10 gj)&&(chkTr (unpackSw 0x8cc7c888b80a8497870844583544173963d531369c) 29451204288 p0 aq dz))&&(dz.all (fun a=>aq.contains a)))&&(checkNodeS gS jg i7 gL 32 32 11 gk)))&&((((checkNodeS gS jg i7 gL 32 32 11 gl)&&(checkNodeS gS jg i7 gL 32 34 11 gm))&&(checkNodeS gS jg i7 gL 32 33 11 dA))&&(chkTr (unpackSw 0x8d07d689c80a78414e05411a0880d601435841e38c31865768b6171d51954d3) ob jE ad a9))))&&(((((((checkNodeS gS jg i7 gL 32 33 11 gn)&&(checkNodeS gS jg i7 gL 32 34 11 cZ))&&(checkNodeS gS jg i7 gL mA 0x9a69a59659659659659628e38e3 11 gp))&&(g8.all (fun r=>[m0,hU,ir,hX,hW,hQ,h9,kK,jS,ig].contains r)))&&((((gT.all (fun r=>[kK,hU,ir,hX,hW,hQ,h9,jS,ig].contains r))&&(gV.all (fun r=>[hW,hU,ir,hX,hQ,h9,jS,ig].contains r)))&&(gZ.all (fun r=>[jS,hU,ir,hX,hQ,h9,ig].contains r)))&&(g7.all (fun r=>[h9,hU,ir,hX,hQ,ig].contains r))))&&((((hV.all (fun r=>[ig,hU,ir,hX,hQ].contains r))&&(il.all (fun r=>[ir,hU,hX,hQ].contains r)))&&(iI.all (fun r=>[hX,hU,hQ].contains r)))&&(chkTr (unpackSw qP) 1039654720 gY INP_ALL cb)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Be:X mx ap 9:=U _ (G (G (G jz))) (Z (H (G (G jz))) s5)
lemma Bc:X pX ac 9:=O (F (G (G jz))) (E oe J) (by decide +kernel)
lemma Bf:X lC ap 9:=U _ (I (G (G jz))) (Z (G (H (G jz))) Bc)
lemma Bg:X pV af 6:=U _ (H (H (G jz))) (Z (F (F (F jp))) oY)
lemma DB:T hB aA 13 iF:=N (F (H (G jz))) (E (Z (G (H (G jp))) vs) (E (Z (I (H (G jz))) Bd) (E (Z (I (H (G jz))) Be) (E (Z (I (H (G jz))) Bf) (E (Z (G (H (G jp))) rk) (E (Z (G (H (G jp))) Bg) J)))))) (by decide +kernel)
lemma Dz:T hB al 13 k4:=N (G (F (G jz))) (E (Z (H (G (F jn))) pd) J) (by decide +kernel)
lemma Bq:X 886259712 au 7:=U _ (H (F (G jz))) (Z (G (I (F jy))) vo)
lemma tx:X 939753472 af 4:=U _ (F (F (G jz))) (Z (I (G (G jn))) tS)
lemma Bl:X 63250345600 au 8:=O (I (F (G jz))) (E (Z (G (I (G jz))) tx) (E (Y 2031 lE) J)) (by decide +kernel)
lemma Bm:X 687868480 ah 4:=U _ (H (I (G jz))) (Z (F (I (F jr))) nz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Br:X j5 au 10:=O (F (I (G jz))) (E (Z (G (I (G jz))) rR) (E Bl (E (Z (G (I (G jz))) tx) (E (Z (I (I (G jz))) Bm) (E (Y 2031 lE) (E (Y 2031 oT) J)))))) (expandR j5 rY pR gM hQ 7 (Rt j5 rY ga au gM hQ 39268538466 10) Bk (all_first qI (Fn j5 rY pR gM hQ 9) 10 Bj (all_next qI (Fn j5 rY pR gM hQ 9) 10 11 Bi Bh)))
lemma vu:X j0 ah 6:=U _ (G (G (H jz))) (Z (I (G (F js))) np)
lemma vt:X iX af 7:=U _ (H (G (H jz))) (Z (I (G (G jo))) tb)
lemma vv:X 51254397888 af 8:=O (F (G (H jz))) (E vt J) (by decide +kernel)
lemma Bs:X mh ah 4:=U _ (I (G (H jz))) (Z (F (G (H jp))) r8)
lemma vw:X 886046720 af 4:=U _ (G (H (H jz))) (Z (G (F (H jp))) lT)
lemma Bt:X 613564416 ah 4:=U _ (H (H (H jz))) (Z (H (H (G jn))) oC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:T hB au 13 iP:=N (F (H (H jz))) (E Bq (E Br (E (Z (I (I (G jz))) vk) (E (Z (I (I (G jz))) vu) (E (Z (G (I (G jz))) vv) (E (Y 2031 rD) (E (Z (I (I (G jz))) Bs) (E (Z (I (I (G jz))) uc) (E (Z (G (I (G jz))) vw) (E (Z (I (I (G jz))) Bt) J)))))))))) (expandR hB k3 kI gU j7 10 (Rq hB k3 gc au iP gU j7 0xa28a289249a68a5 13) Bp (all_first ty (Fn hB k3 kI gU j7 12) 13 Bo Bn))
lemma vy:X ob af 9:=U _ (I (H (H jz))) (Z (H (G (G jz))) s5)
lemma vx:X pY ac 6:=U _ (G (F (H jz))) (Z (I (I (H jn))) sj)
lemma Bu:X 24702091287 ac 6:=U _ (H (F (H jz))) (Z (F (F (H jz))) vx)
lemma Bv:X pZ ac 8:=O (I (F (H jz))) (E rH (E vx (E Bu (E (Y 4063 qB) J)))) (by decide +kernel)
lemma vz:X 62159822400 af 8:=U _ (G (I (H jz))) (Z (H (I (H jz))) Bv)
lemma By:T i6 aw 8 []:=N (F (I (H jz))) (E (Z (H (F (I jy))) qq) (E (Y 2045 lF) (E (Y 2045 qm) (E (Y 2045 nL) (E vp J))))) (by decide +kernel)
lemma Bw:T i6 au 8 lH:=N (F (I (H jz))) (E (Z (G (I (G jz))) qq) (E (Y 2031 lF) (E (Y 2031 qm) (E (Y 2031 nL) (E (Z (I (I (G jz))) vu) J))))) (by decide +kernel)
lemma Bx:T i6 af 8 j8:=N (I (I (H jz))) (E qq (E (Y 2047 lF) (E (Y 2047 qm) (E (Y 2047 nL) J)))) (by decide +kernel)
lemma Bz:T i6 af 8 lH:=B h9 (G (G (F jz))) Bw Bx
lemma BA:T i6 af 8 []:=B m0 (H (G (F jz))) By Bz
lemma vA:X i6 af 8:=subRefuteFrom_of_rootFree BA
lemma vB:X gS af 11:=O (F (G (F jz))) (E vy (E rg (E (Y 2047 pa) (E sP (E vz (E vA (E (Y 2047 os) (E (Y 2047 lE) (E (Y 2047 pb) (E tW (E (Y 2047 rq) J))))))))))) (by decide +kernel)
lemma B8:T gS af 11 []:=rootFree_of_subRefuteFrom _ vB
lemma B6:T gS an 11 iK:=N (I (G (F jz))) (E uw (E rt J)) (by decide +kernel)
lemma BB:X it ae 9:=U _ (G (H (F jz))) (Z (H (G (H jt))) uA)
lemma B4:T gS ae 11 iw:=N (H (H (F jz))) (E BB (E vl J)) (by decide +kernel)
lemma BF:X 22906490880 aq 8:=U _ (F (H (F jz))) (Z (F (I (H jp))) oe)
lemma BG:X kg aq 8:=U _ (I (H (F jz))) (Z (H (I (F jt))) sO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BH:X p0 aq 10:=O (G (F (F jz))) (E BF (E (Y 4031 ow) (E BG (E (Y 4031 nr) (E (Y 4031 nG) (E (Y 4031 rP) (E (Y 4031 oM) J))))))) (expandR p0 6497058944 18591003968 gM kJ 7 (Rt p0 6497058944 gj aq gM kJ 2444449945697 10) BE (all_first tz (Fn p0 6497058944 18591003968 gM kJ 9) 20 BD BC))
lemma BI:X 29451204288 aq 10:=U _ (H (F (F jz))) (Z (F (F (F jz))) BH)
lemma B2:T gS aq 11 iI:=N (I (F (F jz))) (E BI J) (by decide +kernel)
lemma B0:T gS ac 11 il:=N (G (I (F jz))) (E rC J) (by decide +kernel)
lemma BY:T gS ah 11 hV:=N (H (I (F jz))) (E sp J) (by decide +kernel)
lemma BW:T gS ag 11 g7:=N (F (I (F jz))) (E sK J) (by decide +kernel)
lemma BJ:X ob ad 9:=U _ (I (I (F jz))) (Z (H (I (G js))) qa)
lemma BU:T gS ad 11 gZ:=N (G (G (I jz))) (E BJ J) (by decide +kernel)
lemma BS:T gS ap 11 gV:=N (H (G (I jz))) (E rb J) (by decide +kernel)
lemma BQ:T gS aj 11 gT:=N (F (I (F jz))) (E ur J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BR:T gS INP_ALL 11 g8:=N (F (G (I jz))) (E qd (E ni (E nj (E lO (E os (E nK (E lE (E lF (E oT (E rs (E oS (E pg (E ou (E nH (E qf (E nL (E u5 (E tq J)))))))))))))))))) (expandR gS jg i7 gL mA 8 (Rq gS jg gp INP_ALL g8 gL mA 0x9a69a59659659659659628e38e3 11) BP (all_first nM (Fn gS jg i7 gL mA 10) 16 BO (all_next nM (Fn gS jg i7 gL mA 10) 16 8 BN (all_next nM (Fn gS jg i7 gL mA 10) 24 1 BM (all_next nM (Fn gS jg i7 gL mA 10) 25 1 BL BK)))))
lemma BT:T gS INP_ALL 11 gT:=B m0 (G (H (F jt))) BQ (rootFree_reqMono (I (G (I jz))) BR)
lemma BV:T gS INP_ALL 11 gV:=B kK (G (G (F jt))) BS (rootFree_reqMono (G (H (I jz))) BT)
lemma BX:T gS INP_ALL 11 gZ:=B hW (H (I (F jm))) BU (rootFree_reqMono (H (H (I jz))) BV)
lemma BZ:T gS INP_ALL 11 g7:=B jS (F (G (F jt))) BW (rootFree_reqMono (F (H (I jz))) BX)
lemma B1:T gS INP_ALL 11 hV:=B h9 (F (I (F jm))) BY (rootFree_reqMono (I (H (I jz))) BZ)
lemma B3:T gS INP_ALL 11 il:=B ig (H (F (F jm))) B0 (rootFree_reqMono (G (F (I jz))) B1)
lemma B5:T gS INP_ALL 11 iI:=B ir (H (I (H jt))) B2 (rootFree_reqMono (H (F (I jz))) B3)
lemma B7:T gS INP_ALL 11 iw:=B hX (F (F (H jt))) B4 (rootFree_reqMono (F (F (I jz))) B5)
lemma B9:T gS INP_ALL 11 iK:=B hU (I (I (H jt))) B6 B7
lemma Ca:T gS INP_ALL 11 []:=B hQ (G (G (F jy))) B8 B9
lemma vF:X gS INP_ALL 11:=subRefuteFrom_of_rootFree Ca
lemma vG:X 1039654720 INP_ALL 10:=U _ (I (F (I jz))) (Y 2014 o6)
abbrev nN:List St:=(Rq gO iy gF INP_ALL hE gM j9 0x269a59249249249249249218618a2 10).flatMap (kidsL gO gM j9 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CI:(Rq gO iy gF INP_ALL hE gM j9 0x269a59249249249249249218618a2 10).all (fun s=>!isGoalW iy s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CH:(nN.take 16).all (Fn gO iy ip gM j9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CG:((nN.drop 16).take 4).all (Fn gO iy ip gM j9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CF:((nN.drop 20).take 3).all (Fn gO iy ip gM j9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CE:((nN.drop 23).take 21).all (Fn gO iy ip gM j9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CD:(nN.drop 44).all (Fn gO iy ip gM j9 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:((((((((((checkNodeS gO iy ip gM kc 2145 10 gq)&&(checkNodeS r6 559942144 479462720 vQ 32 32 9 gr))&&(chkTr (unpackSw 0x1420815d451389d8da81985c79b7de44e38d2c8207) 33294124992 r6 aT dB))&&(dB.all (fun a=>aw.contains a)))&&((((checkNodeS gO iy ip gM 32 32 10 gt)&&(chkTr (unpackSw 0x8088498cb88778c7ca6946d575771361865620a2482c72875025435c55814864c408e0cf15110d01205038e3ce45140d) lA h7 aR a3))&&(checkNodeS gO iy ip gM 32 33 10 dC))&&(chkTr (unpackSw 0x80a8498c788b78c7c869c7595045435c15854864c20900cf14d11101204e39044d) lA h7 aE a3)))&&((((chkTr (unpackSw 0x1031440840c20025a15e25245604a34df89b8dc81e85a79d7d971c75969a40f4503903ce30e2892ca20a248188) mr kf aF bG)&&(checkNodeS gO iy ip gM 32 33 10 gu))&&(chkTr (unpackSw 0x8558db8897837cf6836d375970760164d2572c71851d15d34844d014105244d) 31146116928 pv ak bM))&&(bM.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x5486cb0c93c784c6570553537d811b41989e49561b00318930378608f812152) 528222144 n4 aj cc)&&(checkNodeS mY 2149581440 8590458890 65535 32 32 5 gv))&&(chkTr (unpackSw 0x8c381578f84989b7d514109300d0c711904f2cf21418e24829a1d55ce51649059c44d38e3ce41e75969c6da) 16106128320 mY ak ck))&&(ck.all (fun a=>ac.contains a))))&&(((((((chkTr (unpackSw 0x81b8498d588378f7db69e6cc7587066126552152482d428218e1d85145585844900860c21420113923ce44e) 32212256640 mY ak ck)&&(chkTr (unpackSw 0x85b8d58837897cf75670460a6502d32811cd5864d2051) kk kk ak dD))&&(dD.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x85b8c38897957cf6896dd74570b6176512152572c12871931cd5535c44d00c51010523d140d) 22906406208 mm ak bT))&&((((chkTr (unpackSw 0x8d07c489c80a85679615205211e08c0d801044e41a3883d431874864c71b6896d560a289257195553) jY iZ ad bw)&&(chkTr (unpackSw 0x6db8493d554f2610c38cc45878731388b4177c8354) 31632656192 jY ak dE))&&(dE.all (fun a=>ad.contains a)))&&(checkNodeS gO iy ip gM lZ 9163644051265698 10 gw)))&&((((aU.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x30440851891ca20b30f35039149b4dc51d55a5995de61d69d7a17e2823) l7 6817408 aj dF))&&(dF.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x80a84c8c988b7877c868c6c974a70b6076485165580840c63903d2) mu i1 aj aX)))&&((((checkNodeS gO iy ip gM nc 0x9249659618a2 10 gx)&&(aj.all (fun a=>a==iE||aU.contains a)))&&(h5.all (fun r=>[hW,hU,ir,hX,jS].contains r)))&&(aj.all (fun a=>a==ir||aE.contains a)))))&&(((((((iq.all (fun r=>[ir,hU,hX,jS].contains r))&&(chkTr (unpackSw 0x81985c8db89d79e7da69e7592072c75135d308114138d44d) lu i2 ah dG))&&(dG.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x81985c8de89d79b7da20751308138d) iu iu ah dH))&&((((dH.all (fun a=>ac.contains a))&&(checkNodeS gO iy ip gM kc kc 10 gy))&&(checkNodeS gO iy ip gM kc kc 10 gz))&&(chkTr (unpackSw 0x5576dd0c524b3d1863) kq i3 an a2)))&&((((checkNodeS gO iy ip gM 32 33 10 cV)&&(checkNodeS gO iy ip gM 32 33 10 gA))&&(chkTr (unpackSw kS) lu mW INP_ALL dm))&&(chkTr (unpackSw 0x6e266072349562100318930f79b764) i2 lu INP_ALL gB)))&&((((chkTr (unpackSw 0x6df8473d354d2590c17648cc45862178931548f19b00372388b4173956607c8354) nY iJ aq aV)&&(chkTr (unpackSw 0x5536c70c12593cd85f64870b68974c) iC iC aq ar))&&(checkNodeS gO iy ip gM 0x20820820820820820820820820820820820820820 0x269a69a59659649249249249249248e38e28a1861 10 gC))&&(checkNodeS gO iy ip gM 0x820820820820820820820820820820 0x8269a59249249249249249218618a2 10 gD))))&&(((((((checkNodeS gO iy ip gM iD 9054370 10 gE)&&(checkNodeS gO iy ip gM j9 0x269a59249249249249249218618a2 10 gF))&&(hE.all (fun r=>[hX,iE,hU,ir,hW,h9,m0,jS,ig].contains r)))&&(g6.all (fun r=>[ir,hU,hW,h9,m0,jS,ig].contains r)))&&((((hH.all (fun r=>[hW,hU,h9,m0,jS,ig].contains r))&&(iB.all (fun r=>[ig,h9,m0,jS].contains r)))&&(chkTr (unpackSw 0x54f6db0d52613c38494ce04e1e05911112a348d00d19f50308f5d21522e4) 33806219200 gO INP_ALL gG))&&(chkTr (unpackSw 0x5616d50c324f3db8494e36570451d135d7cb58b7232a342348962100319b31578f50f68920f3a15e47642d2464) 33814343680 gY INP_ALL cb)))&&((((chkTr (unpackSw 0x6c78533cd55f2590c174c8d870989540f5a129b1036487d4) 903306560 mD af cd)&&(chkTr (unpackSw 0x4d85983524121cc28c65e71e0461067e48a4) lC lB INP_ALL b8))&&(chkTr (unpackSw 0x80c7868528987de0870cd11305924f2951db5514dd35c) 55848422656 le af bz))&&(chkTr (unpackSw 0x8f0d215000d04e11180f8508d278d7ce8916956d875661365471724c3d2) 11717376 jd INP_ALL bo)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma CZ:T gO ag 10 []:=N (G (G (G jA))) (E sH (E u7 J)) (by decide +kernel)
lemma vC:X r6 aw 9:=O (H (G (G jA))) (E qn J) (by decide +kernel)
lemma Cb:X 33294124992 aT 9:=U _ (F (G (G jA))) (Z (I (G (G jA))) vC)
lemma Cw:T gO aT 10 jK:=N (G (H (G jA))) (E Cb J) (by decide +kernel)
lemma Cc:X lA aR 8:=U _ (H (H (G jA))) (Z (F (I (G jv))) qp)
lemma Cu:T gO aR 10 k6:=N (F (H (G jA))) (E Cc J) (by decide +kernel)
lemma Cd:X lA aE 8:=U _ (I (H (G jA))) (Z (F (I (G jv))) qp)
lemma Cs:T gO aE 10 j6:=N (F (H (G jA))) (E Cd J) (by decide +kernel)
lemma Ce:X mr aF 8:=U _ (G (F (G jA))) (Z (G (H (G jv))) qn)
lemma Cq:T gO aF 10 iq:=N (H (F (G jA))) (E Ce J) (by decide +kernel)
lemma Cg:X 31146116928 ak 7:=U _ (F (F (G jA))) (Z (I (F (G jA))) q7)
lemma Ch:X 528222144 aj 8:=U _ (G (I (G jA))) (Z (H (F (F jt))) uB)
lemma vD:X mY ac 5:=O (H (I (G jA))) (E oH J) (by decide +kernel)
lemma Ci:X 16106128320 ak 5:=U _ (F (I (G jA))) (Z (I (I (G jA))) vD)
lemma Cj:X 32212256640 ak 5:=U _ (G (G (H jA))) (Z (I (I (G jA))) vD)
lemma Ck:X kk ak 5:=U _ (H (G (H jA))) (Z (F (G (H jA))) sl)
lemma Cl:X 22906406208 ak 6:=U _ (I (G (H jA))) (Z (G (H (I jn))) tZ)
lemma Cf:X jY ad 9:=U _ (G (H (H jA))) (Z (G (I (I jn))) t4)
lemma vE:X 31632656192 ak 9:=U _ (H (H (H jA))) (Z (F (H (H jA))) Cf)
lemma Co:T gO aU 10 h5:=N (I (H (H jA))) (E (Y 3837 m6) (E (Z (G (F (H jA))) Cg) (E (Z (H (G (F jw))) Ch) (E (Y 3837 ov) (E (Z (G (F (H jA))) Ci) (E (Z (G (F (H jA))) Cj) (E (Z (G (F (H jA))) Ck) (E (Z (G (F (H jA))) Cl) (E (Z (G (F (H jA))) vE) J))))))))) (by decide +kernel)
lemma Cm:X l7 aj 4:=U _ (H (F (H jA))) (Z (F (F (H jA))) sI)
lemma Cn:X mu aj 4:=U _ (I (F (H jA))) (Z (G (I (H jr))) nn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cp:T gO aj 10 jX:=N (G (I (H jA))) (E (Y 4093 ni) (E (Y 4093 m6) (E (Y 4093 ov) (E sI (E Cm (E Cn (E (Y 4093 nA) (E (Y 4093 pc) J)))))))) (by decide +kernel)
lemma Cr:T gO aj 10 h5:=B iE (H (I (H jA))) Co Cp
lemma Ct:T gO aj 10 iq:=B hW (H (I (G jt))) Cq (rootFree_reqMono (F (I (H jA))) Cr)
lemma Cv:T gO aj 10 j6:=B ir (I (I (H jA))) Cs (rootFree_reqMono (G (G (F jA))) Ct)
lemma Cx:T gO aj 10 k6:=B hU (I (I (G jt))) Cu Cv
lemma CX:T gO aj 10 jK:=B hX (I (F (G jt))) Cw Cx
lemma Cy:X lu ah 9:=U _ (H (G (F jA))) (Z (F (G (F jA))) rA)
lemma Cz:X iu ah 9:=U _ (I (G (F jA))) (Z (G (H (F jA))) tp)
lemma CV:T gO ah 10 iF:=N (H (H (F jA))) (E Cy (E Cz J)) (by decide +kernel)
lemma CT:T gO ac 10 ia:=N (F (H (F jA))) (E tp (E rA J)) (by decide +kernel)
lemma CA:X kq an 8:=U _ (I (H (F jA))) (Z (H (F (H jm))) oL)
lemma CR:T gO an 10 iB:=N (G (F (F jA))) (E CA J) (by decide +kernel)
lemma CP:T gO ad 10 iQ:=N (H (F (F jA))) (E oL J) (by decide +kernel)
lemma pl:X lu INP_ALL 8:=U _ (F (F (F jA))) (Y 1526 ow)
lemma qJ:X i2 INP_ALL 8:=U _ (I (F (F jA))) (Y 1786 pl)
lemma CB:X nY aq 6:=U _ (G (I (F jA))) (Z (F (F (F jp))) oY)
lemma CC:X iC aq 4:=U _ (H (I (F jA))) (Z (I (H (G jn))) l9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CN:T gO aq 10 hH:=N (F (I (F jA))) (E (Y 4031 qJ) (E (Y 4031 ov) (E (Y 4031 pl) (E (Y 4031 ni) (E (Y 4031 m6) (E (Y 4031 ub) (E (Y 4031 q8) (E CB (E (Y 4031 nr) (E (Y 4031 mZ) (E (Y 4031 pc) (E (Y 4031 oP) (E (Y 4031 nx) (E (Y 4031 oG) (E (Y 4031 ny) (E (Y 4031 m7) (E (Y 4031 ou) (E (Y 4031 pg) (E (Y 4031 ph) (E (Y 4031 pe) (E (Y 4031 tq) (E CC (E u8 (E (Y 4031 qv) (E (Y 4031 qw) (E (Y 4031 om) (E (Y 4031 oI) J))))))))))))))))))))))))))) (by decide +kernel)
lemma CL:T gO ak 10 g6:=N (I (I (F jA))) (E (Y 3839 ni) (E (Y 3839 m6) (E (Y 3839 pl) (E (Y 3839 qJ) (E (Y 3839 ov) (E (Y 3839 mZ) (E (Y 3839 nr) (E (Y 3839 pg) (E (Y 3839 oG) (E (Y 3839 ou) (E (Y 3839 m7) (E (Y 3839 nA) (E (Y 3839 ny) (E (Y 3839 nx) (E (Y 3839 oP) (E (Y 3839 pc) (E (Y 3839 pe) (E (Y 3839 qv) (E (Y 3839 qw) (E vE J)))))))))))))))))))) (by decide +kernel)
lemma CJ:T gO ae 10 hZ:=N (G (G (I jA))) (E (Y 3967 ni) (E (Y 3967 m6) (E tc (E pj J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CK:T gO INP_ALL 10 hE:=N (H (G (I jA))) (E ni (E m6 (E pl (E qJ (E ov (E mZ (E nr (E pg (E oG (E ou (E m7 (E nA (E ny (E nx (E oP (E pc (E pe (E qv (E qw J))))))))))))))))))) (expandR gO iy ip gM j9 7 (Rq gO iy gF INP_ALL hE gM j9 0x269a59249249249249249218618a2 10) CI (all_first nN (Fn gO iy ip gM j9 9) 16 CH (all_next nN (Fn gO iy ip gM j9 9) 16 4 CG (all_next nN (Fn gO iy ip gM j9 9) 20 3 CF (all_next nN (Fn gO iy ip gM j9 9) 23 21 CE CD)))))
lemma CM:T gO INP_ALL 10 hZ:=B hX (F (F (H jt))) CJ (rootFree_reqMono (F (G (I jA))) CK)
lemma CO:T gO INP_ALL 10 g6:=B iE (G (I (H jt))) CL CM
lemma CQ:T gO INP_ALL 10 hH:=B ir (H (I (H jt))) CN (rootFree_reqMono (I (G (I jA))) CO)
lemma CS:T gO INP_ALL 10 iQ:=B hW (H (I (F jm))) CP (rootFree_reqMono (G (H (I jA))) CQ)
lemma CU:T gO INP_ALL 10 iB:=B hU (I (I (H jt))) CR CS
lemma CW:T gO INP_ALL 10 ia:=B ig (H (F (F jm))) CT (rootFree_reqMono (H (H (I jA))) CU)
lemma CY:T gO INP_ALL 10 iF:=B h9 (F (I (F jm))) CV CW
lemma C0:T gO INP_ALL 10 jK:=B m0 (G (H (F jt))) CX CY
lemma C1:T gO INP_ALL 10 []:=B jS (F (G (F jt))) CZ C0
lemma tA:X gO INP_ALL 10:=subRefuteFrom_of_rootFree C1
lemma vH:X 33806219200 INP_ALL 10:=U _ (F (H (I jA))) (Y 2042 tA)
lemma vI:X 33814343680 INP_ALL 10:=U _ (I (H (I jA))) (Y 2014 o6)
lemma Dt:X 903306560 af 9:=U _ (G (F (I jA))) (Z (H (H (I jt))) rk)
lemma vJ:X lC INP_ALL 8:=U _ (H (F (I jA))) (Y 990 nD)
lemma Du:X 55848422656 af 8:=U _ (F (F (I jA))) (Z (G (H (F jq))) p7)
lemma Dv:X 11717376 INP_ALL 5:=U _ (I (F (I jA))) (Y 2835 m8)
abbrev k7:List St:=(Rq hB k3 gH af kO gU g9 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13).flatMap (kidsL hB gU g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:(Rq hB k3 gH af kO gU g9 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
abbrev tB:List St:=(k7.take 1).flatMap (kidsL hB gU g9 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C4:(k7.take 1).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C3:(tB.take 14).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C2:(tB.drop 14).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:(k7.take 1).all (Fn hB k3 kI gU g9 12)=true:=(expandR hB k3 kI gU g9 9 (k7.take 1) C4 (all_first tB (Fn hB k3 kI gU g9 11) 14 C3 C2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:((k7.drop 1).take 3).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dp:((k7.drop 4).take 1).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Do:((k7.drop 5).take 2).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
abbrev tC:List St:=((k7.drop 7).take 1).flatMap (kidsL hB gU g9 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C7:((k7.drop 7).take 1).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C6:(tC.take 7).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C5:(tC.drop 7).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:((k7.drop 7).take 1).all (Fn hB k3 kI gU g9 12)=true:=(expandR hB k3 kI gU g9 9 ((k7.drop 7).take 1) C7 (all_first tC (Fn hB k3 kI gU g9 11) 7 C6 C5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dm:((k7.drop 8).take 2).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dl:((k7.drop 10).take 2).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dk:((k7.drop 12).take 4).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
abbrev qK:List St:=((k7.drop 16).take 1).flatMap (kidsL hB gU g9 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Db:((k7.drop 16).take 1).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Da:(qK.take 3).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C9:((qK.drop 3).take 8).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C8:(qK.drop 11).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dj:((k7.drop 16).take 1).all (Fn hB k3 kI gU g9 12)=true:=(expandR hB k3 kI gU g9 9 ((k7.drop 16).take 1) Db (all_first qK (Fn hB k3 kI gU g9 11) 3 Da (all_next qK (Fn hB k3 kI gU g9 11) 3 8 C9 C8)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Di:((k7.drop 17).take 1).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
abbrev tD:List St:=((k7.drop 18).take 1).flatMap (kidsL hB gU g9 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma De:((k7.drop 18).take 1).all (fun s=>!isGoalW k3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dd:(tD.take 9).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dc:(tD.drop 9).all (Fn hB k3 kI gU g9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dh:((k7.drop 18).take 1).all (Fn hB k3 kI gU g9 12)=true:=(expandR hB k3 kI gU g9 9 ((k7.drop 18).take 1) De (all_first tD (Fn hB k3 kI gU g9 11) 9 Dd Dc))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dg:((k7.drop 19).take 4).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Df:(k7.drop 23).all (Fn hB k3 kI gU g9 12)=true:=by decide +kernel
abbrev ka:List St:=(Rq gN nf gK INP_ALL ix g4 g9 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14).flatMap (kidsL gN g4 g9 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EJ:(Rq gN nf gK INP_ALL ix g4 g9 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
abbrev qM:List St:=(ka.take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DN:(ka.take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DM:(qM.take 11).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DL:((qM.drop 11).take 8).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DK:(qM.drop 19).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EI:(ka.take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 (ka.take 1) DN (all_first qM (Fn gN nf mS g4 g9 12) 11 DM (all_next qM (Fn gN nf mS g4 g9 12) 11 8 DL DK)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EH:((ka.drop 1).take 2).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EG:((ka.drop 3).take 1).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF:((ka.drop 4).take 3).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EE:((ka.drop 7).take 1).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
abbrev tE:List St:=((ka.drop 8).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DQ:((ka.drop 8).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DP:(tE.take 12).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DO:(tE.drop 12).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ED:((ka.drop 8).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 8).take 1) DQ (all_first tE (Fn gN nf mS g4 g9 12) 12 DP DO))
abbrev qN:List St:=((ka.drop 9).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DU:((ka.drop 9).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DT:(qN.take 10).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DS:((qN.drop 10).take 6).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DR:(qN.drop 16).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EC:((ka.drop 9).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 9).take 1) DU (all_first qN (Fn gN nf mS g4 g9 12) 10 DT (all_next qN (Fn gN nf mS g4 g9 12) 10 6 DS DR)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EB:((ka.drop 10).take 4).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
abbrev oU:List St:=((ka.drop 14).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DZ:((ka.drop 14).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DY:(oU.take 9).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DX:((oU.drop 9).take 7).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DW:((oU.drop 16).take 4).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DV:(oU.drop 20).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EA:((ka.drop 14).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 14).take 1) DZ (all_first oU (Fn gN nf mS g4 g9 12) 9 DY (all_next oU (Fn gN nf mS g4 g9 12) 9 7 DX (all_next oU (Fn gN nf mS g4 g9 12) 16 4 DW DV))))
abbrev qO:List St:=((ka.drop 15).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D3:((ka.drop 15).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D2:(qO.take 9).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D1:((qO.drop 9).take 7).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D0:(qO.drop 16).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ez:((ka.drop 15).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 15).take 1) D3 (all_first qO (Fn gN nf mS g4 g9 12) 9 D2 (all_next qO (Fn gN nf mS g4 g9 12) 9 7 D1 D0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ey:((ka.drop 16).take 1).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ex:((ka.drop 17).take 3).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ew:((ka.drop 20).take 1).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
abbrev tF:List St:=((ka.drop 21).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D6:((ka.drop 21).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D5:(tF.take 9).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D4:(tF.drop 9).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ev:((ka.drop 21).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 21).take 1) D6 (all_first tF (Fn gN nf mS g4 g9 12) 9 D5 D4))
abbrev oV:List St:=((ka.drop 22).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eb:((ka.drop 22).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:(oV.take 5).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D9:((oV.drop 5).take 12).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D8:((oV.drop 17).take 4).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D7:(oV.drop 21).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:((ka.drop 22).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 22).take 1) Eb (all_first oV (Fn gN nf mS g4 g9 12) 5 Ea (all_next oV (Fn gN nf mS g4 g9 12) 5 12 D9 (all_next oV (Fn gN nf mS g4 g9 12) 17 4 D8 D7))))
abbrev tG:List St:=((ka.drop 23).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ee:((ka.drop 23).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:(tG.take 13).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ec:(tG.drop 13).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:((ka.drop 23).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 23).take 1) Ee (all_first tG (Fn gN nf mS g4 g9 12) 13 Ed Ec))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:((ka.drop 24).take 4).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
abbrev tH:List St:=((ka.drop 28).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eh:((ka.drop 28).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eg:(tH.take 13).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ef:(tH.drop 13).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:((ka.drop 28).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 28).take 1) Eh (all_first tH (Fn gN nf mS g4 g9 12) 13 Eg Ef))
abbrev tI:List St:=((ka.drop 29).take 1).flatMap (kidsL gN g4 g9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ek:((ka.drop 29).take 1).all (fun s=>!isGoalW nf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ej:(tI.take 14).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ei:(tI.drop 14).all (Fn gN nf mS g4 g9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:((ka.drop 29).take 1).all (Fn gN nf mS g4 g9 13)=true:=(expandR gN nf mS g4 g9 10 ((ka.drop 29).take 1) Ek (all_first tI (Fn gN nf mS g4 g9 12) 14 Ej Ei))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:((ka.drop 30).take 1).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:((ka.drop 31).take 3).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Em:((ka.drop 34).take 8).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma El:(ka.drop 42).all (Fn gN nf mS g4 g9 13)=true:=by decide +kernel
abbrev FD:List ℕ:=[4023,4029,4015,4027,4030,3999,4031,3575,3581,3567,3579,3582,3551,3583,3831,3837,3823,3835,3838,3807,3839,3063,3069,3055,3067,3070,3039,3071,3959,3965,3951,3963,3966,3935,3967,2039,2045,2031,2043,2046,2015,2047,4087,4093,4079,4091,4094,4063,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kU:((((((((((chkTr (unpackSw 0x6d285e3e455824c0c67648d261179d32349718b00572389168f80f64e7ce) 203840 iC af ar)&&(checkNodeS hB k3 kI gU g9 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13 gH))&&(af.all (fun a=>a==ig||al.contains a)))&&(iP.all (fun r=>[ig,kK,m0,jS].contains r)))&&((((af.all (fun a=>a==kK||aA.contains a))&&(af.all (fun a=>a==jS||aG.contains a)))&&(chkKill hB 13 14 aG))&&(checkNodeS 15978240 6375936 9602304 gN 32 32 8 gI)))&&((((chkTr (unpackSw 0x8c780c78b84988a7c81530980170d51160542cb20718a24b5d751349655744d38d3113d175969961d6dd) mV pT aj dI)&&(dI.all (fun a=>ac.contains a)))&&(checkNodeS gN nf mS g4 j7 0x8269a78a28a4925 14 gJ))&&(aw.all (fun a=>aj.contains a))))&&((((chkKill hB 13 14 au)&&(chkKill hB 13 14 aA))&&(chkKill rT 10 14 bl))&&(chkKill kw 10 14 al)))&&(((((((chkKill hB 13 14 af)&&(chkKill i5 11 14 ag))&&(chkKill i5 11 14 aj))&&(chkKill iT 11 14 ah))&&((((chkKill g3 11 14 ap)&&(chkKill hI 11 14 ai))&&(chkKill ii 12 14 ac))&&(chkTr (unpackSw 0xd83d46d525785305264f1d17cd16444d5d37612e38df12370988701f6030a1) 511305630 gY INP_ALL cb)))&&((((chkTr (unpackSw 0x4d85983463833014023c44451cc28c65e71e0451067e48a4) 766774125 lB INP_ALL b8)&&(chkTr (unpackSw 0x8442447598c144d5d32df1477871818852858032037c21c2) 494260253 kF INP_ALL ci))&&(chkTr (unpackSw 0x6d38413df55924d0c77578c54635dd2d114b78730171488242059a28e1086958033832036547ce3481c2) lh kF INP_ALL ci))&&(chkTr (unpackSw 0x6d88463e454c25e0d27578c54635cb2dd15161d7a331149718b00571488242058829a10e6958033835096487ce3424c8) 57996217782 kF INP_ALL ci)))&&((((checkNodeS gN nf mS g4 g9 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14 gK)&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Dw:X 203840 af 4:=U _ (G (G (G kU))) (Z (I (H (G jn))) l9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dy:T hB af 13 kO:=N (H (G (G kU))) (E (Y 2047 vF) (E (Y 2047 o6) (E (Y 2047 rB) (E (Y 2047 vG) (E (Y 2047 tA) (E (Y 2047 vH) (E (Y 2047 vI) (E Dt (E rk (E (Y 2047 rz) (E vf (E vy (E (Y 2047 s6) (E vA (E (Y 2047 qG) (E (Y 2047 s7) (E (Y 2047 s8) (E (Y 2047 vJ) (E (Y 2047 rD) (E (Y 2047 qJ) (E (Y 2047 qh) (E (Y 2047 nD) (E sP (E (Y 2047 pa) (E (Y 2047 os) (E (Y 2047 ot) (E (Y 2047 ov) (E (Y 2047 ow) (E vz (E (Y 2047 pl) (E vv (E Du (E vm (E vs (E vt (E rR (E (Y 2047 nh) (E (Y 2047 lO) (E (Y 2047 oq) (E (Y 2047 qd) (E (Y 2047 ni) (E (Y 2047 nj) (E (Y 2047 o3) (E (Y 2047 qo) (E (Y 2047 rx) (E (Y 2047 m6) (E (Y 2047 ry) (E (Y 2047 rv) (E (Y 2047 sW) (E (Y 2047 qs) (E tw (E (Y 2047 pb) (E (Y 2047 nK) (E (Y 2047 oj) (E (Y 2047 Dv) (E (Y 2047 qH) (E qW (E vw (E tN (E tT (E Dw (E tx (E qq J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR hB k3 kI gU g9 10 (Rq hB k3 gH af kO gU g9 0x28a28a28a289e79e79e69659659659659659659659659249249249249249249249249249249248e38e38e28a28a28a1 13) Ds (all_first k7 (Fn hB k3 kI gU g9 12) 1 Dr (all_next k7 (Fn hB k3 kI gU g9 12) 1 3 Dq (all_next k7 (Fn hB k3 kI gU g9 12) 4 1 Dp (all_next k7 (Fn hB k3 kI gU g9 12) 5 2 Do (all_next k7 (Fn hB k3 kI gU g9 12) 7 1 Dn (all_next k7 (Fn hB k3 kI gU g9 12) 8 2 Dm (all_next k7 (Fn hB k3 kI gU g9 12) 10 2 Dl (all_next k7 (Fn hB k3 kI gU g9 12) 12 4 Dk (all_next k7 (Fn hB k3 kI gU g9 12) 16 1 Dj (all_next k7 (Fn hB k3 kI gU g9 12) 17 1 Di (all_next k7 (Fn hB k3 kI gU g9 12) 18 1 Dh (all_next k7 (Fn hB k3 kI gU g9 12) 19 4 Dg Df)))))))))))))
lemma DA:T hB af 13 iP:=B h9 (G (G (F jz))) Dx Dy
lemma DC:T hB af 13 k4:=B ig (F (G (G kU))) Dz (rootFree_reqMono (I (G (G kU))) DA)
lemma DE:T hB af 13 iF:=B kK (G (H (G kU))) DB DC
lemma DG:T hB af 13 jK:=B m0 (H (G (F jz))) DD DE
lemma DH:T hB af 13 []:=B jS (H (H (G kU))) DF DG
lemma qL:X hB af 13:=subRefuteFrom_of_rootFree DH
lemma Fp:T gN aG 14 [63,m0,kK,h9,ig,ir,hX,iE,hW,hU]:=killP (F (H (G kU))) (Z (G (H (H jv))) qL)
lemma DI:X 15978240 aw 8:=O (I (H (G kU))) (E vq J) (by decide +kernel)
lemma DJ:X mV aj 7:=U _ (G (F (G kU))) (Z (H (F (G kU))) tn)
lemma Fq:T gN aw 14 iN:=N (F (F (G kU))) (E DI (E vC (E vr (E (Z (H (F (I jy))) vB) (E (Y 2045 tv) (E (Y 2045 tu) (E (Z (H (F (I jy))) tw) (E (Z (H (F (I jy))) rR) (E (Z (I (F (G kU))) DJ) (E (Z (H (F (I jy))) qL) J)))))))))) (by decide +kernel)
lemma Fr:T gN au 14 [63,m0,kK,jS,ig,ir,hX,iE,hW,hU]:=killP (G (I (G kU))) (Z (G (I (G jz))) qL)
lemma Fs:T gN aA 14 [63,m0,jS,h9,ig,ir,hX,iE,hW,hU]:=killP (H (I (G kU))) (Z (G (H (G jp))) qL)
lemma Ft:T gN bl 14 [m0,kK,jS,h9,ig,ir,hX,iE,hW,hU]:=killP (F (I (G kU))) tV
lemma Fu:T gN al 14 [63,m0,kK,jS,h9,ir,hX,iE,hW,hU]:=killP (I (I (G kU))) tU
lemma Fv:T gN af 14 [63,m0,kK,jS,h9,ig,ir,hX,iE,hW,hU]:=killP (G (G (H kU))) qL
lemma Fw:T gN ag 14 [63,m0,kK,h9,ig,ir,hX,iE,hW,hU,hQ]:=killP (H (G (H kU))) uW
lemma Fx:T gN aj 14 [63,kK,jS,h9,ig,ir,hX,iE,hW,hU,hQ]:=killP (F (G (H kU))) qt
lemma Fy:T gN ah 14 [63,m0,kK,jS,ig,ir,hX,iE,hW,hU,hQ]:=killP (I (G (H kU))) oE
lemma Fz:T gN ap 14 [63,m0,jS,h9,ig,ir,hX,iE,hW,hU,hQ]:=killP (G (H (H kU))) rE
lemma FA:T gN ai 14 [m0,kK,jS,h9,ig,ir,hX,iE,hW,hU,hQ]:=killP (H (H (H kU))) q3
lemma FB:T gN ac 14 [63,m0,kK,jS,h9,ir,hX,iE,hW,hU,hQ]:=killP (F (H (H kU))) pd
lemma EK:X 511305630 INP_ALL 10:=U _ (I (H (H kU))) (Y 2014 o6)
lemma EL:X 766774125 INP_ALL 8:=U _ (G (F (H kU))) (Y 990 nD)
lemma EM:X 494260253 INP_ALL 8:=U _ (H (F (H kU))) (Y 3900 ot)
lemma EN:X lh INP_ALL 8:=U _ (F (F (H kU))) (Y 3900 ot)
lemma EO:X 57996217782 INP_ALL 8:=U _ (I (F (H kU))) (Y 3900 ot)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FC:T gN INP_ALL 14 ix:=N (G (I (H kU))) (E tv (E vF (E tu (E rB (E EK (E vG (E tA (E vH (E vI (E o6 (E rz (E pk (E ux (E EL (E rD (E EM (E nD (E rp (E s8 (E EN (E EO (E vJ (E qJ (E qh (E pa (E os (E nI (E sV (E ot (E ov (E qD (E ow (E rM (E qG (E s6 (E s7 (E u9 (E pl (E nh (E nj (E rx (E ry (E o2 (E uN (E ni (E lO (E oq (E qd (E rO (E qH (E pc (E qF (E m8 (E ph (E rQ (E nr (E pb (E pg (E pf (E qA (E oT (E sX (E rF J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR gN nf mS g4 g9 11 (Rq gN nf gK INP_ALL ix g4 g9 0x29a28a28a28a28a28a28a279a69a69a69a69a69659659659659659659659659659659659659659648e38e38e38e28a2 14) EJ (all_first ka (Fn gN nf mS g4 g9 13) 1 EI (all_next ka (Fn gN nf mS g4 g9 13) 1 2 EH (all_next ka (Fn gN nf mS g4 g9 13) 3 1 EG (all_next ka (Fn gN nf mS g4 g9 13) 4 3 EF (all_next ka (Fn gN nf mS g4 g9 13) 7 1 EE (all_next ka (Fn gN nf mS g4 g9 13) 8 1 ED (all_next ka (Fn gN nf mS g4 g9 13) 9 1 EC (all_next ka (Fn gN nf mS g4 g9 13) 10 4 EB (all_next ka (Fn gN nf mS g4 g9 13) 14 1 EA (all_next ka (Fn gN nf mS g4 g9 13) 15 1 Ez (all_next ka (Fn gN nf mS g4 g9 13) 16 1 Ey (all_next ka (Fn gN nf mS g4 g9 13) 17 3 Ex (all_next ka (Fn gN nf mS g4 g9 13) 20 1 Ew (all_next ka (Fn gN nf mS g4 g9 13) 21 1 Ev (all_next ka (Fn gN nf mS g4 g9 13) 22 1 Eu (all_next ka (Fn gN nf mS g4 g9 13) 23 1 Et (all_next ka (Fn gN nf mS g4 g9 13) 24 4 Es (all_next ka (Fn gN nf mS g4 g9 13) 28 1 Er (all_next ka (Fn gN nf mS g4 g9 13) 29 1 Ep (all_next ka (Fn gN nf mS g4 g9 13) 30 1 Eo (all_next ka (Fn gN nf mS g4 g9 13) 31 3 En (all_next ka (Fn gN nf mS g4 g9 13) 34 8 Em El)))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FE:X 68719476735 INP_ALL 14:=coverTop (masks:=FD) (by decide +kernel) (E EP (E EQ (E ER (E ES (E ET (E EU (E EV (E EW (E EX (E EY (E EZ (E E0 (E E1 (E E2 (E E3 (E E4 (E E5 (E E6 (E E7 (E E8 (E E9 (E Fa (E Fb (E Fc (E Fd (E Fe (E Ff (E Fg (E Fh (E Fi (E Fj (E Fk (E Fl (E Fm (E Fo (E Fp (E Fq (E Fr (E Fs (E Ft (E Fu (E Fv (E Fw (E Fx (E Fy (E Fz (E FA (E FB (E FC J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all FE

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
