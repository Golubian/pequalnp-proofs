import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125295__k15_aux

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
def TARGET_FULL : ℕ := 4106408566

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
lemma hGOAL_eq : enc (allCells.map (fun p => (4106408566 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev BA:=301991058
abbrev BB:=171450376
abbrev BC:=647498112
abbrev BD:=234938382
abbrev BE:=0xffffffffffffff
abbrev BF:=647498150
abbrev BG:=374957440
abbrev i5:=0xfffffffffffffffffffffffffffffffffffffff
abbrev i6:=0xfffffffffffffffffffffffff
abbrev i7:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev i8:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev i9:=0x7ffffffffffffffffffffffff
abbrev j2:=63366479552
abbrev j4:=25088061440
abbrev j6:=23628177408
abbrev j7:=34359738367
abbrev j8:=33814343711
abbrev j9:=64440487740
abbrev jG:=28998217755
abbrev jH:=31146116957
abbrev jP:=1090785345
abbrev jQ:=32723437440
abbrev jR:=54774414528
abbrev jT:=62292471424
abbrev jU:=15978300
abbrev jY:=0xfffffffffffffff
abbrev jZ:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ja:=68719476735
abbrev jb:=0x7fffffffffffffff
abbrev jc:=24702185495
abbrev jd:=16510910
abbrev je:=0xffffffffffffffff
abbrev jh:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jj:=17452565520
abbrev jk:=34905131040
abbrev jp:=8726282760
abbrev jq:=2181570690
abbrev jt:=65514495869
abbrev ju:=63366479611
abbrev jv:=50478382063
abbrev jw:=33814218719
abbrev jx:=4363141380
abbrev k5:=7456540
abbrev k8:=61218463296
abbrev k9:=21476745217
abbrev kC:=32220243840
abbrev kD:=14913024
abbrev kE:=63250341888
abbrev kF:=0x2d11e325719d2053643d831e38685479a8027587176546d66166845535010c1
abbrev kG:=65514491965
abbrev kJ:=0x820820820820820
abbrev kK:=11811160779
abbrev kL:=31138633565
abbrev kQ:=3747208
abbrev kR:=26843648025
abbrev kS:=0x1020c114240e3cd44e2882472c88a085f8e05945535d471a6d975a
abbrev kW:=511303710
abbrev kX:=0xc11413cd44d2472c785f8df5535d36d9759
abbrev ke:=2233928386592
abbrev kf:=67645734912
abbrev kg:=31146235741
abbrev kk:=16515072
abbrev ko:=32723437470
abbrev kp:=54774411315
abbrev ks:=26843547225
abbrev ku:=511305630
abbrev kx:=12763702
abbrev lA:=0x1240980de01204c4233973dd46432334b2a121525b2d81971d58a281685c8de79d7db59b51455a49a69a6d9
abbrev lB:=0x75b7036556c968f6214494043563ca38a3222c32851d72452041a38e18817d38418011450580c35d5595555
abbrev lC:=0x20820820820820820
abbrev lD:=0x7fffffffffffff
abbrev lE:=12250030
abbrev lG:=258048
abbrev lH:=10740040320
abbrev lI:=13958644557
abbrev lJ:=15032442894
abbrev lK:=42540625920
abbrev lL:=64613068169
abbrev lM:=25088061463
abbrev lN:=1086509684
abbrev lO:=3229799014
abbrev lP:=3560964694
abbrev lQ:=3233976946
abbrev lR:=545392672
abbrev ld:=749734656
abbrev le:=9150170671482912
abbrev lf:=0xffffffffffffffffffffffff
abbrev lg:=0x820820820820
abbrev lh:=0x1170980d615501305439220c8978158568d87937d451869e
abbrev li:=12763700
abbrev lm:=0xc11413cd44d2a322125f2e21a41e08648df5535d36d9759
abbrev lq:=54526156800
abbrev lr:=64427986185
abbrev lt:=47248583049
abbrev lu:=30253254025
abbrev lv:=60132502665
abbrev lx:=3221225667
abbrev ly:=116508
abbrev lz:=3225440278
abbrev m0:=43620764160
abbrev m1:=36516137088
abbrev m2:=0x40b3893ca44c307348
abbrev m3:=51540470912
abbrev m4:=11814044352
abbrev m5:=60132240512
abbrev m6:=64427724040
abbrev m7:=19332071442
abbrev m8:=42540466215
abbrev m9:=16106189775
abbrev mB:=52626395136
abbrev mC:=0x10a09016201605c40c3923e246431835e20c2e31971dd8247957db5184d969e
abbrev mD:=15032443790
abbrev mE:=22554169365
abbrev mF:=37590141155
abbrev mG:=37590282240
abbrev mH:=37590282275
abbrev mI:=24696156183
abbrev mJ:=53700403200
abbrev mK:=61203521145
abbrev mN:=0x10340938b3ca44c3073488a159571b
abbrev mO:=0x4d665c1e22e426019f2a3221044350
abbrev mP:=15445690
abbrev mR:=0x1020c114240e3cd44e2882472c88948158538d77967d85985d471a6d975a
abbrev mS:=0x75f6247206636e26a12e419f2a31e026222144d40e8df8a05d3594141102
abbrev mT:=0x431c931f3613a03e242346449f4e05215625a35e461f6616a06e2723764
abbrev mU:=0x20820820820820820820820820820
abbrev mV:=0x219628a39659659659628a38e38e5
abbrev mX:=477103872
abbrev mZ:=40358903808
abbrev mg:=25769902104
abbrev mh:=41449684992
abbrev mi:=14909440
abbrev mj:=24702185472
abbrev mk:=0x6837466017056c4642
abbrev ml:=41886314535
abbrev mm:=4106408566
abbrev mq:=114716
abbrev mr:=0x8639220c82451869e
abbrev mu:=8521760
abbrev mv:=7633633728
abbrev mw:=3221237763
abbrev my:=22554083349
abbrev mz:=27924209690
abbrev n6:=2080
abbrev n7:=704645802
abbrev n8:=0x10441c39b3dd45e31935a2962152572d81931d48a2
abbrev n9:=939757056
abbrev nA:=14176748352
abbrev nB:=15267267470
abbrev nC:=50175937454
abbrev nD:=62159822400
abbrev nE:=20406076608
abbrev nF:=40812306432
abbrev nG:=30253326345
abbrev nH:=0x10a09016201605c40946131535b2e31971dd7987de4d9
abbrev nI:=37580966115
abbrev nJ:=20401172499
abbrev nK:=57996435456
abbrev nL:=25082032128
abbrev nM:=28998108864
abbrev nN:=35442266112
abbrev nO:=37590138915
abbrev nP:=3214600
abbrev nQ:=48330365805
abbrev nR:=30068245769
abbrev nS:=54774411264
abbrev nT:=16110121935
abbrev nU:=28998108891
abbrev nV:=0x48451c4e258a5d030639e36440c09905f10721d1e381a
abbrev nW:=0x10d0870d315905f38b3d745d3632552db1e18548da5dc
abbrev nX:=60132502656
abbrev nc:=33286123551
abbrev nd:=33806219200
abbrev ng:=6922266
abbrev nh:=630458688
abbrev ni:=238608398
abbrev nj:=3233943616
abbrev nl:=0x418a31049661c7a2
abbrev nm:=15441978
abbrev nn:=2160230912
abbrev np:=0x20820820820820820820820
abbrev ns:=1048575
abbrev nt:=45097331328
abbrev nu:=31146115101
abbrev nv:=37077649536
abbrev nx:=27924209664
abbrev ny:=44711283264
abbrev nz:=45108169386
abbrev o0:=62292471482
abbrev o1:=64427982857
abbrev o2:=6817434
abbrev o3:=167772810
abbrev o4:=681576960
abbrev o5:=234881934
abbrev o6:=7456512
abbrev o7:=117440967
abbrev o8:=339788310
abbrev o9:=171517320
abbrev oA:=0x7587176546d6613695
abbrev oB:=27924104858
abbrev oC:=0x6d96993cd38d24720785f81f0c1081553513
abbrev oD:=0x59d51b55c5de4994da
abbrev oE:=37590141120
abbrev oF:=133152
abbrev oG:=37581107200
abbrev oH:=31146233885
abbrev oI:=38168168640
abbrev oJ:=0x1170950d61580130542972152562d81931d4
abbrev oK:=25772761097
abbrev oL:=0x6c4601746705683642
abbrev oM:=0x820820820820820820
abbrev oN:=21527076864
abbrev oO:=13844480
abbrev oP:=16106188815
abbrev oQ:=16110120975
abbrev oR:=30064887580
abbrev oS:=60144455168
abbrev oT:=32723558400
abbrev oU:=60129775160
abbrev oV:=30068180233
abbrev oX:=46182173419
abbrev oY:=0x5536d924785f0c13cd
abbrev oZ:=38168309760
abbrev oa:=11537196
abbrev ob:=49932
abbrev oc:=477216768
abbrev od:=0x1c92cb7cf80e8d189285078d4d55d704314565b75d
abbrev oe:=0x11008f0d115200e04d28a1888a27a059649471c61a
abbrev og:=15445632
abbrev oh:=11717420
abbrev oj:=4294967295
abbrev ol:=7341852
abbrev om:=7516221440
abbrev on:=3561017366
abbrev oo:=7454748
abbrev oq:=0x20820820820820820820
abbrev os:=7516221447
abbrev ot:=1077989972
abbrev ov:=3233976896
abbrev ox:=10905191040
abbrev oy:=30236214664
abbrev oz:=15032386446
abbrev p0:=26850201600
abbrev p3:=28353601536
abbrev p4:=23997276160
abbrev p5:=37581107235
abbrev p6:=40812150822
abbrev p7:=23622410262
abbrev p8:=27917393946
abbrev p9:=60144451584
abbrev pB:=4032
abbrev pC:=13581555
abbrev pD:=0x820820820820820820820820820820
abbrev pG:=0x8639220c82459d51e55c5db4994da
abbrev pK:=117440960
abbrev pL:=511182750
abbrev pM:=822284288
abbrev pN:=973319808
abbrev pO:=409042944
abbrev pP:=233016
abbrev pQ:=15032443776
abbrev pR:=23622410240
abbrev pS:=30068516224
abbrev pT:=12884902668
abbrev pU:=45801802410
abbrev pV:=23997186048
abbrev pW:=99864
abbrev pX:=62159818752
abbrev pY:=41886314496
abbrev pZ:=11811205131
abbrev pc:=0x820820820820820820820820820820820
abbrev pf:=2487222806
abbrev pg:=3225456658
abbrev pj:=3560984576
abbrev pk:=102425
abbrev pl:=5452615680
abbrev pm:=7633661959
abbrev pn:=1077936724
abbrev pp:=1086509108
abbrev pt:=0x5536d91e02e425f1a22a32210c13cd
abbrev pu:=5326080
abbrev pv:=2662410
abbrev pw:=12249984
abbrev px:=0x5532a322125f1a22e41e00c13cd6d9
abbrev py:=0x20c8244da51e5db59d55c499086392
abbrev q0:=172074
abbrev q1:=3221245958
abbrev q2:=5368709445
abbrev q3:=5368729605
abbrev q4:=7635468295
abbrev q5:=7518056455
abbrev q6:=7633633287
abbrev q7:=7516221895
abbrev q8:=3233943602
abbrev q9:=1056964608
abbrev qA:=0x20820820820820820820820820
abbrev qF:=5058579
abbrev qG:=5324820
abbrev qT:=6444048384
abbrev qU:=262143
abbrev qV:=2151727616
abbrev qW:=28679
abbrev qX:=6442475526
abbrev qY:=13048896
abbrev qZ:=174762
abbrev qa:=53700198400
abbrev qb:=32212379550
abbrev qc:=22548664341
abbrev qd:=13958697805
abbrev qe:=25087967255
abbrev qf:=11814044363
abbrev qg:=61069299200
abbrev qh:=45108341376
abbrev qi:=20406153235
abbrev qj:=28991031003
abbrev qk:=30072225820
abbrev ql:=44034333248
abbrev qm:=53700403250
abbrev qn:=39738146853
abbrev qo:=0x820820820820820820820820820
abbrev qp:=51540467713
abbrev qq:=44034165312
abbrev qr:=16357786575
abbrev qs:=29444015808
abbrev qt:=16357786560
abbrev qu:=42540468672
abbrev qv:=67628687360
abbrev r5:=436209306
abbrev r6:=939753472
abbrev r7:=822287424
abbrev r8:=58254
abbrev r9:=340869120
abbrev ra:=14380416
abbrev rb:=0x820820820820820820820820
abbrev sP:=5592405
abbrev sQ:=1864135
abbrev sR:=1863687
abbrev sc:=511303680
abbrev sd:=503439390
abbrev se:=339787798
abbrev sf:=171515912
abbrev sg:=29127
abbrev sj:=503441310
abbrev sk:=477218560
abbrev t0:=0x20c82451808639269e
abbrev t1:=0x2c914375b44f5d58e1
abbrev t4:=30236214656
abbrev t5:=50176125824
abbrev t6:=11012778
abbrev t7:=12888048396
abbrev t8:=0x3cd5536d90c185f247
abbrev t9:=38168312000
abbrev tX:=0x2473cd85f6d95530c1
abbrev tY:=2145
abbrev tZ:=32220120960
abbrev uA:=38168309795
abbrev uB:=0x2cb8e35d714545175d
abbrev uC:=64340868859
abbrev uD:=11184810
abbrev uE:=46892494848
abbrev uF:=24702186944
abbrev uG:=57811619840
abbrev uH:=0x2476d90c185f5533cd
abbrev uI:=33286125535
abbrev uJ:=33294251968
abbrev uK:=24702186967
abbrev ua:=22906490880
abbrev ub:=60297388032
abbrev uc:=46182173376
abbrev ud:=30064887552
abbrev ue:=30064885788
abbrev uf:=31138514781
abbrev ug:=30064837897
abbrev uh:=0x6837056c4642601746
abbrev ui:=30072227584
abbrev uj:=0x6546137177586956d6
abbrev uk:=30541987840
abbrev ul:=20719939603
abbrev um:=32715694080
abbrev un:=0x5533cd0c124785f6d9
abbrev uo:=10652160
abbrev up:=15974460
abbrev uq:=0x7467056426c4601683
abbrev ur:=55848419328
abbrev ut:=61069295616
abbrev uu:=65447116800
abbrev uv:=15036113806
abbrev uw:=62292467770
abbrev ux:=0x59810671e28c8a4412
abbrev uy:=45097331370
abbrev uz:=38656548865
abbrev vs:=0x208e1863924924921
abbrev vt:=0xc13cd24785f5536d9
abbrev w1:=7518028224
abbrev w2:=3221279302
abbrev w3:=7518056896
abbrev w4:=3229765670
abbrev wT:=2487222784
abbrev wU:=145635
abbrev wV:=7633633735
abbrev wW:=2952953856
abbrev wX:=1073795668
abbrev wY:=1022607360
abbrev wZ:=7635468743
abbrev y3:=3146508
abbrev y4:=6293016
abbrev y5:=5591061
abbrev y6:=87381
abbrev y7:=5857302
abbrev y8:=7989150
abbrev BH:=[63,pB]
abbrev MH:=[pB,kk]
abbrev a1:=inpA 3039
abbrev a2:=inpA 2392
abbrev a3:=inpA 1188
abbrev a4:=inpA 1542
abbrev a5:=inpA 3063
abbrev a6:=inpA 3807
abbrev a7:=inpA 2045
abbrev a8:=inpA 2705
abbrev a9:=inpA 2840
abbrev aA:=inpA 3067
abbrev aB:=inpA 3581
abbrev aC:=inpA 3935
abbrev aD:=inpA 3070
abbrev aE:=inpA 3837
abbrev aF:=inpA 1796
abbrev aG:=inpA 4030
abbrev aH:=inpA 3999
abbrev aI:=inpA 3838
abbrev aJ:=inpA 3582
abbrev aK:=inpA 3590
abbrev aL:=inpA 610
abbrev aM:=inpA 1798
abbrev aN:=inpA 737
abbrev aO:=inpA 2046
abbrev aP:=inpA 774
abbrev aQ:=inpA 680
abbrev aR:=inpA 3965
abbrev aS:=inpA 2039
abbrev aT:=inpA 4023
abbrev aU:=inpA 3575
abbrev aV:=inpA 3069
abbrev aW:=inpA 2210
abbrev aX:=inpA 1572
abbrev aY:=inpA 3718
abbrev aZ:=inpA 3823
abbrev ac:=inpA 4091
abbrev ad:=inpA 4094
abbrev ae:=inpA 4093
abbrev af:=inpA 4087
abbrev ag:=inpA 3839
abbrev ah:=inpA 3967
abbrev ai:=inpA 4063
abbrev aj:=inpA 2047
abbrev ak:=inpA 3835
abbrev al:=inpA 3583
abbrev an:=inpA 3963
abbrev ao:=inpA 4031
abbrev ap:=inpA 4027
abbrev aq:=inpA 2043
abbrev ar:=inpA 4079
abbrev au:=inpA 3071
abbrev aw:=inpA 3966
abbrev ax:=inpA 3831
abbrev ay:=inpA 3959
abbrev az:=inpA 2031
abbrev b2:=inpA 2565
abbrev b3:=inpA 116
abbrev b4:=inpA 486
abbrev b5:=inpA 169
abbrev b6:=inpA 998
abbrev b7:=inpA 1528
abbrev b8:=[(mE,9)]
abbrev b9:=inpA 746
abbrev bA:=inpA 3551
abbrev bB:=inpA 1508
abbrev bC:=inpA 1769
abbrev bD:=inpA 1830
abbrev bE:=inpA 1677
abbrev bF:=inpA 1605
abbrev bG:=inpA 1637
abbrev bH:=inpA 2842
abbrev bI:=inpA 402
abbrev bJ:=inpA 688
abbrev bK:=inpA 2608
abbrev bL:=inpA 1316
abbrev bM:=inpA 649
abbrev bN:=inpA 1705
abbrev bO:=inpA 198
abbrev bP:=inpA 3140
abbrev bQ:=inpA 1638
abbrev bR:=inpA 2274
abbrev bS:=inpA 101
abbrev bT:=inpA 3124
abbrev bU:=inpA 226
abbrev bV:=inpA 1560
abbrev bW:=inpA 1539
abbrev bX:=inpA 454
abbrev bY:=inpA 2283
abbrev bZ:=inpA 3084
abbrev bd:=inpA 242
abbrev bf:=inpA 1286
abbrev bg:=inpA 1636
abbrev bh:=inpA 452
abbrev bi:=inpA 3579
abbrev bj:=inpA 3592
abbrev bk:=inpA 1898
abbrev bl:=[(k5,9)]
abbrev bn:=inpA 1543
abbrev bo:=inpA 3372
abbrev bp:=inpA 1896
abbrev bq:=inpA 657
abbrev br:=inpA 2584
abbrev bs:=inpA 403
abbrev bt:=inpA 2015
abbrev bu:=inpA 163
abbrev bv:=inpA 3588
abbrev bw:=inpA 801
abbrev bx:=inpA 3721
abbrev bz:=inpA 1547
abbrev c0:=inpA 424
abbrev c1:=inpA 1320
abbrev c2:=[(7989120,7),(pQ,7),(qT,5),(pR,5),(nx,8),(j6,8),(10740080640,5),(27917393920,5),(15032442880,5)]
abbrev c3:=[(jQ,11)]
abbrev c4:=inpA 929
abbrev c5:=[(nx,8),(o6,7),(j6,8),(27924104832,8),(pQ,7)]
abbrev c6:=inpA 945
abbrev c7:=inpA 1977
abbrev c8:=inpA 3238
abbrev c9:=inpA 809
abbrev cA:=inpA 3686
abbrev cB:=inpA 3951
abbrev cC:=inpA 1945
abbrev cD:=inpA 245
abbrev cE:=inpA 754
abbrev cF:=inpA 3302
abbrev cG:=inpA 1772
abbrev cH:=inpA 777
abbrev cI:=inpA 2396
abbrev cJ:=inpA 3814
abbrev cK:=inpA 4029
abbrev cL:=inpA 1818
abbrev cM:=inpA 2424
abbrev cN:=inpA 1550
abbrev cO:=inpA 2247
abbrev cP:=inpA 1359
abbrev cQ:=inpA 3727
abbrev cR:=inpA 463
abbrev cS:=inpA 1635
abbrev cT:=[(jH,10)]
abbrev cU:=[(uD,9)]
abbrev cV:=[(y8,10)]
abbrev cW:=inpA 3055
abbrev cX:=inpA 3567
abbrev cY:=inpA 4015
abbrev cZ:=inpA 3252
abbrev ca:=inpA 2726
abbrev cb:=inpA 1675
abbrev cc:=inpA 1834
abbrev cd:=inpA 866
abbrev ce:=inpA 2737
abbrev cf:=inpA 2729
abbrev cg:=inpA 1545
abbrev ch:=inpA 626
abbrev ci:=inpA 3001
abbrev cj:=inpA 3142
abbrev ck:=inpA 2408
abbrev cl:=inpA 1673
abbrev cm:=inpA 1304
abbrev cn:=inpA 675
abbrev co:=inpA 2275
abbrev cp:=inpA 1799
abbrev cq:=inpA 1944
abbrev cr:=inpA 3732
abbrev cs:=inpA 1762
abbrev ct:=inpA 225
abbrev cu:=inpA 2472
abbrev cv:=inpA 1444
abbrev cw:=inpA 1420
abbrev cx:=inpA 3244
abbrev cy:=[(jU,10)]
abbrev cz:=inpA 2521
abbrev d0:=inpA 2420
abbrev d1:=[(mP,10)]
abbrev d2:=inpA 3078
abbrev d3:=inpA 3278
abbrev d4:=inpA 661
abbrev d5:=inpA 740
abbrev d6:=inpA 1948
abbrev d7:=inpA 1933
abbrev d8:=inpA 1930
abbrev d9:=inpA 1514
abbrev dA:=inpA 993
abbrev dB:=inpA 1708
abbrev dC:=inpA 1763
abbrev dD:=inpA 2281
abbrev dE:=inpA 3622
abbrev dF:=inpA 1716
abbrev dG:=inpA 3343
abbrev dH:=[(j9,11)]
abbrev dI:=inpA 871
abbrev dJ:=inpA 379
abbrev dK:=inpA 687
abbrev dL:=inpA 1835
abbrev dM:=inpA 2020
abbrev dN:=inpA 3753
abbrev dO:=inpA 435
abbrev dP:=inpA 1195
abbrev dQ:=[(nS,9)]
abbrev dR:=inpA 3305
abbrev dS:=[(mH,9)]
abbrev dT:=inpA 2831
abbrev dU:=inpA 1960
abbrev dV:=inpA 2793
abbrev dW:=inpA 1765
abbrev dX:=inpA 669
abbrev dY:=inpA 3466
abbrev dZ:=inpA 1182
abbrev da:=inpA 1042
abbrev db:=inpA 796
abbrev dc:=inpA 2445
abbrev dd:=inpA 1816
abbrev de:=inpA 230
abbrev df:=[(nL,9)]
abbrev dg:=inpA 3606
abbrev dh:=inpA 1820
abbrev di:=inpA 935
abbrev dj:=[(p3,8)]
abbrev dk:=inpA 2786
abbrev dl:=inpA 325
abbrev dm:=inpA 2272
abbrev dn:=inpA 233
abbrev dp:=inpA 1380
abbrev dq:=[(oP,9)]
abbrev dr:=inpA 937
abbrev ds:=inpA 3628
abbrev dt:=inpA 3240
abbrev du:=inpA 1959
abbrev dv:=inpA 1895
abbrev dw:=inpA 1943
abbrev dx:=inpA 747
abbrev dy:=inpA 3638
abbrev dz:=inpA 3758
abbrev e0:=[(ua,8),(352407552,5),(r9,5),(qT,5),(21480161280,5),(om,5),(20406153216,6),(391999488,8),(nL,8),(22554169344,6),(mj,9)]
abbrev e1:=[(ua,8),(352407552,5),(r9,5),(qT,5),(21480161280,5),(om,5),(20406153216,6),(391999488,8),(nL,8),(22554169344,6)]
abbrev e2:=[(om,5),(qX,5),(mw,5)]
abbrev e3:=[(mG,7),(nN,5),(oG,5),(36507361314,5),(35433615393,5),(p5,8),(9318435,5),(36516274176,4),(143395,5)]
abbrev e4:=inpA 3342
abbrev e5:=[(ly,6),(ud,4),(ue,5)]
abbrev e6:=[(lI,6),(ks,6),(22548578325,4),(1365,4),(1820,4)]
abbrev e7:=inpA 1891
abbrev e8:=[(mD,8),(p8,6),(ly,6),(oR,7),(pW,4),(27917289114,6),(27917395610,7)]
abbrev e9:=[(ud,4)]
abbrev eA:=[(pX,9),(r6,5),(ny,8),(687868480,5),(r7,7),(n9,7),(553785408,5),(m0,5)]
abbrev eB:=[(57358,5),(15032442880,5),(qX,5)]
abbrev eC:=[(qT,5),(oG,5),(om,5),(40802344960,5),(nF,7)]
abbrev eD:=[(nE,7),(mB,8),(qY,8),(37590284480,9)]
abbrev eE:=[(oH,11)]
abbrev eF:=[(y3,5)]
abbrev eG:=[(57358,5),(167813130,5),(102236166,4)]
abbrev eH:=[(t6,8),(oa,8),(12061568,6),(166440,5),(ob,5),(2622090,5),(2860,5),(r8,7),(pw,8),(qZ,7)]
abbrev eI:=[(kW,11)]
abbrev eJ:=[(mz,9),(kR,6),(11811205120,5),(pZ,7),(qF,7),(p0,6)]
abbrev eK:=[(n9,7)]
abbrev eL:=[(ng,7),(mi,5),(q0,5)]
abbrev eM:=[(qG,5),(ng,7),(oo,7),(sc,8),(pv,5),(mq,5),(57358,5),(pO,5),(402751512,5),(sd,8)]
abbrev eN:=[(oI,8)]
abbrev eO:=[(6123543,9)]
abbrev eP:=[(lJ,7),(6442475904,5),(r8,7),(qX,5)]
abbrev eQ:=[(qF,7),(nJ,6),(qT,5),(21480161280,5),(om,5),(20406153216,6),(798723,5),(qG,5),(qW,5),(86037,5),(y5,7),(j6,8),(qX,5)]
abbrev eR:=[(qF,7),(nJ,6),(qT,5),(21480161280,5),(om,5),(20406153216,6),(798723,5),(qG,5),(qW,5),(86037,5),(y5,7),(mj,9)]
abbrev eS:=[(qF,7),(y5,7),(21480161280,5),(om,5),(20406153216,6),(mw,5),(qG,5),(86037,5),(qW,5)]
abbrev eT:=inpA 2695
abbrev eU:=inpA 3598
abbrev eV:=inpA 455
abbrev eW:=[(lJ,6),(r8,6),(pQ,6),(oz,6)]
abbrev eX:=inpA 499
abbrev eY:=[(45801971712,7),(lq,7)]
abbrev eZ:=[(ua,8),(352407552,5),(r9,5),(qT,5),(21480161280,5),(om,5),(20406153216,6),(391999488,8),(nL,8),(22554169344,6),(p4,9)]
abbrev ea:=inpA 1513
abbrev eb:=inpA 2253
abbrev ec:=[(jT,11)]
abbrev ed:=[(k8,11)]
abbrev ee:=inpA 1976
abbrev ef:=inpA 2703
abbrev eg:=inpA 1897
abbrev eh:=inpA 244
abbrev ei:=[(my,6)]
abbrev ej:=[(o3,5),(2730,4)]
abbrev ek:=[(21480161280,5)]
abbrev el:=[(44711280640,5),(m0,5)]
abbrev em:=[(o5,8),(r5,8),(ol,8),(mX,8)]
abbrev en:=[(pL,11)]
abbrev eo:=[(lH,5),(25776096768,5)]
abbrev ep:=[(m0,5),(o3,5),(42949675560,5),(ox,5),(n7,7),(45097159338,7)]
abbrev er:=[(ol,7),(pT,5),(tZ,7),(y3,5),(oz,7),(oB,9)]
abbrev es:=[(o2,7),(201327372,5),(o5,7),(r5,7),(mX,7),(ol,7)]
abbrev et:=[(32220120990,10),(o5,7),(ol,7),(15267267456,8),(13086229248,5),(pT,5),(201327372,5),(pL,10)]
abbrev eu:=[(mX,8)]
abbrev ev:=[(15267267456,8)]
abbrev ew:=inpA 2488
abbrev ex:=[(tZ,7),(mX,7),(pV,6),(ox,5),(lH,5),(25776096768,5),(13086229248,5),(26172458496,5),(204473088,5),(408946176,5)]
abbrev ey:=[(y3,5),(32220120990,10),(pL,10),(o5,7),(ol,7),(nB,9),(26172458496,5),(jQ,10),(o3,5),(201327372,5),(pT,5),(y4,5),(r5,7),(28353496730,9)]
abbrev ez:=[(44711280640,5),(35987263488,5),(r6,5),(53435633664,7),(pM,5)]
abbrev f0:=inpA 1803
abbrev f1:=[(k5,8),(up,8),(oh,7),(oo,7),(ol,6),(o6,6),(ly,6),(kD,6),(pP,6),(oa,6),(13847808,5),(mq,5),(oO,5),(mi,5),(229432,5),(qG,5),(pW,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev f2:=[(nO,7),(q6,7),(mh,7),(mZ,7)]
abbrev f3:=[(mK,10)]
abbrev f4:=[(k8,10)]
abbrev f5:=inpA 3687
abbrev f6:=[(oc,6)]
abbrev f7:=inpA 3868
abbrev f8:=[(kD,6),(pP,6),(k5,8),(3640,4),(oa,6),(oh,7),(up,7)]
abbrev f9:=[(uk,7),(ur,5),(ut,5),(wY,7)]
abbrev fA:=[(qh,9),(mJ,7),(og,8),(m1,5),(19332145152,5),(nx,8),(27924104832,8)]
abbrev fB:=[(oT,11)]
abbrev fC:=[(7516192775,5),(lx,5),(mw,5),(q3,5),(20805,5),(qW,5),(7516193223,7),(sg,7)]
abbrev fD:=inpA 1404
abbrev fE:=[(3727374,5)]
abbrev fF:=[(jG,10),(kW,10),(jc,10),(j4,10),(oQ,10),(oH,9),(qe,9),(oT,9),(mz,9),(mI,9),(oP,9),(6123543,9),(nL,9),(sc,8),(sd,8),(mE,8),(ua,8),(mj,8),(ul,8),(391999488,8),(qi,8),(28991139867,8),(7635496960,7),(uk,7),(qk,7),(q4,7),(q5,7),(28998107163,7),(my,7),(ng,7),(pZ,7),(qF,7),(oc,7),(lJ,7),(oo,7),(y5,7),(ni,6),(kR,6),(os,6),(qc,6),(p0,6),(p8,6),(20406153216,6),(436314138,6),(22554169344,6),(q6,6),(nJ,6),(pV,6),(22906404864,6),(ue,5),(7518056448,5),(3727374,5),(374956032,5),(sR,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qT,5),(21480161280,5),(pv,5),(10740080640,5),(mq,5)]
abbrev fG:=[(jG,10),(kW,10),(jc,10),(j4,10),(oH,9),(qe,9),(oT,9),(mz,9),(oP,9),(sc,8),(sd,8),(mE,8),(ua,8),(ul,8),(nL,8),(391999488,8),(qi,8),(28991139867,8),(7635496960,7),(uk,7),(qk,7),(q4,7),(q5,7),(28998107163,7),(ng,7),(pZ,7),(qF,7),(oc,7),(lJ,7),(oo,7),(y5,7),(ni,6),(kR,6),(my,6),(os,6),(qc,6),(p0,6),(p8,6),(20406153216,6),(436314138,6),(22554169344,6),(q6,6),(nJ,6),(pV,6),(22906404864,6),(ue,5),(7518056448,5),(3727374,5),(374956032,5),(sR,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qT,5),(21480161280,5),(pv,5),(10740080640,5),(mq,5),(qW,5),(om,5),(mw,5),(11811205120,5)]
abbrev fH:=[(ks,8)]
abbrev fI:=[(lI,7),(ks,7),(nu,7),(ol,7)]
abbrev fJ:=[(lI,8)]
abbrev fK:=[(lI,7),(ks,7),(my,6),(1311045,5),(y3,5),(pT,5),(q2,5),(nu,7),(18253612113,5),(my,7)]
abbrev fL:=[(nu,7),(uf,7),(ks,7),(lI,7),(my,6),(ol,6),(26850100800,6),(pT,5),(y3,5),(q2,5),(1311045,5),(18253612113,5),(22548578325,4),(1365,4),(1820,4)]
abbrev fM:=[(kD,7),(229432,5),(mi,5),(ol,7),(pP,7),(ly,7),(oh,8)]
abbrev fN:=[(jH,10),(14114165,10)]
abbrev fO:=[(qa,4)]
abbrev fP:=[(53700198450,5),(53687296050,5)]
abbrev fQ:=[(uo,5),(nN,5),(35433615393,5),(ql,8),(44023585385,8),(48330181485,10),(oh,7)]
abbrev fR:=[(uo,5),(nN,5),(35433615393,5),(ql,8),(44023585385,8),(48330181485,10)]
abbrev fS:=[(nQ,11)]
abbrev fT:=[(ol,7),(jU,10),(qk,7),(oa,7),(oS,8),(oR,8),(oU,8)]
abbrev fU:=[(o6,7),(qG,5),(ol,6),(pu,5)]
abbrev fV:=[(mE,8),(lI,7),(my,6),(22554169344,6),(20805,5),(ob,5),(q3,5),(k5,8),(sP,8),(ol,6)]
abbrev fW:=[(kg,11)]
abbrev fX:=[(oo,8)]
abbrev fY:=[(mi,5),(229432,5),(oO,5),(oo,7)]
abbrev fZ:=[(pP,7),(kD,7),(up,8),(oh,7)]
abbrev fa:=[(lI,6)]
abbrev fb:=[(kR,6),(ly,6),(lI,6),(ks,6),(qc,6),(y6,6),(31138633536,5),(q2,4),(qd,7),(oR,7),(pW,4),(uf,7),(oR,8)]
abbrev fc:=[(kR,6),(ly,6),(lI,6),(ks,6),(qc,6),(y6,6),(31138633536,5),(q2,4),(qd,7),(oR,7),(pW,4),(uf,7),(lI,7),(20805,5),(q3,5)]
abbrev fd:=[(kR,6),(ly,6),(lI,6),(ks,6),(qc,6),(y6,6),(31138633536,5),(q2,4),(qd,7),(oR,7),(pW,4),(uf,7)]
abbrev fe:=[(o6,7)]
abbrev ff:=[(62277267072,8),(mJ,7)]
abbrev fg:=[(oS,8)]
abbrev fh:=inpA 2458
abbrev fj:=[(kK,6),(11814043659,4),(m4,5)]
abbrev fk:=inpA 1852
abbrev fl:=[(nt,6),(qa,4),(6391296,4),(14683648,4),(mJ,6),(45108338688,6),(kD,6),(oS,7),(og,8)]
abbrev fm:=[(nt,6),(qa,4),(6391296,4),(14683648,4),(mJ,6),(45108338688,6),(kD,6),(oS,7),(qh,9)]
abbrev fn:=[(nt,6),(qa,4),(6391296,4),(14683648,4),(mJ,6),(45108338688,6),(kD,6),(oS,7)]
abbrev fo:=[(qc,7),(nJ,7),(os,6),(p7,5),(qW,5),(mw,5),(q3,5),(7516192775,5),(20401094675,5),(86037,5),(22548578325,4)]
abbrev fp:=[(6389784,4),(pv,5),(mg,5)]
abbrev fq:=inpA 1269
abbrev fr:=inpA 1831
abbrev fs:=inpA 3630
abbrev ft:=inpA 3623
abbrev fu:=inpA 909
abbrev fv:=inpA 461
abbrev fw:=[(os,6),(7518056448,5),(7518027783,5),(sR,5)]
abbrev fx:=[(3727374,5),(BD,5)]
abbrev fy:=inpA 1829
abbrev fz:=[(jG,10),(kW,10),(jc,10),(j4,10),(oQ,10),(oH,9),(qe,9),(oT,9),(mz,9),(mE,9),(oP,9),(pm,9),(nL,9),(sc,8),(sd,8),(ua,8),(q4,8),(ul,8),(391999488,8),(um,8),(qi,8),(28991139867,8),(7635496960,7),(uk,7),(qk,7),(q5,7),(28998107163,7),(ng,7),(pZ,7),(qF,7),(oc,7),(lJ,7),(oo,7),(y5,7),(ni,6),(kR,6),(my,6),(os,6),(qc,6),(p0,6),(p8,6),(20406153216,6),(436314138,6),(22554169344,6),(q6,6),(nJ,6),(pV,6),(22906404864,6),(ue,5),(7518056448,5),(3727374,5),(BD,5),(374956032,5),(sR,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qT,5),(pR,5),(21480161280,5),(pv,5),(10740080640,5)]
abbrev g0:=[(nE,6),(wV,8),(20406076627,8),(16106128335,8),(qj,8),(28998107163,7),(ks,6),(mv,6),(27917289114,6),(q6,6),(pV,6),(nA,6),(22906404864,6),(357827904,6),(mX,6),(o5,6),(o2,6),(26850100800,6),(ol,6),(15267266574,5),(qe,9),(27924103194,5)]
abbrev g1:=[(62292467712,9),(46171077355,10)]
abbrev g2:=[(46182349504,10),(oX,10)]
abbrev g3:=[(oE,7),(nS,8),(m1,5),(mB,7),(19332145152,5),(nE,7),(13581504,8)]
abbrev g4:=[(mP,10),(62277267130,10)]
abbrev g5:=[(nM,9),(jG,10)]
abbrev g6:=[(jR,10)]
abbrev g7:=[(oX,10)]
abbrev g8:=[(pZ,6),(nS,8),(46170901227,8),(28991139867,8),(uy,8),(jT,9),(mK,9),(ks,6),(p0,6),(wU,6),(ng,6),(203889,6),(pP,6),(nJ,6),(20406076627,8),(mP,9),(pC,9),(p5,6),(kp,10)]
abbrev g9:=[(qi,9)]
abbrev gA:=[(nS,8),(mw,5),(qF,7),(200753,5),(798723,5),(20406153216,6),(nJ,6)]
abbrev gB:=[(7518056448,5),(1864128,4),(w1,4)]
abbrev gC:=[(sR,5)]
abbrev gD:=[(lI,7),(sQ,7),(7518028231,7),(uv,9),(m9,10),(w3,7),(q5,8)]
abbrev gE:=[(q5,7),(lI,7),(sQ,7),(7518028231,7),(uv,9),(m9,10)]
abbrev gF:=[(nT,11)]
abbrev gG:=[(uc,9)]
abbrev gH:=[(nz,9)]
abbrev gI:=[(q7,9)]
abbrev gJ:=inpA 485
abbrev gK:=[(q5,7),(mG,6),(qn,6),(sR,5),(os,6),(40812306470,7),(nF,6),(nO,6),(p5,6),(39738298405,7),(qX,5),(nF,7),(143395,5)]
abbrev gL:=[(q5,7),(mG,6),(qn,6),(sR,5),(os,6),(40812306470,7),(nF,6),(nO,6),(p5,6),(39738298405,7),(mH,9)]
abbrev gM:=[(q5,7),(mG,6),(qn,6),(sR,5),(os,6),(40812306470,7),(nF,6),(nO,6),(p5,6),(39738298405,7)]
abbrev gN:=[(BC,4)]
abbrev gO:=inpA 2459
abbrev gP:=inpA 3636
abbrev gQ:=[(ml,9),(mD,8),(mF,8),(uy,8),(16106128335,8),(46170901227,8),(qd,7),(sQ,7),(3728270,7),(oh,7),(qf,7),(ql,7),(7518028231,7),(q5,7),(40812306470,7),(39738298405,7),(nt,6),(pQ,6),(lI,6),(oz,6),(kK,6),(mG,6),(os,6),(p5,6),(nI,6),(wU,6),(qZ,6),(45108338688,6),(pZ,6),(lJ,6),(sg,6),(r8,6),(t6,6),(nF,6),(nO,6),(oa,6),(qn,6),(9701733,6),(qq,6),(10119590,5),(m4,5),(7518056448,5),(11184768,5),(3727374,5),(sR,5),(7518027783,5),(1864128,4),(w1,4),(11814043659,4),(47256174636,4),(2730,4),(36516274176,4),(q2,4)]
abbrev gR:=[(qr,10),(nU,10)]
abbrev gS:=[(jH,10),(31632656192,10)]
abbrev gT:=[(nB,9),(oB,9)]
abbrev gU:=[(lI,7),(q4,8),(qt,9),(119275975,7),(238551950,7),(qr,10),(15270937472,7)]
abbrev gV:=[(16361718735,11)]
abbrev gW:=[(jH,10),(qs,9)]
abbrev gX:=[(qt,9)]
abbrev gY:=[(nM,9)]
abbrev gZ:=[(nU,10)]
abbrev ga:=inpA 3900
abbrev gb:=[(jU,9),(ur,5),(oS,7),(64440483900,8),(47256177452,7),(oU,7)]
abbrev gc:=[(qk,8),(k5,8)]
abbrev ge:=[(kD,7),(oR,8)]
abbrev gf:=inpA 911
abbrev gg:=[(wV,8),(q4,7),(7518028231,7)]
abbrev gh:=[(30072227612,9)]
abbrev gi:=inpA 490
abbrev gj:=[(jU,9),(qk,7),(oU,7),(oS,7),(47256174636,4),(oa,6),(p9,5),(ur,5)]
abbrev gk:=[(qn,7),(my,7),(mK,9),(k8,9),(oH,9),(kR,6),(22554169344,6),(j9,10)]
abbrev gl:=[(sP,8),(k5,8),(mE,8),(mK,9),(kL,9),(qd,7),(pP,6),(p0,6),(203889,6),(kD,6),(ks,6),(9701733,6),(qn,6),(mB,6),(ql,7),(k8,9),(p9,5),(jH,10)]
abbrev gm:=[(sP,8),(k5,8),(mE,8),(mK,9),(kL,9),(qd,7),(pP,6),(p0,6),(203889,6),(kD,6),(ks,6),(9701733,6),(qn,6),(mB,6),(ql,7),(k8,9),(p9,5)]
abbrev gn:=inpA 1805
abbrev gp:=[(lI,7),(57358,5),(r8,7),(pZ,6),(q7,9)]
abbrev gq:=[(46171077355,10),(qh,9)]
abbrev gr:=[(kR,7),(mg,5),(57358,5),(pZ,6),(mI,9),(p8,7)]
abbrev gt:=[(kR,7),(mg,5),(57358,5),(pZ,6),(mI,9)]
abbrev gu:=[(37590284515,10)]
abbrev gv:=[(mJ,6),(mz,9),(45108338688,6),(mi,5),(36507361314,5),(229432,5),(45097328682,7),(nm,8)]
abbrev gw:=[(46182349504,10),(48330181485,10)]
abbrev gx:=[(nz,9),(lE,10)]
abbrev gy:=[(p5,8)]
abbrev gz:=inpA 2727
abbrev h5:=inpA 462
abbrev h6:=[(119304192,4),(mh,7),(nF,7),(mG,6),(7635496960,7)]
abbrev h7:=[(mJ,8)]
abbrev h8:=[(nE,6),(20406153216,6),(mG,7),(mB,7),(oG,5)]
abbrev h9:=[(mJ,7),(mB,6),(nE,7),(20406153216,6)]
abbrev hB:=[(nJ,8)]
abbrev hC:=[(mz,8),(qi,8),(28991139867,8),(28998107163,7),(kR,7),(nJ,7),(ng,6),(pZ,6),(qF,6),(p0,6),(p8,6),(20406153216,6),(27924103194,5),(mg,5),(pv,5),(mw,5),(20401094675,5),(798723,5),(11814043659,4),(pk,4),(6389784,4)]
abbrev hE:=[(pZ,6),(nS,8),(46170901227,8),(28991139867,8),(uy,8),(jT,9),(mK,9),(ks,6),(p0,6),(wU,6),(ng,6),(203889,6),(pP,6),(nJ,6),(20406076627,8),(mP,9),(pC,9),(p5,6),(nU,10)]
abbrev hG:=[(pZ,6),(nS,8),(46170901227,8),(28991139867,8),(uy,8),(jT,9),(mK,9),(ks,6),(p0,6),(wU,6),(ng,6),(203889,6),(pP,6),(nJ,6),(20406076627,8),(mP,9),(pC,9),(p5,6),(37590284515,10)]
abbrev hH:=[(k8,9),(mK,9),(mP,9),(pC,9),(jT,9),(mF,8),(uy,8),(nS,8),(qj,8),(20406076627,8),(qi,8),(46170901227,8),(28991139867,8),(og,7),(27917395610,7),(qf,7),(ql,7),(oS,7),(oU,7),(28998107163,7),(nt,6),(kR,6),(o2,6),(ks,6),(kK,6),(kD,6),(mG,6),(p5,6),(nI,6),(wU,6),(qZ,6),(mJ,6),(45108338688,6),(ng,6),(pZ,6),(qF,6),(p0,6),(p8,6),(27917289114,6),(t6,6),(pP,6),(nO,6),(nE,6),(20406153216,6),(mB,6),(203889,6),(nJ,6),(qq,6),(26850100800,6),(m4,5),(p9,5),(53700198450,5),(11184768,5),(27924103194,5),(11814043659,4),(2730,4),(pW,4),(pk,4),(36516274176,4),(qa,4),(6391296,4),(3640,4),(6389784,4)]
abbrev hI:=[(oO,5)]
abbrev hJ:=[(57358,5),(q0,5),(pw,6),(oh,7)]
abbrev hO:=[(ng,7),(jU,10),(q0,5),(57358,5),(ra,7),(og,7),(7989120,7),(lE,9),(pw,6)]
abbrev hQ:=[(15978240,9)]
abbrev hU:=[(o6,8)]
abbrev hV:=[(k5,8),(oh,7),(up,7),(o6,7),(kD,7),(ol,6),(ly,6),(pP,6),(oo,6),(oa,6),(13847808,5),(pu,5),(mi,5),(uo,5),(pW,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev hW:=[(qZ,6),(t6,6),(3728270,7),(q0,5),(pw,7),(10119590,5),(11184768,5)]
abbrev hX:=[(y8,9),(ng,6),(3728270,7),(o6,7),(og,8),(t6,6),(jU,10),(lE,9),(pw,7),(ra,7)]
abbrev hY:=[(y8,9),(ng,6),(3728270,7),(o6,7),(og,8),(t6,6),(jU,10)]
abbrev hZ:=[(lE,10)]
abbrev hk:=[(28998217728,9)]
abbrev i0:=[(q5,7),(my,7),(qF,7),(mI,9),(mj,8)]
abbrev i1:=[(m7,5),(qG,5),(20406075411,7),(y5,7),(mj,9)]
abbrev i2:=[(22554169344,6),(mE,8),(qc,6),(nJ,6),(qF,6),(sR,5),(7518056448,5),(my,6),(7518027783,5),(qi,8),(os,6),(q5,7),(qG,5),(q3,5),(qX,5),(pR,5),(om,5)]
abbrev i3:=[(22554169344,6),(mE,8),(qc,6),(nJ,6),(qF,6),(sR,5),(7518056448,5),(my,6),(7518027783,5),(qi,8),(os,6),(q5,7)]
abbrev i4:=[(ju,12),(uC,12),(66537905984,12),(jv,12),(jw,12),(jt,12),(33806219231,12),(jd,11),(14646775,11),(j9,10),(jc,10),(mK,9),(sj,9),(855850227,9),(m8,9),(lK,9),(63250345600,9),(jT,9),(oT,9),(pC,9),(385971671,9),(k8,9),(kL,9),(mP,9),(qb,9),(y8,9),(jU,9),(oH,9),(uG,9),(56922427445,9),(qe,9),(ml,9),(uu,8),(64440483900,8),(mF,8),(ul,8),(nL,8),(uy,8),(mD,8),(38168168675,8),(20406076627,8),(nS,8),(ua,8),(mE,8),(k5,8),(sk,8),(sP,8),(og,7),(ni,6),(ld,6),(r8,6),(lq,6),(ng,6),(nF,6),(ol,6),(ly,6),(lJ,6),(kR,6),(mJ,6),(oz,6),(os,6),(mZ,6),(mh,6)]
abbrev iA:=[(855850227,9),(46182349504,10),(oX,10),(nm,7),(14646775,11),(jd,11),(66537905984,12),(uA,9),(qu,10),(49404185518,9),(uG,9),(35987263488,5),(44034162688,5),(44711280640,5),(mh,6),(nN,5),(t6,6),(lE,9),(56922427445,9),(9318435,5)]
abbrev iB:=[(qe,10),(25082032151,10),(jc,10),(ua,8),(ul,8),(5453905920,5),(19634061312,5),(18543280128,5),(19629416448,5),(18538823697,5),(q6,7),(pV,7),(pm,9),(p4,9),(j4,10),(my,8)]
abbrev iC:=[(qe,10),(25082032151,10),(jc,10),(ua,8),(ul,8),(5453905920,5),(19634061312,5),(18543280128,5),(19629416448,5),(18538823697,5),(q6,7),(pV,7),(pm,9),(p4,9),(j4,10)]
abbrev iD:=[(jR,11)]
abbrev iE:=[(45108169344,8),(kD,8),(nx,8)]
abbrev iF:=[(qT,5),(40802344960,5),(mh,8),(nF,8),(7633661952,7),(oZ,7)]
abbrev iG:=[(k8,10),(jR,10),(jT,9),(uc,9),(nM,9),(28998217728,9),(og,8),(nS,8),(13581504,8),(ql,7),(oS,7),(kD,7),(p0,7),(nE,7),(mB,7),(oE,7),(qY,7),(qq,7),(nt,6),(mG,6),(mJ,6),(45108338688,6),(20406153216,6),(26850100800,6),(m4,5),(p9,5),(11184768,5),(m1,5),(nN,5),(mi,5),(uo,5),(19332145152,5),(8788032,5),(13045760,5),(25776193536,5),(42960161280,5),(4527168,5),(36516274176,4),(qa,4),(6391296,4),(14683648,4)]
abbrev iH:=[(mI,9),(ks,8),(ly,7),(y6,7),(mg,5),(mq,5),(p7,5),(1625,5)]
abbrev iI:=[(31138631709,9)]
abbrev iJ:=[(qk,7),(q3,5),(qG,5),(22554169344,6),(my,6),(mE,8),(qn,6)]
abbrev iK:=[(jv,12),(kC,10),(kG,11),(14646775,11),(uc,9),(qt,9),(jw,12)]
abbrev iL:=[(j8,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(uC,12),(33806219231,12),(jd,11),(14646775,11),(j9,11),(kg,11),(nT,11),(kG,11),(16361718735,11),(ku,11),(uw,10),(jG,10),(jU,10),(kW,10),(m9,10),(jc,10),(j4,10),(kp,10),(qr,10),(oQ,10),(k8,9),(mK,9),(kL,9),(mP,9),(pC,9),(855850227,9),(qb,9),(y8,9),(lE,9),(lK,9),(m8,9),(oH,9),(uF,9),(uG,9),(56922427445,9),(qe,9),(jT,9),(ml,9),(sj,9),(10385895,9),(oT,9),(63250345600,9),(385971671,9),(uv,9),(30072227612,9),(mz,9),(mD,9),(k5,9),(mE,9),(oP,9),(pm,9),(qt,9),(nL,9),(uu,8),(64440483900,8),(nm,8),(sc,8)]
abbrev iM:=[(sk,9)]
abbrev iN:=[(pL,10)]
abbrev iO:=inpA 1807
abbrev iP:=[(y8,9),(sj,9),(k5,8),(sk,8),(3728270,7),(BG,7),(sd,7),(238551950,7),(ni,6),(o2,6),(mX,6),(o5,6),(ol,6),(o6,6),(ly,6),(ng,6),(oc,6),(r8,6),(oo,6),(436314138,6),(3727374,5),(BD,5),(374956032,5),(ob,5),(qG,5),(201376512,5),(pW,4),(6391296,4),(1820,4),(6389784,4)]
abbrev iQ:=[(lI,7),(qt,9),(q4,8),(14646775,11),(mD,8),(m9,10),(66537905984,12),(um,8),(pm,9),(10385895,9),(ku,11),(kG,11),(ob,5),(o5,6),(pV,6),(BD,5)]
abbrev iR:=[(nK,9),(p4,9),(pR,5),(lq,7),(40812150784,5),(mh,7),(41439723520,5),(kE,9),(62292467712,9),(50176122880,10)]
abbrev iS:=[(mI,9)]
abbrev iT:=[(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(uC,12),(33806219231,12),(qv,12),(jd,11),(14646775,11),(j9,10),(mK,10),(jG,10),(jH,10),(m9,10),(jc,10),(46171077355,10),(qr,10),(nU,10),(50176122880,10),(nc,10),(k8,9),(kL,9),(mP,9),(pC,9),(855850227,9),(qb,9),(y8,9),(jU,9),(lE,9),(kW,9),(lK,9),(m8,9),(oH,9),(uG,9),(56922427445,9),(qe,9),(jT,9),(ml,9),(sj,9),(oT,9),(63250345600,9),(385971671,9),(wZ,9),(uD,9),(mI,9),(q7,9),(nK,9),(p4,9),(kE,9),(qh,9),(62292467712,9),(qi,9),(uu,8),(64440483900,8),(mz,8),(mD,8),(k5,8),(mF,8),(sP,8),(ni,8),(mE,8),(ua,8)]
abbrev iU:=[(j8,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(uC,12),(33806219231,12),(jd,11),(14646775,11),(j9,11),(ku,11),(uw,10),(jG,10),(jU,10),(kW,10),(jH,10),(14114165,10),(qu,10),(jc,10),(j4,10),(kp,10),(31632656192,10),(oQ,10),(24702092759,10),(46892321515,10),(37590284515,10),(k8,9),(mK,9),(kL,9),(mP,9),(pC,9),(855850227,9),(qb,9),(y8,9),(lE,9),(lK,9),(m8,9),(oH,9),(uF,9),(uG,9),(56922427445,9),(qe,9),(jT,9),(ml,9),(sj,9),(oT,9),(63250345600,9),(385971671,9),(mz,9),(mI,9),(oP,9),(6123543,9),(nL,9),(uu,8),(64440483900,8),(nm,8),(mD,8),(k5,8),(sc,8),(sd,8),(up,8),(mF,8)]
abbrev iV:=[(mI,9),(q7,9),(24702092759,10),(20406076627,8),(18253612113,5),(y6,8)]
abbrev iW:=[(mI,9),(jH,10),(14114165,10),(52613550129,7),(qu,10),(46892321515,10)]
abbrev iX:=[(14646775,11),(mI,9),(q7,9),(jH,10),(jd,11),(nU,10),(pP,7),(p7,5),(qb,9)]
abbrev iY:=[(mj,9)]
abbrev iZ:=[(20406153216,6),(om,5),(mw,5),(pR,5),(m7,5),(qX,5),(qi,8),(q5,7)]
abbrev ia:=[(mG,8)]
abbrev ib:=[(nS,8),(mG,7),(mJ,7),(nE,6),(20406153216,6),(mB,6),(m1,5),(nN,5),(oG,5),(36516274176,4),(qa,4)]
abbrev ic:=[(mP,9),(y8,9),(jU,9),(k5,8),(og,7),(3728270,7),(oh,7),(up,7),(o2,7),(ol,7),(oa,7),(o6,6),(ly,6),(kD,6),(qZ,6),(ng,6),(r8,6),(t6,6),(pP,6),(oo,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(y3,5),(y4,5),(2622090,5),(2730,4),(pW,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ie:=[(og,7),(nm,7),(qZ,7),(pP,7),(o2,6),(kD,6),(ng,6),(t6,6),(11184768,5),(11182122,5),(pv,5),(pW,5),(uo,5),(2730,4),(6391296,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ig:=[(44711280640,5),(704815104,4),(45801799680,5),(35987263488,5),(38168166400,5),(oZ,7)]
abbrev ii:=[(mP,9),(y8,9),(jU,9),(k5,8),(og,7),(3728270,7),(oh,7),(up,7),(ly,7),(qZ,7),(r8,7),(pP,7),(o2,6),(ol,6),(o6,6),(kD,6),(ng,6),(t6,6),(oo,6),(oa,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(y7,5),(pv,5),(y3,5),(pW,5),(mq,5),(ob,5),(57358,5),(2730,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ij:=[(mP,9),(y8,9),(t6,6),(ng,6),(r8,6),(og,7),(q0,5),(13847808,5),(lE,9),(pw,7),(qZ,6)]
abbrev ik:=[(57358,5),(pv,5),(oo,6),(y7,5),(436314138,6),(ng,6)]
abbrev il:=[(mP,9),(y8,9),(jU,9),(lE,9),(k5,8),(og,7),(nm,7),(3728270,7),(oh,7),(up,7),(14377014,6),(o2,6),(ol,6),(o6,6),(ly,6),(kD,6),(qZ,6),(ng,6),(r8,6),(t6,6),(pP,6),(oo,6),(oa,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(11182122,5),(uo,5),(2730,4),(pW,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev im:=[(469876736,5),(ni,6),(374956032,5),(436314138,6),(sd,7)]
abbrev io:=[(469876736,5),(ni,6),(374956032,5),(436314138,6)]
abbrev ip:=[(jU,9),(y8,9),(ob,5),(qG,5),(o6,6),(ol,6),(lE,9)]
abbrev iq:=[(mP,9),(y8,9),(jU,9),(k5,8),(og,7),(3728270,7),(oh,7),(up,7),(o2,6),(ol,6),(o6,6),(ly,6),(kD,6),(qZ,6),(ng,6),(r8,6),(t6,6),(pP,6),(oo,6),(oa,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(2730,4),(pW,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ir:=inpA 3983
abbrev it:=[(kW,10)]
abbrev iu:=inpA 3279
abbrev iv:=inpA 2553
abbrev iw:=[(21480161280,5),(om,5),(qT,5),(20406153216,6),(22554169344,6),(6124992,7)]
abbrev ix:=inpA 3855
abbrev iy:=inpA 3452
abbrev iz:=[(j8,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(uC,12),(33806219231,12),(jd,11),(14646775,11),(nQ,11),(j9,11),(ku,11),(uw,10),(46182349504,10),(jG,10),(oX,10),(jU,10),(kW,10),(48330181485,10),(qu,10),(jc,10),(j4,10),(kp,10),(k8,9),(mK,9),(kL,9),(mP,9),(pC,9),(855850227,9),(qb,9),(y8,9),(lE,9),(lK,9),(m8,9),(oH,9),(uF,9),(49404185518,9),(uG,9),(56922427445,9),(qe,9),(jT,9),(ml,9),(sj,9),(oT,9),(63250345600,9),(385971671,9),(mz,9),(mH,9),(oP,9),(uA,9),(uu,8),(64440483900,8),(nm,8),(mD,8),(k5,8),(sc,8),(sd,8),(up,8),(mF,8),(sP,8),(ql,8),(44023585385,8)]
abbrev j0:=[63,lG,kk,jP,jx,jp,jk]
abbrev j1:=[63,pB,lG,kk,kf,jP,jq,jx,jp,jk]
abbrev j3:=[63,pB,lG,kk,jq,jj,jk]
abbrev j5:=[jP,jq,jx,jp,jk]
abbrev jA:=[jP,jq,jx,jp,jj]
abbrev jB:=[jq,jp]
abbrev jC:=[jP,jq]
abbrev jD:=[jp,jj]
abbrev jE:=[pB,lG,kk,kf,jP,jq,jx,jp,jk]
abbrev jF:=[63,pB,kk,q9,jP,jq,jx,jp,jj]
abbrev jI:=[63,lG,kk,kf]
abbrev jJ:=[63,pB,lG,kk,kf,jP,jx,jp,jk]
abbrev jK:=[pB,lG,kk,kf,jq,jp,jj,jk]
abbrev jL:=[63,lG,kk,kf,jP,jx,jp,jk]
abbrev jM:=[jP,jq,jj,jk]
abbrev jN:=[jP,jq,jx]
abbrev jO:=[jP,jq,jx,jj]
abbrev jS:=[63,pB,lG,kk,jq,jx,jj,jk]
abbrev jV:=[jq,jk]
abbrev jW:=[kk,kf,jq,jp,jj,jk]
abbrev jX:=[jP,jq,jj]
abbrev jf:=[jx,jp,jj,jk]
abbrev jg:=[jx,jp,jj]
abbrev ji:=[63,pB,kk,q9,kf,jP,jq,jx,jp,jj]
abbrev jl:=[jq]
abbrev jm:=[jp,jj,jk]
abbrev jn:=[jq,jp,jj]
abbrev jo:=[jP,jq,jk]
abbrev jr:=[jq,jx,jp,jj]
abbrev js:=[jP,jq,jp,jk]
abbrev jy:=[63,pB,lG,kk,kf,jP,jx,jp,jj,jk]
abbrev jz:=[63,pB,lG,kk,kf,jP,jq,jp,jj,jk]
abbrev k0:=[lG,jP,jx,jp,jk]
abbrev k3:=[63,pB,lG,kk,jq]
abbrev k4:=[63,pB,lG,kk,q9,kf,jP,jq,jx,jp,jj]
abbrev k6:=[jP]
abbrev k7:=[pB,lG,kk,q9,kf,jP,jx,jp,jj,jk]
abbrev kA:=[kk,jP,jq,jx,jp,jk]
abbrev kB:=[63,lG,kk,kf,jP,jq,jj]
abbrev kH:=[kk,jq,jx,jp]
abbrev kI:=[jj]
abbrev kM:=[63,pB,lG,kk]
abbrev kN:=[63,pB,lG,kk,q9,kf,jP,jq,jx,jp,jj,jk]
abbrev kO:=[jP,jq,jp,jj,jk]
abbrev kP:=[pB,lG,kk,q9,kf,jP,jq,jx,jp,jj,jk]
abbrev kT:=[63,lG,jP,jx,jp,jk]
abbrev kU:=[kk,jq,jp,jj,jk]
abbrev kV:=[kk,kf,jP,jq,jj]
abbrev kY:=[63,pB,lG,kk,q9,kf,jP,jq,jp,jj,jk]
abbrev kZ:=[63,pB,lG,kk,q9,kf,jq,jx,jp,jj,jk]
abbrev ka:=[63,pB,lG,kk,kf,jq,jp,jj,jk]
abbrev kb:=[63,pB,lG,kk,jq,jx,jp,jj,jk]
abbrev kc:=[kk,jq,jx,jp,jk]
abbrev kd:=[63,kk,q9,jP,jq,jx,jp,jj]
abbrev kh:=[pB,lG,kk,jP,jq,jx,jp,jk]
abbrev kl:=[kk,q9,jP,jq,jx,jp,jj]
abbrev km:=[63,lG,kk,kf,jP,jq,jx,jj]
abbrev kn:=[jP,jx]
abbrev kq:=[lG,kk,jP,jq,jx,jp,jk]
abbrev kr:=[pB,kk,kf,jq,jp,jj,jk]
abbrev kt:=[jq,jp,jj,jk]
abbrev kv:=[jP,jx,jp,jk]
abbrev kw:=[q9,jP,jq,jx,jp,jj]
abbrev ky:=[kk,jq,jx,jp,jj,jk]
abbrev kz:=[jP,jq,jx,jp]
abbrev lF:=[kk,kf,jq,jp]
abbrev la:=[jP,jp,jk]
abbrev lc:=[jq,jp,jk]
abbrev lj:=[jP,jq,jp]
abbrev lk:=[63,pB,kk,q9,kf,jP,jq,jp,jj,jk]
abbrev ll:=[63,pB,kk,q9,kf,jq,jx,jp,jj,jk]
abbrev ln:=[63,pB,lG,q9,kf,jP,jq,jp,jj,jk]
abbrev lp:=[63,pB,lG,kk,jq,jj]
abbrev lw:=[kk,jx,jp]
abbrev mA:=[jp,jq]
abbrev mL:=[pB,lG,kk,q9]
abbrev mM:=[lG,kk,kf,jP,jq,jj]
abbrev mQ:=[kk,jq,jp]
abbrev mW:=[kk,jp]
abbrev mY:=[jq,jx,jp,jj,jk]
abbrev mn:=[jp]
abbrev mo:=[63,pB,lG,kk,kf]
abbrev ms:=[jj,jq,jp]
abbrev mt:=[jP,jk]
abbrev mx:=[kk]
abbrev n0:=[jk]
abbrev n1:=[jk,jq]
abbrev n2:=[jp,jP,jq,jk]
abbrev n3:=[jP,jq,jp,jj]
abbrev n4:=[jp,jk]
abbrev nY:=[jj,jP,jq,jx]
abbrev nZ:=[jP,jx,jp,jj]
abbrev nf:=[lG,kk,kf]
abbrev nq:=[jj,jk]
abbrev nr:=[63,kk,kf]
abbrev oW:=[63,lG,kk]
abbrev oi:=[kk,jP,jq,jj]
abbrev ou:=[pB,lG,kk]
abbrev ow:=[kk,kf]
abbrev pA:=[lG,kk]
abbrev pa:=[63,pB,lG,kk,q9]
abbrev pd:=[jk,jP,jq]
abbrev pe:=[jj,jP,jq]
abbrev ph:=[jq,jP,jx]
abbrev po:=[63,pB,kk]
abbrev qB:=[lG,kk,q9]
abbrev rA:=[63,kk]
abbrev ry:=[jx,jj]
abbrev rz:=[kf]
abbrev sS:=[q9]
abbrev sh:=[jx,jP]
abbrev si:=[jx,jp]
abbrev ti:=[kk,q9]
abbrev w7:List St:=(Rt kC qV c2 an lD le 0x259658a29658e3 10).flatMap (kidsL kC lD le 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BL:(Rt kC qV c2 an lD le 0x259658a29658e3 10).all (fun s=>!isGoalW qV s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BK:(w7.take 15).all (Fn kC qV pS lD le 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BJ:(w7.drop 15).all (Fn kC qV pS lD le 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:((((((((((checkNodeS lq 2952921088 51573235712 ns 0 0 5 [])&&(chkTr (unpackSw 0x75071264e6d168f60d44a40c3483cb3893078e28a21441045d6596) nt lq INP_ALL cZ))&&(chkTr (unpackSw 0x4503103512e21a425f2211e32a08c47868418037c58820455d64964d775c61c65d) kR nt INP_ALL ca))&&(chkTr (unpackSw 0x10a0890c814c00b0474083893c744c30a34b2872471888968158548d87977d359455371c6da61a) o2 kR INP_ALL bG))&&((((chkTr (unpackSw 0x11d0dc15e4d505b6431c97e134f019) mX o2 INP_ALL cb)&&(chkTr (unpackSw 0x28c71e1068a45984121cc65e0467e44d835218c61e0067a4498312) ld mX INP_ALL cL))&&(chkTr (unpackSw pt) mZ ld INP_ALL bH))&&(chkTr (unpackSw 0x6838e374515d5d72cb4516016c4642) my mZ INP_ALL cM)))&&((((checkNodeS nu 1077936148 30068178953 oj 32 32 6 ei)&&(chkTr (unpackSw 0x11008f0ce15201104d40e3cd2a22212602e41a31df8968158548d87977d359355349471c6da61a) 7989120 nu ac bp))&&(bp.all (fun a=>ad.contains a)))&&(checkNodeS pK 67108928 50332032 255 0 0 4 [])))&&((((chkTr (unpackSw 0x718a30948b60878c0481dc35b4dd7de08c2223a152369e8240ca3cc54584610628c4245a471e89214c5e4) ox pK ae bI)&&(bI.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x7c28c68857818448034c25c6585481544503) o3 ox ae bJ))&&(bJ.all (fun a=>ae.contains a))))&&(((((((checkNodeS 2730 546 2184 511 0 0 3 [])&&(checkNodeS n7 536871458 167774344 ns n6 2209 6 ej))&&(chkTr (unpackSw 0x1c905b15e0dc09a11d0196557586d66947176133554583d63944173137e1) ld n7 ae a8))&&(a8.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw tX) nh ld ae a9)&&(a9.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x1d52e128319b24f65375f7016cd7d888685258254e0d1) mv nh ag a2))&&(a2.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x5146a080e09a2083827648d215264e7c27238911115536df84d0d92473c160d781) pQ mv ah bd)&&(bd.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1ce2d224f21029118d0601640e10a212301f6547586d56967176134e05e45625215a349f) qT o3 ac bq))&&(bq.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x21a030849460e79a0451e334b4d76517dd2213a16a10c52513dd5576e384b2e4464764) pR pK ah bI)&&(chkTr (unpackSw 0x1cc66476072361f6e26a14d8046352) m0 ox ae bJ))&&(chkTr (unpackSw 0x2da29d1dc25e19921b44e3508dc89d7de85a79981b5d44d6142044) nv m0 ar bK))&&(bK.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x7586137176546d66954583134173543d6395) m1 nv af aW)&&(aW.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x4c45c55424865815036427416c46057066831e22e32601a429f2217d08d184e79288d80f044350) mg m1 ad aW))&&(aW.all (fun a=>af.contains a)))&&((((chkTr (unpackSw 0x1170960d51580130543902972152562d81931d48978168558d87937d469c) pu mg af aX)&&(aX.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x55048d5114ce58f5d208526219f2231e02a12e469d) 21480161280 pu ac bf))&&(bf.all (fun a=>af.contains a))))&&((((checkNodeS j6 2151694336 21476483072 qU 32 34 7 ek)&&(aA.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x20b8234ce5115d258f55048d08569d) j6 j6 ax c0))&&(c0.all (fun a=>aA.contains a))))&&((((chkTr (unpackSw 0x65b4644233613e23a031f1c90434d5) j6 j6 ay a3)&&(a3.all (fun a=>ax.contains a)))&&(chkTr (unpackSw 0x1034153973d64583133542898a171b) j6 j6 an bL))&&(bL.all (fun a=>ay.contains a)))))&&(((((((chkTr (unpackSw 0x51620a08439082269c) nx j6 an c1)&&(c1.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x1ce2d225020f29118d6547586d6695717613) pv o3 ac bq))&&(chkTr (unpackSw 0xe201f1641230a1060) 10740080640 pv ac bM))&&((((bM.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x2ce2881da26019420240e35e3e43183868de89a7dd85a79780565c6166845944d6501102044) 27917393920 m0 ah bK))&&(checkNodeS o4 545260032 136316928 511 0 0 4 []))&&(chkTr (unpackSw 0x2ce2881da26019420240e35e3e43183868de89a7dd85a79780565c6166845c65824c4545495503104044003) 15032442880 o4 ah br)))&&((((br.all (fun a=>ae.contains a))&&(checkNodeS kC qV pS lD le 0x259658a29658e3 10 c2))&&(an.all (fun a=>ac.contains a)))&&(an.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma w5:X lq INP_ALL 5:=O (G (G (G lU))) J (by decide +kernel)
lemma rn:X nt INP_ALL 5:=U _ (H (G (G lU))) (Y 3252 w5)
lemma pH:X kR INP_ALL 5:=U _ (F (G (G lU))) (Y 2726 rn)
lemma rc:X o2 INP_ALL 5:=U _ (I (G (G lU))) (Y 1637 pH)
lemma uL:X mX INP_ALL 5:=U _ (G (H (G lU))) (Y 1675 rc)
lemma sT:X ld INP_ALL 5:=U _ (H (H (G lU))) (Y 1818 uL)
lemma vu:X mZ INP_ALL 5:=U _ (F (H (G lU))) (Y 2842 sT)
lemma rB:X my INP_ALL 5:=U _ (I (H (G lU))) (Y 2424 vu)
lemma sU:X nu ad 6:=O (G (F (G lU))) (E (Y 4094 rB) J) (by decide +kernel)
lemma vz:X 7989120 ac 6:=U _ (H (F (G lU))) (Z (F (F (G lU))) sU)
lemma w6:X pK ao 4:=O (I (F (G lU))) J (by decide +kernel)
lemma uM:X ox ae 4:=U _ (G (I (G lU))) (Z (H (I (G lU))) w6)
lemma sV:X o3 ae 4:=U _ (F (I (G lU))) (Z (I (I (G lU))) uM)
lemma sl:X 2730 INP_ALL 3:=O (G (G (H lU))) J (by decide +kernel)
lemma tj:X n7 ae 6:=O (H (G (H lU))) (E sV (E (Y 4093 sl) J)) (by decide +kernel)
lemma uN:X ld ae 6:=U _ (F (G (H lU))) (Z (I (G (H lU))) tj)
lemma tk:X nh ae 6:=U _ (G (H (H lU))) (Z (H (H (H lU))) uN)
lemma uO:X mv ag 6:=U _ (F (H (H lU))) (Z (I (H (H lU))) tk)
lemma vA:X pQ ah 6:=U _ (G (F (H lU))) (Z (H (F (H lU))) uO)
lemma qI:X qT ac 4:=U _ (F (F (H lU))) (Z (I (F (H lU))) sV)
lemma vB:X pR ah 4:=U _ (G (I (H lU))) (Z (H (I (G lU))) w6)
lemma vv:X m0 ae 4:=U _ (H (I (H lU))) (Z (I (I (G lU))) uM)
lemma vw:X nv ar 4:=U _ (F (I (H lU))) (Z (I (I (H lU))) vv)
lemma tm:X m1 af 4:=U _ (G (G (F lU))) (Z (H (G (F lU))) vw)
lemma qH:X mg ad 4:=U _ (F (G (F lU))) (Z (I (G (F lU))) tm)
lemma sW:X pu af 4:=U _ (G (H (F lU))) (Z (H (H (F lU))) qH)
lemma rd:X 21480161280 ac 4:=U _ (F (H (F lU))) (Z (I (H (F lU))) sW)
lemma BI:X j6 aA 7:=O (G (F (F lU))) (E (Z (H (F (F lU))) rd) J) (by decide +kernel)
lemma tn:X j6 ax 7:=U _ (F (F (F lU))) (Z (I (F (F lU))) BI)
lemma uQ:X j6 ay 7:=U _ (G (I (F lU))) (Z (H (I (F lU))) tn)
lemma vx:X j6 an 7:=U _ (F (I (F lU))) (Z (I (I (F lU))) uQ)
lemma y9:X nx an 7:=U _ (G (G (I lU))) (Z (H (G (I lU))) vx)
lemma sX:X pv ac 4:=U _ (F (G (I lU))) (Z (I (F (H lU))) sV)
lemma uR:X 10740080640 ac 4:=U _ (I (G (I lU))) (Z (G (H (I lU))) sX)
lemma zd:X 27917393920 ah 4:=U _ (H (H (I lU))) (Z (I (I (H lU))) vv)
lemma vy:X o4 ae 4:=O (F (H (I lU))) J (by decide +kernel)
lemma w8:X 15032442880 ah 4:=U _ (I (H (I lU))) (Z (G (F (I lU))) vy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BM:X kC an 10:=O (H (F (I lU))) (E (Z (F (F (I lU))) vz) (E (Z (I (F (I lU))) vA) (E (Z (F (F (I lU))) qI) (E (Z (I (F (I lU))) vB) (E y9 (E vx (E (Z (F (F (I lU))) uR) (E (Z (I (F (I lU))) zd) (E (Z (I (F (I lU))) w8) J))))))))) (expandR kC qV pS lD le 7 (Rt kC qV c2 an lD le 0x259658a29658e3 10) BL (all_first w7 (Fn kC qV pS lD le 9) 15 BK BJ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:((((((((((chkTr (unpackSw lA) jQ kC aV cc)&&(cc.all (fun a=>an.contains a)))&&(checkNodeS ko pf oy lf 32 32 11 c3))&&(chkTr (unpackSw 0x5584925244c659e5cc3d239f3414194470e401f0a106111b14924c2221e429c82089a6de69a) 44711280640 pu aj bf))&&((((chkTr (unpackSw 0x65c3502e42a31e226022119f0444d6) m0 nv ar aW)&&(checkNodeS ny 1610613312 43100669952 ns n6 2210 7 el))&&(az.all (fun a=>aj.contains a)))&&(az.all (fun a=>ar.contains a))))&&((((chkTr (unpackSw 0x5984120dc01909b05a11e15d28c8a4) ks ny aD aL)&&(aL.all (fun a=>az.contains a)))&&(chkTr (unpackSw 0x2c62841c524218320141035030f8de89c7dd85a79b81971a65c5964d6495102044) o5 ks aB aL))&&(aL.all (fun a=>aD.contains a))))&&((((chkTr (unpackSw 0x5965544945d42842032421852c11c61020c60061424103ce30e44e89c81b85a79d8d97de71a6de61e75a) r5 ks aB aL)&&(chkTr (unpackSw 0x59050d54f4915d24ce2842012431852c61c21030c142239f3e132346436089f82285f71c6996d9) ol ks aB aL))&&(chkTr (unpackSw 0x1060810c114141238d3cd44d29e21925b2dc19d1da8988138558d67977d45965165535d371c69c6d9759) mX ny aB aL))&&(checkNodeS pL 339739158 171443592 jb mu 9054370 10 em)))&&(((((((checkNodeS ko pf oy lf 32 32 11 en)&&(chkTr (unpackSw 0x2d62981d42571932154624243603e331f3a18dc89e7da85d79981b5d7596144104) o6 ld af a9))&&(chkTr (unpackSw 0x54b4875094c858a5cc3c53013833424044468636dd) ol o6 ae aM))&&(aM.all (fun a=>af.contains a)))&&((((chkTr (unpackSw 0x6547587176136d6695) lH ox ae bJ)&&(chkTr (unpackSw 0x1c97c38028c68858447814c25035c658554448104334f65b) pT lH ae aQ))&&(aQ.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x10a0890cb14c0070484163953d74583133548a271c) 25776096768 mg ae aX)))&&((((checkNodeS tZ 2151678464 30068442496 134217727 n6 tY 6 eo)&&(chkTr (unpackSw 0x1c97c38028c68858447814d534f65b) y3 lH ae aQ))&&(chkTr (unpackSw 0x5414835044c25855c63cd30f0c300325f1a12221e02a32e48617a16d961b) kR o6 ad aM))&&(chkTr (unpackSw mN) lI kR ad bg)))&&((((bg.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x804708a0c910b14c30e39049451661a69c7a0822) oz lI ae cd))&&(cd.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x7467056426c46016835c65854c2544481503) 42949675560 m0 ae bK))))&&(((((((chkTr (unpackSw t0) 45097159338 oz ae c4)&&(c4.all (fun a=>ae.contains a)))&&(checkNodeS pU 2684355106 43117447304 j7 jk 35996448995 8 ep))&&(chkTr (unpackSw oA) nz pU ae ce))&&((((ce.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x1ce20f2d129225018d8e35d714575d) mz nz ac cf))&&(cf.all (fun a=>ae.contains a)))&&(chkTr (unpackSw m2) oB mz ae bN)))&&((((bN.all (fun a=>ac.contains a))&&(checkNodeS 32220120990 2151678486 30068442504 jY jk 34939742498 9 er))&&(chkTr (unpackSw t1) o5 n7 ae a8))&&(chkTr (unpackSw 0x75260d71064e6d168f2d81932961d42572158a2104) 15267267456 j6 aE a3)))&&((((chkTr (unpackSw 0x10a08b0c914c00704841c39d3db45e31935a28920a8a282259b51c55d5de4994da) 13086229248 mg ae aX)&&(checkNodeS 12483 4162 8321 511 0 0 4 []))&&(chkTr (unpackSw 0xb04a0870c810914c18920b3173563933d441545849551761d65c69d7a37e2823) y4 12483 ae bO))&&(bO.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x20b3914c25445055835c648105a0dc09d11b15e01969d823) 201327372 y4 ae cg)&&(cg.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x2cb20b1450856547576d66987156133544553d63974183138e3823) o2 n7 ae a8))&&(chkTr (unpackSw 0x8098cc4d665c7ca0441e235059671c8a210428a41084a787) nA mv ag bd))&&((((chkTr (unpackSw 0x20168709f81951338d2857051232426c80e085a5543ce1e064219f6012c6746164) o7 nA ao ch)&&(ch.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0xb18a30a48960878c05d1dc35c4db7de08520438b50569d8060d125054b8521178981582d2) r5 o7 ae bs))&&(bs.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x50c68a80b0883875e47628e31602cb45f4e36567d70631cb35370488540155f6d08410d32473cd48160d781) mX mv ae bd)&&(checkNodeS pL 339739158 171443592 jb jk 37086701858 9 es))&&(checkNodeS ko pf oy lf lg 0x8669a68e4921 11 et))&&(aE.all (fun a=>ae.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ze:X jQ aV 10:=U _ (G (G (G lV))) (Z (H (G (G lV))) BM)
lemma Cj:T ko aV 11 []:=N (F (G (G lV))) (E ze J) (by decide +kernel)
lemma vC:X 44711280640 aj 4:=U _ (I (G (G lV))) (Z (I (H (F lU))) sW)
lemma zf:X m0 ar 4:=U _ (G (H (G lV))) (Z (H (G (F lU))) vw)
lemma uS:X ny az 7:=O (H (H (G lV))) (E (Z (F (H (G lV))) vC) (E (Z (I (H (G lV))) zf) J)) (by decide +kernel)
lemma rC:X ks aD 7:=U _ (G (F (G lV))) (Z (H (F (G lV))) uS)
lemma BN:X o5 aB 7:=U _ (F (F (G lV))) (Z (I (F (G lV))) rC)
lemma BO:X r5 aB 7:=U _ (G (I (G lV))) (Z (I (F (G lV))) rC)
lemma BP:X ol aB 7:=U _ (H (I (G lV))) (Z (I (F (G lV))) rC)
lemma zg:X mX aB 7:=U _ (F (I (G lV))) (Z (H (F (G lV))) uS)
lemma BQ:X pL aB 10:=O (I (I (G lV))) (E BN (E BO (E BP (E zg J)))) (by decide +kernel)
lemma Ch:T ko aB 11 kI:=N (G (G (H lV))) (E BQ J) (by decide +kernel)
lemma rD:X o6 af 6:=U _ (H (G (H lV))) (Z (H (H (H lU))) uN)
lemma uT:X ol ae 6:=U _ (F (G (H lV))) (Z (I (G (H lV))) rD)
lemma ro:X lH ae 4:=U _ (G (H (H lV))) (Z (I (I (G lU))) uM)
lemma xc:X pT ae 4:=U _ (H (H (H lV))) (Z (F (H (H lV))) ro)
lemma zh:X 25776096768 ae 4:=U _ (I (H (H lV))) (Z (H (H (F lU))) qH)
lemma xd:X tZ ae 6:=O (G (F (H lV))) (E ro (E zh J)) (by decide +kernel)
lemma vD:X y3 ae 4:=U _ (H (F (H lV))) (Z (F (H (H lV))) ro)
lemma tp:X kR ad 6:=U _ (F (F (H lV))) (Z (I (G (H lV))) rD)
lemma tq:X lI ad 6:=U _ (I (F (H lV))) (Z (G (I (H lV))) tp)
lemma zi:X oz ae 6:=U _ (H (I (H lV))) (Z (F (I (H lV))) tq)
lemma BR:X 42949675560 ae 4:=U _ (I (I (H lV))) (Z (I (I (H lU))) vv)
lemma BS:X 45097159338 ae 6:=U _ (G (G (F lV))) (Z (H (G (F lV))) zi)
lemma zj:X pU ae 8:=O (F (G (F lV))) (E vv (E sV (E BR (E uM (E tj (E BS J)))))) (by decide +kernel)
lemma w9:X nz ae 8:=U _ (I (G (F lV))) (Z (G (H (F lV))) zj)
lemma re:X mz ac 8:=U _ (H (H (F lV))) (Z (F (H (F lV))) w9)
lemma BT:X oB ae 8:=U _ (I (H (F lV))) (Z (G (F (F lV))) re)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zo:X 32220120990 ae 9:=O (H (F (F lV))) (E uT (E xc (E xd (E vD (E zi (E BT J)))))) (by decide +kernel)
lemma xg:X o5 ae 6:=U _ (F (F (F lV))) (Z (I (G (H lU))) tj)
lemma zp:X 15267267456 aE 7:=U _ (I (F (F lV))) (Z (H (I (F lU))) tn)
lemma zq:X 13086229248 ae 4:=U _ (G (I (F lV))) (Z (H (H (F lU))) qH)
lemma xe:X 12483 ad 4:=O (H (I (F lV))) J (by decide +kernel)
lemma vE:X y4 ae 4:=U _ (F (I (F lV))) (Z (I (I (F lV))) xe)
lemma xf:X 201327372 ae 4:=U _ (G (G (I lV))) (Z (H (G (I lV))) vE)
lemma zl:X o2 ae 6:=U _ (F (G (I lV))) (Z (I (G (H lU))) tj)
lemma zk:X nA ag 6:=U _ (I (G (I lV))) (Z (H (F (H lU))) uO)
lemma vF:X o7 ao 6:=U _ (G (H (I lV))) (Z (H (H (I lV))) zk)
lemma zm:X r5 ae 6:=U _ (F (H (I lV))) (Z (I (H (I lV))) vF)
lemma zn:X mX ae 6:=U _ (G (F (I lV))) (Z (H (F (H lU))) uO)
lemma vG:X pL ae 9:=O (H (F (I lV))) (E zl (E xf (E xg (E zm (E zn (E uT J)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cf:T ko aE 11 jD:=N (F (F (I lV))) (E (Z (I (F (I lV))) zo) (E (Z (I (F (I lV))) xg) (E (Z (I (F (I lV))) uT) (E zp (E (Z (I (F (I lV))) zq) (E (Z (I (F (I lV))) xc) (E (Z (I (F (I lV))) xf) (E (Z (I (F (I lV))) vG) J)))))))) (by decide +kernel)
abbrev xk:List St:=(Rq ko pf ey ae jr lf 0x820820820820820820820 0x8a49a69a68668a4921866 11).flatMap (kidsL ko lf 0x820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cb:(Rq ko pf ey ae jr lf 0x820820820820820820820 0x8a49a69a68668a4921866 11).all (fun s=>!isGoalW pf s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ca:(xk.take 12).all (Fn ko pf oy lf 0x820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B9:(xk.drop 12).all (Fn ko pf oy lf 0x820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:((((((((((chkTr (unpackSw 0x8439020a82251669c) nx j6 ay bL)&&(chkTr (unpackSw 0x8440b38a3c944c30734882251669c) 27924104832 j6 ay bL))&&(checkNodeS kC qV pS lD lR 596256994 10 c5))&&(ay.all (fun a=>af.contains a)))&&((((ay.all (fun a=>ah.contains a))&&(chkTr (unpackSw n8) jQ kC aR bD))&&(bD.all (fun a=>ay.contains a)))&&(chkTr (unpackSw t1) nB pU ae ce)))&&((((chkTr (unpackSw 0x10a0890cb14c00704841c39b3dd45e31935a8a259d51b55c5de4994da71c) 26172458496 mg ae aX)&&(checkNodeS kC qV pS lD lR 579213473 9 c5))&&(checkNodeS jQ wT t4 lD 32 33 9 eu))&&(checkNodeS kC qV pS lD le 0x249248619248a2 9 c2)))&&((((checkNodeS jQ wT t4 lD 32 33 9 ev)&&(chkTr (unpackSw mO) mh ld INP_ALL bH))&&(chkTr (unpackSw 0x5d775d8e31452cb451) pV mh INP_ALL ew))&&(chkTr (unpackSw 0x1c92c905b15a0dc09e11d0196557546d66987176133544583d63954173134d55d57e18e1) 204473088 o3 ae bq)))&&(((((((checkNodeS pW 33296 66568 511 0 0 4 [])&&(chkTr (unpackSw 0x10a0890cb14c0070484163953d745831335429c21b25d2de1991da89c81b85d8de7997da) 408946176 pW ae a4))&&(a4.all (fun a=>ad.contains a)))&&(checkNodeS jQ wT t4 lD kJ 0x9249249249238a2 9 ex))&&((((ae.all (fun a=>a==jx||aE.contains a))&&(jr.all (fun r=>[jx,jq,jp,jj].contains r)))&&(ae.all (fun a=>a==jj||aV.contains a)))&&(jn.all (fun r=>ms.contains r))))&&((((ae.all (fun a=>a==jp||aB.contains a))&&(jB.all (fun r=>mA.contains r)))&&(ae.all (fun a=>a==jq||aR.contains a)))&&(chkTr (unpackSw 0x8520b39151769d823) 28353496730 nB ae c6)))&&((((c6.all (fun a=>ae.contains a))&&(checkNodeS ko pf oy lf 0x820820820820820820820 0x8a49a69a68668a4921866 11 ey))&&(chkTr (unpackSw 0x10641228c8a459871e) nC ko ae c7))&&(c7.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x2e42a31e226019f2214464053443c230138365c4d6) t5 nC ai ci)&&(ci.all (fun a=>ae.contains a)))&&(chkKill t5 11 14 bt))&&(bt.all (fun a=>ai.contains a)))&&((((checkNodeS lx 3221225538 129 255 0 0 4 [])&&(chkTr (unpackSw 0x41853044826067830501d13444c46527cf08a20b38551168c80b0d62576d885111829d40659271e88c764) mq lx ad bu))&&(bu.all (fun a=>ao.contains a)))&&(chkTr (unpackSw kS) qW mq ad aF)))&&((((aF.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x1c05d09e0d911a15b1991da21b25c29d2de31035139249c4dd51e55959a5db7a27e3824) r6 qW ar bh))&&(bh.all (fun a=>ad.contains a)))&&(chkTr (unpackSw oC) pM r6 ar bv)))&&((((bv.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0x75262471264c6d86862d11a32921d225720544d31f4243633d33818e37a08548025d3494594504141002102) 35987263488 pM aj bP))&&(bP.all (fun a=>ar.contains a)))&&(checkNodeS kK 3221226050 8589934729 ns 0 0 6 []))))&&(((((((chkTr (unpackSw 0x1c42c22452062811830451440c108565c75c6dd69d7193564543d73984133154e25e056352459f4a17df8e3861) ly kK ad aN)&&(aN.all (fun a=>ae.contains a)))&&(chkTr (unpackSw lh) kD ly af aM))&&(aM.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x55c49951b4da59d5de0dc01909b05a11d15e85c79981b7da89d8de) n9 kD ar aK)&&(aK.all (fun a=>af.contains a)))&&(chkTr (unpackSw oC) r7 n9 ar aK))&&(aK.all (fun a=>ar.contains a))))&&((((chkTr (unpackSw 0x2e419f2a31e0262221) 53435633664 r7 ar cj)&&(cj.all (fun a=>ar.contains a)))&&(checkNodeS pX 1879216128 60280602624 ja lR 595998947 8 ez))&&(chkTr (unpackSw 0xc05e0860d21181641d920c24d2932df35c3924164624994da51e55c59a5e061f65b6a46e271e7617e18a4) 687868480 12483 aj bO)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma xh:X nx ay 7:=U _ (G (G (G lW))) (Z (I (I (F lU))) uQ)
lemma xi:X 27924104832 ay 7:=U _ (H (G (G lW))) (Z (I (I (F lU))) uQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zr:X kC ay 10:=O (F (G (G lW))) (E xh (E (Z (I (G (G lW))) rD) (E uQ (E xi (E (Z (G (H (G lW))) vA) J))))) (by decide +kernel)
lemma zt:X jQ aR 10:=U _ (H (H (G lW))) (Z (F (H (G lW))) zr)
lemma Cd:T ko aR 11 jg:=N (F (G (G lV))) (E zt J) (by decide +kernel)
lemma zv:X nB ae 8:=U _ (I (H (G lW))) (Z (G (H (F lV))) zj)
lemma zu:X 26172458496 ae 4:=U _ (G (F (G lW))) (Z (H (H (F lU))) qH)
lemma BU:X kC ay 9:=O (H (F (G lW))) (E xh (E (Z (I (G (G lW))) rD) (E uQ (E xi (E (Z (G (H (G lW))) vA) J))))) (by decide +kernel)
lemma BV:X jQ aR 9:=U _ (H (H (G lW))) (Z (F (H (G lW))) BU)
lemma B6:T jQ aR 9 []:=rootFree_of_subRefuteFrom _ BV
lemma B4:T jQ aB 9 jl:=N (F (F (G lW))) (E zg J) (by decide +kernel)
lemma BW:X kC an 9:=O (I (F (G lW))) (E (Z (F (F (I lU))) vz) (E (Z (I (F (I lU))) vA) (E (Z (F (F (I lU))) qI) (E (Z (I (F (I lU))) vB) (E y9 (E vx (E (Z (F (F (I lU))) uR) (E (Z (I (F (I lU))) zd) (E (Z (I (F (I lU))) w8) J))))))))) (by decide +kernel)
lemma BX:X jQ aV 9:=U _ (G (G (G lV))) (Z (H (G (G lV))) BW)
lemma B2:T jQ aV 9 jB:=rootFree_of_subRefuteFrom _ BX
lemma B0:T jQ aE 9 jn:=N (G (I (G lW))) (E zp J) (by decide +kernel)
lemma xj:X mh INP_ALL 5:=U _ (H (I (G lW))) (Y 2842 sT)
lemma tr:X pV INP_ALL 5:=U _ (F (I (G lW))) (Y 2488 xj)
lemma BY:X 204473088 ae 4:=U _ (I (I (G lW))) (Z (I (F (H lU))) sV)
lemma sn:X pW ad 4:=O (G (G (H lW))) J (by decide +kernel)
lemma BZ:X 408946176 ae 4:=U _ (H (G (H lW))) (Z (F (G (H lW))) sn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B1:T jQ ae 9 jr:=N (I (G (H lW))) (E xd (E zn (E (Y 4093 tr) (E uM (E ro (E zh (E zq (E zu (E BY (E BZ J)))))))))) (by decide +kernel)
lemma B3:T jQ ae 9 jn:=B jx (G (H (H lW))) B0 (rootFree_reqMono (H (H (H lW))) B1)
lemma B5:T jQ ae 9 jB:=B jj (F (H (H lW))) B2 (rootFree_reqMono (I (H (H lW))) B3)
lemma B7:T jQ ae 9 jl:=B jp (G (F (H lW))) B4 (rootFree_reqMono (H (F (H lW))) B5)
lemma B8:T jQ ae 9 []:=B jq (F (F (H lW))) B6 B7
lemma zw:X jQ ae 9:=subRefuteFrom_of_rootFree B8
lemma Cc:X 28353496730 ae 8:=U _ (I (F (H lW))) (Z (G (I (H lW))) zv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ce:T ko ae 11 jr:=N (H (I (H lW))) (E vD (E zo (E vG (E xg (E uT (E zv (E zu (E zw (E sV (E xf (E xc (E vE (E zm (E Cc J)))))))))))))) (expandR ko pf oy lf 0x820820820820820820820 8 (Rq ko pf ey ae jr lf 0x820820820820820820820 0x8a49a69a68668a4921866 11) Cb (all_first xk (Fn ko pf oy lf 0x820820820820820820820 10) 12 Ca B9))
lemma Cg:T ko ae 11 jg:=B jq (F (F (H lW))) Cd Ce
lemma Ci:T ko ae 11 jD:=B jx (G (H (H lW))) Cf Cg
lemma Ck:T ko ae 11 kI:=B jp (G (F (H lW))) Ch Ci
lemma Cl:T ko ae 11 []:=B jj (F (H (H lW))) Cj Ck
lemma zx:X ko ae 11:=subRefuteFrom_of_rootFree Cl
lemma vH:X nC ae 11:=U _ (F (I (H lW))) (Z (I (I (H lW))) zx)
lemma Cm:X t5 ai 11:=U _ (G (G (F lW))) (Z (H (G (F lW))) vH)
lemma LS:T ja bt 14 [63,pB,lG,kk,q9,jP,jq,jx,jp,jj]:=killP (F (G (F lW))) (Z (I (G (F lW))) Cm)
lemma vI:X lx ao 4:=O (G (H (F lW))) J (by decide +kernel)
lemma pI:X mq ad 4:=U _ (H (H (F lW))) (Z (F (H (F lW))) vI)
lemma sY:X qW ad 4:=U _ (I (H (F lW))) (Z (G (F (F lW))) pI)
lemma vJ:X r6 ar 4:=U _ (H (F (F lW))) (Z (F (F (F lW))) sY)
lemma vK:X pM ar 4:=U _ (I (F (F lW))) (Z (G (I (F lW))) vJ)
lemma xn:X 35987263488 aj 4:=U _ (H (I (F lW))) (Z (F (I (F lW))) vK)
lemma rp:X kK ae 6:=O (I (I (F lW))) J (by decide +kernel)
lemma rq:X ly ad 6:=U _ (G (G (I lW))) (Z (H (G (I lW))) rp)
lemma qC:X kD af 6:=U _ (F (G (I lW))) (Z (I (G (I lW))) rq)
lemma xl:X n9 ar 6:=U _ (G (H (I lW))) (Z (H (H (I lW))) qC)
lemma xm:X r7 ar 6:=U _ (F (H (I lW))) (Z (I (H (I lW))) xl)
lemma Cn:X 53435633664 ar 6:=U _ (G (F (I lW))) (Z (H (F (I lW))) xm)
lemma xo:X pX az 8:=O (F (F (I lW))) (E (Z (F (H (G lV))) vC) (E (Z (F (H (G lV))) xn) (E (Z (I (H (G lV))) vJ) (E (Z (I (H (G lV))) Cn) (E (Z (I (H (G lV))) vK) J))))) (by decide +kernel)
lemma Co:X 687868480 aj 4:=U _ (I (F (I lW))) (Z (I (I (F lV))) xe)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:((((((((((chkTr (unpackSw 0x11e0920cc02405841938d3c746431f35329d21925d2de1a31d789b81f8597d559c51b55d5de4994dd71a699) 553785408 mq aj aF)&&(checkNodeS nD 1879216704 60280605696 je lg 0x9658e3962961 10 eA))&&(chkKill nD 10 14 az))&&(chkTr (unpackSw oD) k8 nD aS bQ))&&((((bQ.all (fun a=>az.contains a))&&(chkKill k8 10 14 aS))&&(chkTr (unpackSw 0x6988130972143968d915d2da45c7c704b34a88140484d) oE mv af bd))&&(chkTr (unpackSw 0x5d755775d6dd2cb24b8e38631450c54513d1) nE oE af bR)))&&((((bR.all (fun a=>af.contains a))&&(chkTr (unpackSw 0xe05008f0cd1111521881ca3103504944d661a65c7a07e2) 57358 qW ac bh))&&(chkTr (unpackSw 0xe18230849461a7a00481ce08f20f0d02501112911522d2) mw lx ah bu))&&(chkTr (unpackSw 0x7c230f61b49518978302140f71b5952898a110344f75b5d52c98c3161844) qX mw ah bS)))&&((((bS.all (fun a=>ah.contains a))&&(checkNodeS lJ 2147532806 12884910088 ns oF 141474 7 eB))&&(chkTr (unpackSw 0x10f0920d115000e04d4153983d74563143532962172582d51941d38a18248647a071b69e6de61a) mB lJ aT bw))&&(bw.all (fun a=>an.contains a))))&&(((((((chkTr (unpackSw 0x2e02a21df2631a12244544163533d73153988df7e175a71c65961b5c25844c1545483506143104043003) qY lJ aT bw)&&(chkTr (unpackSw 0x11208d0ce15100f05042439f3e04633213622a421f2602e31a11e259851355471e6996da) oG mq ac aF))&&(chkTr (unpackSw 0x6514d21d07cd04f6234a41a202159e29c11b2d615539069c51620a82208a244) om mw ac bS))&&(chkTr (unpackSw 0x1200820ce14801405a42139a3da44931535b2a42082481981de8208607977dd59d51b55a5de49a4dc69c61a) 40802344960 pW ah a4))&&((((chkTr (unpackSw 0x2da2941a024220e7186246c669289384180d545511090) lq nh ah a2)&&(chkTr (unpackSw 0x35465431361341570f59b2898a110345875839b6953d66d6) nF lq ah bT))&&(bT.all (fun a=>ah.contains a)))&&(checkNodeS pY 3229765632 38656548864 ja lR 562968803 8 eC)))&&((((chkTr (unpackSw 0x8b0dd1630110573873d945f35325b2e11d585e7d855a) 37590284480 pY aT ck)&&(ck.all (fun a=>an.contains a)))&&(checkNodeS jR nj m3 jb mu 8792227 10 eD))&&(aT.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x11808c0de0120644153893db44c30936129620a25c2de19b1e289381b8598de79c7dc51655d49d4dd6996da) oH jR aA c8)&&(c8.all (fun a=>aT.contains a)))&&(checkNodeS j8 on nG jZ 32 33 12 eE))&&(chkTr (unpackSw 0xc23ce2a32212602e419f1e25546da) oI ny az aL))))&&(((((((chkTr (unpackSw 0x51b6898035dc74a8c41622d64504da6487c259d70b8855596c78410df2533cd781) t6 oI aB bU)&&(bU.all (fun a=>az.contains a)))&&(chkTr (unpackSw 0x75971c65c6db2c11862841c524320244d4103503cf8d37988967d78558145954d6103044) oa ks aB aL))&&(checkNodeS t7 516 12888047880 4095 32 32 5 eF))&&((((chkTr (unpackSw 0x1e22162c429019c8148c288e79a5c358f49b11201e31d) 12061568 t7 al c9)&&(c9.all (fun a=>ae.contains a)))&&(chkTr (unpackSw mC) 166440 mq al aF))&&(chkTr (unpackSw nH) ob mq al aF)))&&((((chkTr (unpackSw 0x7c28038c6885844781) 2622090 lH ae aQ)&&(chkTr (unpackSw 0x10a09016201605c40946131535b28c2212622e41981de8a47977dd5984d971e) 2860 pW al a4))&&(chkTr (unpackSw 0x1c42222d629c1907c38d589b78f4c659e49211a00e35a39b45e41d3dc31d719) r8 kK al aN))&&(chkTr (unpackSw nl) 57358 qW ad bh)))&&((((chkTr (unpackSw 0x1c42c62422032851810501520ce08f11100d65c3504d67e2) 167813130 o3 ad bq)&&(checkNodeS BA 268435474 33555584 511 0 0 3 []))&&(chkTr (unpackSw 0x1d47d425685629571b1038895a140f2e175b1438d55c944f193793) 102236166 BA aw da))&&(da.all (fun a=>aw.contains a)))))&&(((((((checkNodeS ni 67158022 BB j7 oF 145570 7 eG)&&(aw.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x2e329d1dd25718521146441e3633d83063a48df8997c585378180674671b6466d56036815c55864c15414825031421030c1) pw ni aB db))&&(db.all (fun a=>aw.contains a)))&&((((chkTr (unpackSw 0x2e229c1c419021646341d3453dc31d39789e7c679e8187196416935934c3101) qZ kK al aN)&&(checkNodeS lE 8569382 3680648 je kJ 0x8e28e59659648a2 10 eH))&&(aB.all (fun a=>al.contains a)))&&(aB.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x10b09d0d114b02305740939b3db45d32135528a21c25b2dc1a21d689c81e85d8db79b7d859651a55a5da49a6996de) kW lE bi dc)&&(dc.all (fun a=>aB.contains a)))&&(checkNodeS j8 on nG jZ 32 33 12 eI))&&(chkTr (unpackSw 0x11008d0ce15100f05242239f3e04633213642a421f2632e01a11e25965135545d471c6996da75a) 11811205120 mq ac aF)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cp:X 553785408 aj 4:=U _ (G (G (G lX))) (Z (G (F (F lW))) pI)
lemma vL:X nD az 10:=O (H (G (G lX))) (E xo (E (Z (I (H (G lV))) vJ) (E uS (E (Z (F (H (G lV))) Co) (E (Z (I (H (G lV))) xm) (E (Z (I (H (G lV))) xl) (E (Z (F (H (G lV))) Cp) (E (Z (I (H (G lV))) zf) J)))))))) (by decide +kernel)
lemma LT:T ja az 14 [63,pB,lG,kk,kf,jP,jq,jx,jp,jj]:=killP (F (G (G lX))) vL
lemma zy:X k8 aS 10:=U _ (I (G (G lX))) (Z (G (H (G lX))) vL)
lemma LU:T ja aS 14 [63,pB,lG,q9,kf,jP,jq,jx,jp,jj]:=killP (H (H (G lX))) zy
lemma uU:X oE af 6:=U _ (F (H (G lX))) (Z (H (F (H lU))) uO)
lemma xr:X nE af 6:=U _ (I (H (G lX))) (Z (G (F (G lX))) uU)
lemma vM:X 57358 ac 4:=U _ (H (F (G lX))) (Z (F (F (F lW))) sY)
lemma uV:X mw ah 4:=U _ (F (F (G lX))) (Z (F (H (F lW))) vI)
lemma uW:X qX ah 4:=U _ (I (F (G lX))) (Z (G (I (G lX))) uV)
lemma vN:X lJ an 7:=O (H (I (G lX))) (E (Z (F (F (I lU))) vM) (E (Z (I (F (I lU))) w8) (E (Z (I (F (I lU))) uW) J))) (by decide +kernel)
lemma Cq:X mB aT 7:=U _ (F (I (G lX))) (Z (I (I (G lX))) vN)
lemma zB:X qY aT 7:=U _ (G (G (H lX))) (Z (I (I (G lX))) vN)
lemma xp:X oG ac 4:=U _ (H (G (H lX))) (Z (G (F (F lW))) pI)
lemma rE:X om ac 4:=U _ (F (G (H lX))) (Z (G (I (G lX))) uV)
lemma zz:X 40802344960 ah 4:=U _ (I (G (H lX))) (Z (F (G (H lW))) sn)
lemma vO:X lq ah 6:=U _ (G (H (H lX))) (Z (I (H (H lU))) tk)
lemma xq:X nF ah 6:=U _ (H (H (H lX))) (Z (F (H (H lX))) vO)
lemma zA:X pY an 8:=O (I (H (H lX))) (E (Z (F (F (I lU))) qI) (E (Z (F (F (I lU))) xp) (E (Z (F (F (I lU))) rE) (E (Z (I (F (I lU))) zz) (E (Z (I (F (I lU))) xq) J))))) (by decide +kernel)
lemma Cr:X 37590284480 aT 8:=U _ (G (F (H lX))) (Z (H (F (H lX))) zA)
lemma xt:X jR aT 10:=O (F (F (H lX))) (E (Z (I (F (H lX))) xr) (E Cq (E zB (E Cr J)))) (by decide +kernel)
lemma zC:X oH aA 10:=U _ (G (I (H lX))) (Z (H (I (H lX))) xt)
lemma DO:T j8 aA 12 []:=N (F (I (H lX))) (E zC J) (by decide +kernel)
lemma vQ:X oI az 7:=U _ (I (I (H lX))) (Z (H (F (G lV))) uS)
lemma Cw:X t6 aB 7:=U _ (G (G (F lX))) (Z (H (G (F lX))) vQ)
lemma Cx:X oa aB 7:=U _ (F (G (F lX))) (Z (I (F (G lV))) rC)
lemma Cs:X t7 ae 5:=O (I (G (F lX))) (E vD J) (by decide +kernel)
lemma Cy:X 12061568 al 5:=U _ (G (H (F lX))) (Z (H (H (F lX))) Cs)
lemma Cz:X 166440 al 4:=U _ (F (H (F lX))) (Z (G (F (F lW))) pI)
lemma CA:X ob al 4:=U _ (I (H (F lX))) (Z (G (F (F lW))) pI)
lemma zE:X 2622090 ae 4:=U _ (G (F (F lX))) (Z (F (H (H lV))) ro)
lemma CB:X 2860 al 4:=U _ (H (F (F lX))) (Z (F (G (H lW))) sn)
lemma CC:X r8 al 6:=U _ (F (F (F lX))) (Z (H (G (I lW))) rp)
lemma ts:X 57358 ad 4:=U _ (I (F (F lX))) (Z (F (F (F lW))) sY)
lemma Cu:X 167813130 ad 4:=U _ (G (I (F lX))) (Z (I (F (H lU))) sV)
lemma Ct:X BA aw 3:=O (H (I (F lX))) J (by decide +kernel)
lemma Cv:X 102236166 aw 3:=U _ (F (I (F lX))) (Z (I (I (F lX))) Ct)
lemma zD:X ni aw 7:=O (G (G (I lX))) (E (Z (H (G (I lX))) ts) (E (Z (H (G (I lX))) Cu) (E Cv J))) (by decide +kernel)
lemma CD:X pw aB 7:=U _ (F (G (I lX))) (Z (I (G (I lX))) zD)
lemma CE:X qZ al 6:=U _ (G (H (I lX))) (Z (H (G (I lW))) rp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:X lE aB 10:=O (H (H (I lX))) (E Cw (E Cx (E (Z (F (H (I lX))) Cy) (E (Z (F (H (I lX))) Cz) (E (Z (F (H (I lX))) CA) (E (Z (I (H (I lX))) zE) (E (Z (F (H (I lX))) CB) (E (Z (F (H (I lX))) CC) (E CD (E (Z (F (H (I lX))) CE) J)))))))))) (by decide +kernel)
lemma zG:X kW bi 10:=U _ (G (F (I lX))) (Z (H (F (I lX))) zF)
lemma DM:T j8 bi 12 kI:=N (F (F (I lX))) (E zG J) (by decide +kernel)
lemma zH:X 11811205120 ac 4:=U _ (I (F (I lX))) (Z (G (F (F lW))) pI)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:((((((((((chkTr (unpackSw 0x2d22911ce25018d20f) pZ kK ac aN)&&(chkTr (unpackSw 0x1ce2d125021228f18d1450856547576d669871561344f3915d55178e3823) ng n7 ac a8))&&(chkTr (unpackSw t8) qF ng ac cl))&&(cl.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw oJ) p0 kR INP_ALL bG)&&(checkNodeS jG pg oK jb jk 38160451808 9 eJ))&&(checkNodeS ob 49668 264 255 0 0 4 []))&&(chkTr (unpackSw 0x11008f0d115200d04e41c39b3dd45e31935a2962152572d81931d489c81b85d8de7997da) r9 ob ac aP)))&&((((aP.all (fun a=>ad.contains a))&&(chkTr (unpackSw oL) qG r9 ac cm))&&(cm.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x2d228e1d125018f20d8de89a7dd85c79b8195c65824c5544483501) oc kK ac aN)))&&((((chkTr (unpackSw oL) oo oc ac dd)&&(dd.all (fun a=>ac.contains a)))&&(checkNodeS pN 805470720 167849088 j7 32 32 7 eK))&&(chkTr (unpackSw 0x1d42d52572182961930541580d609511701364e74f6d169271060d5d55578e1863) sc pN ac aY)))&&(((((((aY.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0x11008f0d115200d04e28a8a259671c) mq mq ac aF))&&(chkTr (unpackSw 0x2d12921ce25018d20f8e375d5d7145) pO o4 ac br))&&(chkTr (unpackSw 0x55c4995de59d51b4da6c4601746705683642) 402751512 pO ac bV))&&((((bV.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x1170980d61550130543922972152562d81931d48978188568d57937d469e) mi mq af aF))&&(chkTr (unpackSw 0x55148d50f4ce5905d20c524b8636dd) mi mi ac bv))&&(bv.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x40e38e5444815c65825054c36c46017467036826458a0820288208) q0 mi ac bj)&&(bj.all (fun a=>ac.contains a)))&&(checkNodeS nm 12746802 2695176 j7 oF 141472 7 eL))&&(chkTr (unpackSw pG) sd nm ac bx)))&&((((bx.all (fun a=>ac.contains a))&&(checkNodeS kW se sf je kJ 0x8649249248628a4 9 eM))&&(checkNodeS t9 3758231616 34410080384 ja 32 32 8 eN))&&(chkTr (unpackSw 0x10a0a20dc15001c0564093a13db46132235528822025a2d51961d489481485d8e079a7d759555e5d449b71e69a6d9) 6123543 t9 ap de))))&&(((((((de.all (fun a=>az.contains a))&&(checkNodeS jc lz k9 je 32 32 9 eO))&&(chkTr (unpackSw 0x2d22911ce25018f20d8c68857c284478380161b495) lJ kK ac aN))&&(chkTr (unpackSw 0x1ce2122d129024f18d8248e38a24ce5115d058f55248d04e09014f1120d100d69e75d71c) 6442475904 lH ac aQ))&&((((checkNodeS ly 49684 66824 ns 0 0 6 [])&&(chkTr (unpackSw 0x10214200240e44e30e2882c81888a08e07a05945d449471a75a61a) r8 ly ak bW))&&(bW.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x2118f30949561b7830601ce0e22501232911642d2) qX lx ag bu)))&&((((checkNodeS mD 2147533318 12884910472 ja mu 9312481 8 eP)&&(ak.all (fun a=>ac.contains a)))&&(ak.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1cb2cb7d78158d48988567934d85d704514535145165d75d) k5 mD ak cn)))&&((((cn.all (fun a=>ak.contains a))&&(chkTr (unpackSw px) mE k5 ak bz))&&(bz.all (fun a=>ak.contains a)))&&(checkNodeS jc lz k9 je 32 32 9 b8))))&&(((((((checkNodeS nI 3221225570 34359740545 ns 0 0 5 [])&&(chkTr (unpackSw 0x1ce2d129218d25020f64e75271160d6d068f8e34ce5d159248d55050f145) nJ nI INP_ALL co))&&(chkTr (unpackSw 0x2918912508502d28d21ce7ce20f80f18d78d) ng o2 INP_ALL cb))&&(chkTr (unpackSw 0x3d73164584133953545534976dd61d0e302216411f0a106085f7a324b18b) 20406153216 ng INP_ALL bE))&&((((chkTr (unpackSw 0x74d61271164e6d068f2d31982971d42562158c17868857c2844803) 798723 nv ac aW)&&(chkTr (unpackSw 0xe04d08f0d011115218849461a7a0) qW qW ac bh))&&(chkTr (unpackSw 0x10d08f0d115001204e4123cd2872472c789f85f8df5935535d37196d9759) 86037 mq ac aF))&&(chkTr (unpackSw kS) sg ly ad aM)))&&((((chkTr (unpackSw 0x1104d08f0ce1101521971d32152542962d83103514964d761d65d6dd7a37e3863) y5 sg ac bX)&&(bX.all (fun a=>ad.contains a)))&&(checkNodeS jc lz k9 je oq 0x248629249248e49248e2 9 eQ))&&(chkTr (unpackSw 0x4483023e039a4142c718125f2191c22938d978386181b7da8951410d909e1185d355551d6db) nK mz ah bN)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma vR:X pZ ac 6:=U _ (G (G (G lY))) (Z (H (G (I lW))) rp)
lemma so:X ng ac 6:=U _ (H (G (G lY))) (Z (I (G (H lU))) tj)
lemma sp:X qF ac 6:=U _ (F (G (G lY))) (Z (I (G (G lY))) so)
lemma rf:X p0 INP_ALL 5:=U _ (G (H (G lY))) (Y 1637 pH)
lemma rs:X jG ac 9:=O (H (H (G lY))) (E re (E (Y 4091 pH) (E zH (E vR (E sp (E (Y 4091 rf) J)))))) (by decide +kernel)
lemma rr:X ob ad 4:=O (F (H (G lY))) J (by decide +kernel)
lemma uX:X r9 ac 4:=U _ (I (H (G lY))) (Z (G (F (G lY))) rr)
lemma uY:X qG ac 4:=U _ (H (F (G lY))) (Z (F (F (G lY))) uX)
lemma vS:X oc ac 6:=U _ (I (F (G lY))) (Z (H (G (I lW))) rp)
lemma tu:X oo ac 6:=U _ (G (I (G lY))) (Z (H (I (G lY))) vS)
lemma xu:X pN ar 7:=O (F (I (G lY))) (E xl J) (by decide +kernel)
lemma rG:X sc ac 7:=U _ (I (I (G lY))) (Z (G (G (H lY))) xu)
lemma vV:X mq ac 4:=U _ (H (G (H lY))) (Z (G (F (F lW))) pI)
lemma vT:X pO ac 4:=U _ (F (G (H lY))) (Z (G (F (I lU))) vy)
lemma CF:X 402751512 ac 4:=U _ (I (G (H lY))) (Z (G (H (H lY))) vT)
lemma vU:X mi af 4:=U _ (H (H (H lY))) (Z (G (F (F lW))) pI)
lemma rF:X mi ac 4:=U _ (F (H (H lY))) (Z (I (H (H lY))) vU)
lemma xv:X q0 ac 4:=U _ (G (F (H lY))) (Z (H (F (H lY))) rF)
lemma sq:X nm ac 7:=O (F (F (H lY))) (E so (E rF (E xv J))) (by decide +kernel)
lemma tv:X sd ac 7:=U _ (I (F (H lY))) (Z (G (I (H lY))) sq)
lemma sG:X kW ac 9:=O (H (I (H lY))) (E uY (E so (E tu (E rG (E sX (E vV (E vM (E vT (E CF (E tv J)))))))))) (by decide +kernel)
lemma CG:X t9 az 8:=O (F (I (H lY))) (E vQ J) (by decide +kernel)
lemma xw:X 6123543 ap 8:=U _ (I (I (H lY))) (Z (G (G (F lY))) CG)
lemma CP:T jc ap 9 []:=N (H (G (F lY))) (E xw J) (by decide +kernel)
lemma vW:X lJ ac 6:=U _ (F (G (F lY))) (Z (H (G (I lW))) rp)
lemma CH:X 6442475904 ac 4:=U _ (I (G (F lY))) (Z (F (H (H lV))) ro)
lemma xx:X ly ak 6:=O (G (H (F lY))) J (by decide +kernel)
lemma CI:X r8 ak 6:=U _ (H (H (F lY))) (Z (F (H (F lY))) xx)
lemma zI:X qX ag 4:=U _ (I (H (F lY))) (Z (F (H (F lW))) vI)
lemma xy:X mD ak 8:=O (G (F (F lY))) (E (Z (H (F (F lY))) vW) (E (Z (H (F (F lY))) CH) (E CI (E (Z (F (F (F lY))) zI) J)))) (by decide +kernel)
lemma sZ:X k5 ak 8:=U _ (I (F (F lY))) (Z (G (I (F lY))) xy)
lemma vX:X mE ak 8:=U _ (H (I (F lY))) (Z (F (I (F lY))) sZ)
lemma CN:T jc ak 9 k6:=N (I (I (F lY))) (E vX J) (by decide +kernel)
lemma tw:X nI INP_ALL 5:=O (G (G (I lY))) J (by decide +kernel)
lemma qJ:X nJ INP_ALL 5:=U _ (H (G (I lY))) (Y 2275 tw)
lemma pb:X ng INP_ALL 5:=U _ (F (G (I lY))) (Y 1675 rc)
lemma ps:X 20406153216 INP_ALL 5:=U _ (I (G (I lY))) (Y 1677 pb)
lemma xz:X 798723 ac 4:=U _ (G (H (I lY))) (Z (H (G (F lU))) vw)
lemma vZ:X qW ac 4:=U _ (H (H (I lY))) (Z (F (F (F lW))) sY)
lemma xA:X 86037 ac 4:=U _ (F (H (I lY))) (Z (G (F (F lW))) pI)
lemma vY:X sg ad 6:=U _ (I (H (I lY))) (Z (I (G (I lW))) rq)
lemma tx:X y5 ac 6:=U _ (G (F (I lY))) (Z (H (F (I lY))) vY)
lemma CL:T jc an 9 kn:=N (F (F (I lY))) (E (Z (F (F (I lU))) sp) (E (Y 3963 qJ) (E (Z (F (F (I lU))) qI) (E (Z (F (F (I lU))) rd) (E (Z (F (F (I lU))) rE) (E (Y 3963 ps) (E (Z (F (F (I lU))) xz) (E (Z (F (F (I lU))) uY) (E (Z (F (F (I lU))) vZ) (E (Z (F (F (I lU))) xA) (E (Z (F (F (I lU))) tx) (E vx (E (Z (I (F (I lU))) uW) J))))))))))))) (by decide +kernel)
lemma ty:X nK ah 8:=U _ (I (F (I lY))) (Z (G (F (F lV))) re)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:((((((((((chkTr (unpackSw 0x35165d4e31cb7d704531261e4a418c798006521562) mj nK au bo)&&(bo.all (fun a=>ah.contains a)))&&(checkNodeS jc lz k9 je oM 0x8229249248e49248e2 9 eR))&&(aA.all (fun a=>au.contains a)))&&((((chkTr (unpackSw 0x31245140e38e5444865c55825014c36e262476372069f6610051421030827a38e08a182018c2cb288208) mw r9 ac cm)&&(checkNodeS jc lz k9 je le 0x249249239248a2 9 eS))&&(ac.all (fun a=>a==jj||aA.contains a)))&&(jO.all (fun r=>nY.contains r))))&&((((ac.all (fun a=>a==jq||an.contains a))&&(jN.all (fun r=>ph.contains r)))&&(ac.all (fun a=>a==jx||ak.contains a)))&&(kn.all (fun r=>sh.contains r))))&&((((ac.all (fun a=>a==jP||ap.contains a))&&(chkTr (unpackSw 0x21508f29671c1108a258a4041d404e19300d2d8152) k5 k5 aI bz))&&(chkTr (unpackSw 0x55a49450e4c25a05c83db30e3434214490d900211f14725d1a02211df2a32e385c79a81b7d989c8dd6de61a) nL k5 ap cN))&&(cN.all (fun a=>aI.contains a))))&&(((((((checkNodeS j4 pj oN jb 32 32 9 df)&&(chkTr (unpackSw 0x21169008d81250e2a372211f8a45a04122620d985e55a1e465e0477cc4e435219f7864868d8) nL k5 ak bz))&&(chkTr (unpackSw 0x1cc65e7d28ce89178d85080f4ce5d259148d55050f046352) wU nI INP_ALL co))&&(chkTr (unpackSw 0x31018a7a200449661c) qZ wU INP_ALL cO))&&((((chkTr (unpackSw 0x1cb20b05d15e0dc09a11b01965b69d3513914d75177e3823) n9 qZ INP_ALL eT)&&(chkTr (unpackSw 0x1d464e0547d42576d10cb8455633dd2a31172d574f1498c35e145b22109519360d013793) oc n9 INP_ALL dg))&&(chkTr (unpackSw 0x5216835e47464e36457d705d1cb3515626c449f601) lJ oc INP_ALL dh))&&(chkTr (unpackSw oA) kD n9 INP_ALL dg)))&&((((chkTr (unpackSw 0x20c3924c25445065855c348169e824) ly kD INP_ALL eU)&&(chkTr (unpackSw kS) sg ly INP_ALL cp))&&(chkTr (unpackSw nl) r8 sg INP_ALL eV))&&(chkTr (unpackSw 0x44f30f2c91898e17a11430035d549575b61b) pQ nt INP_ALL ca)))&&((((chkTr (unpackSw 0x4e45e056249f5a35216467426c46017056831cc352) oz ld INP_ALL bH)&&(checkNodeS mD 2147533318 12884910472 ja mu 8788065 7 eW))&&(chkTr (unpackSw 0x1230a00e416102205f42339f3e14603243622972142582d51961d38978138558d47987d669a6de75a61a) mF mD INP_ALL di))&&(chkTr (unpackSw od) sP mF INP_ALL bY))))&&(((((((chkTr (unpackSw 0x1905a09b0dc11d15e19f1e02212622a32e4) ua sP INP_ALL cP)&&(chkTr (unpackSw 0x74f61170d6526ce6902c918b1c924945034f8e17a37e18615d54974d55551430050430c3) 352407552 pM ac bP))&&(chkTr (unpackSw tX) 391999488 sc ac cq))&&(cq.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x20c8244da51e5db59d55c49908635a39b45e41d3dc31969e) wV mF INP_ALL bY)&&(chkTr (unpackSw 0x1919d31c49e61a79b05c1d13504d26507cf09b2233a25246a20d024554611d41d58c15e45e) nL wV INP_ALL eX))&&(chkTr (unpackSw 0x1170960d51580130543902972152562d81931d482251669c) 22554169344 kR INP_ALL bG))&&(chkTr (unpackSw 0x65461371775839069651c20a822084) kE nK ah bo)))&&((((aC.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x28824718940e3cd30f8de89a7dd85979b81c7587146576d36156965941020c1003) p3 j6 bA a3))&&(checkNodeS kE wW ub j7 32 32 8 dj))&&(chkTr (unpackSw 0x2881ca24718945e41a35c3d931b39d8de89c7d985b79d81a7587146566d36156975954d55554951020440c1003) p3 j6 a1 a3)))&&((((chkTr (unpackSw 0x2e42a31df2601a12224644233613df3223a08d88977d38547958167587176546d66136954d35534950410c1003) 45801971712 ld ai a9)&&(chkTr (unpackSw 0x1df2e42a21a026122365971c6db8a18614cd5d259048e54f51104e15210f00d0d109034d) lq nh ai a2))&&(checkNodeS kE wW ub j7 n6 tY 8 eY))&&(ai.all (fun a=>a==jj||a1.contains a)))))&&(((((((ai.all (fun a=>a==jp||bA.contains a))&&(ai.all (fun a=>a==jq||aC.contains a)))&&(chkTr (unpackSw 0x2cd28e1d225019120f45134d8d38947d88567978157577186536d66146955d45934d3141102041) uc kE af cr))&&(cr.all (fun a=>ai.contains a)))&&((((chkTr (unpackSw 0x5d775d2cb8e3145451) nM uc af dk)&&(dk.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x1d524f2a12c319b35642244431c5a05c249a12401e71f) p4 nM ah cs))&&(cs.all (fun a=>af.contains a))))&&((((checkNodeS j4 pj oN jb lC vs 9 eZ)&&(checkNodeS j4 pj oN jb lC vs 9 e0))&&(checkNodeS j4 pj oN jb kJ 0x8e1863924924921 9 e1))&&(chkTr (unpackSw 0x1180920e400c05e41338d3df44c3073592942192602de1881da8978138578d87947dd59551a5535de4994db7196da) mG ly aj aM)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma xB:X mj au 8:=U _ (G (G (G lZ))) (Z (H (G (G lZ))) ty)
lemma CJ:T jc aA 9 jN:=N (F (G (G lZ))) (E (Z (H (F (F lU))) sp) (E (Y 3067 qJ) (E (Z (H (F (F lU))) qI) (E (Z (H (F (F lU))) rd) (E (Z (H (F (F lU))) rE) (E (Y 3067 ps) (E (Z (H (F (F lU))) xz) (E (Z (H (F (F lU))) uY) (E (Z (H (F (F lU))) vZ) (E (Z (H (F (F lU))) xA) (E (Z (H (F (F lU))) tx) (E (Z (I (G (G lZ))) xB) J)))))))))))) (by decide +kernel)
lemma xC:X mw ac 4:=U _ (G (H (G lZ))) (Z (F (F (G lY))) uX)
lemma CK:T jc ac 9 jO:=N (H (H (G lZ))) (E sp (E tx (E rd (E rE (E (Y 4091 ps) (E xC (E uY (E xA (E vZ J))))))))) (by decide +kernel)
lemma CM:T jc ac 9 jN:=B jj (F (H (G lZ))) CJ (rootFree_reqMono (I (H (G lZ))) CK)
lemma CO:T jc ac 9 kn:=B jq (G (F (G lZ))) CL (rootFree_reqMono (H (F (G lZ))) CM)
lemma CQ:T jc ac 9 k6:=B jx (F (F (G lZ))) CN (rootFree_reqMono (I (F (G lZ))) CO)
lemma CR:T jc ac 9 []:=B jP (G (I (G lZ))) CP CQ
lemma rP:X jc ac 9:=subRefuteFrom_of_rootFree CR
lemma v0:X k5 aI 8:=U _ (H (I (G lZ))) (Z (F (I (F lY))) sZ)
lemma xD:X nL ap 8:=U _ (F (I (G lZ))) (Z (I (I (G lZ))) v0)
lemma C9:T j4 ap 9 []:=N (G (G (H lZ))) (E xD J) (by decide +kernel)
lemma xE:X nL ak 8:=U _ (H (G (H lZ))) (Z (F (I (F lY))) sZ)
lemma C7:T j4 ak 9 k6:=N (G (G (H lZ))) (E xE J) (by decide +kernel)
lemma sr:X wU INP_ALL 5:=U _ (F (G (H lZ))) (Y 2275 tw)
lemma ss:X qZ INP_ALL 5:=U _ (I (G (H lZ))) (Y 2247 sr)
lemma zJ:X n9 INP_ALL 5:=U _ (G (H (H lZ))) (Y 2695 ss)
lemma v2:X oc INP_ALL 5:=U _ (H (H (H lZ))) (Y 3606 zJ)
lemma xF:X lJ INP_ALL 5:=U _ (F (H (H lZ))) (Y 1820 v2)
lemma qw:X kD INP_ALL 5:=U _ (I (H (H lZ))) (Y 3606 zJ)
lemma pJ:X ly INP_ALL 5:=U _ (G (F (H lZ))) (Y 3598 qw)
lemma zK:X sg INP_ALL 5:=U _ (H (F (H lZ))) (Y 1799 pJ)
lemma su:X r8 INP_ALL 5:=U _ (F (F (H lZ))) (Y 455 zK)
lemma zL:X pQ INP_ALL 5:=U _ (I (F (H lZ))) (Y 2726 rn)
lemma xG:X oz INP_ALL 5:=U _ (G (I (H lZ))) (Y 2842 sT)
lemma rH:X mD INP_ALL 7:=O (H (I (H lZ))) (E xF (E su (E zL (E xG J)))) (by decide +kernel)
lemma qK:X mF INP_ALL 7:=U _ (F (I (H lZ))) (Y 935 rH)
lemma rI:X sP INP_ALL 7:=U _ (I (I (H lZ))) (Y 2283 qK)
lemma rg:X ua INP_ALL 7:=U _ (G (G (F lZ))) (Y 1359 rI)
lemma xJ:X 352407552 ac 4:=U _ (H (G (F lZ))) (Z (F (I (F lW))) vK)
lemma tz:X 391999488 ac 7:=U _ (F (G (F lZ))) (Z (I (G (F lZ))) rG)
lemma xH:X wV INP_ALL 7:=U _ (G (H (F lZ))) (Y 2283 qK)
lemma uZ:X nL INP_ALL 7:=U _ (H (H (F lZ))) (Y 499 xH)
lemma qL:X 22554169344 INP_ALL 5:=U _ (F (H (F lZ))) (Y 1637 pH)
lemma xI:X kE ah 8:=U _ (I (H (F lZ))) (Z (H (G (G lZ))) ty)
lemma C0:T kE aC 8 []:=rootFree_of_subRefuteFrom _ (Z (G (F (F lZ))) xI)
lemma CS:X p3 bA 7:=U _ (H (F (F lZ))) (Z (H (I (F lU))) tn)
lemma CY:T kE bA 8 jl:=N (F (F (F lZ))) (E CS J) (by decide +kernel)
lemma CT:X p3 a1 7:=U _ (I (F (F lZ))) (Z (H (I (F lU))) tn)
lemma CW:T kE a1 8 jB:=N (F (F (F lZ))) (E CT J) (by decide +kernel)
lemma CU:X 45801971712 ai 6:=U _ (G (I (F lZ))) (Z (H (H (H lU))) uN)
lemma CV:X lq ai 6:=U _ (H (I (F lZ))) (Z (I (H (H lU))) tk)
lemma CX:T kE ai 8 jn:=N (F (I (F lZ))) (E CU (E CV J)) (by decide +kernel)
lemma CZ:T kE ai 8 jB:=B jj (I (I (F lZ))) CW (rootFree_reqMono (I (H (H lW))) CX)
lemma C1:T kE ai 8 jl:=B jp (G (G (I lZ))) CY (rootFree_reqMono (H (F (H lW))) CZ)
lemma C2:T kE ai 8 []:=B jq (H (G (I lZ))) C0 C1
lemma zM:X kE ai 8:=subRefuteFrom_of_rootFree C2
lemma v3:X uc af 8:=U _ (F (G (I lZ))) (Z (I (G (I lZ))) zM)
lemma v4:X nM af 8:=U _ (G (H (I lZ))) (Z (H (H (I lZ))) v3)
lemma xK:X p4 ah 8:=U _ (F (H (I lZ))) (Z (I (H (I lZ))) v4)
lemma C5:T j4 an 9 kn:=N (G (F (I lZ))) (E (Y 3963 rg) (E (Z (F (F (I lU))) xJ) (E (Z (F (F (I lU))) uX) (E (Z (F (F (I lU))) qI) (E (Z (F (F (I lU))) rd) (E (Z (F (F (I lU))) rE) (E (Y 3963 ps) (E (Z (F (F (I lU))) tz) (E (Y 3963 uZ) (E (Y 3963 qL) (E (Z (I (F (I lU))) xK) J))))))))))) (by decide +kernel)
lemma C3:T j4 aA 9 jN:=N (H (F (I lZ))) (E (Y 3067 rg) (E (Z (H (F (F lU))) xJ) (E (Z (H (F (F lU))) uX) (E (Z (H (F (F lU))) qI) (E (Z (H (F (F lU))) rd) (E (Z (H (F (F lU))) rE) (E (Y 3067 ps) (E (Z (H (F (F lU))) tz) (E (Y 3067 uZ) (E (Y 3067 qL) (E (Z (I (G (G lZ))) xB) J))))))))))) (by decide +kernel)
lemma C4:T j4 ac 9 jO:=N (F (F (I lZ))) (E (Y 4091 rg) (E xJ (E uX (E qI (E rd (E rE (E (Y 4091 ps) (E tz (E (Y 4091 uZ) (E (Y 4091 qL) J)))))))))) (by decide +kernel)
lemma C6:T j4 ac 9 jN:=B jj (F (H (G lZ))) C3 (rootFree_reqMono (I (H (G lZ))) C4)
lemma C8:T j4 ac 9 kn:=B jq (G (F (G lZ))) C5 (rootFree_reqMono (H (F (G lZ))) C6)
lemma Da:T j4 ac 9 k6:=B jx (F (F (G lZ))) C7 (rootFree_reqMono (I (F (G lZ))) C8)
lemma Db:T j4 ac 9 []:=B jP (G (I (G lZ))) C9 Da
lemma rQ:X j4 ac 9:=subRefuteFrom_of_rootFree Db
lemma Dd:X mG aj 6:=U _ (I (F (I lZ))) (Z (I (G (I lW))) rq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:((((((((((chkTr (unpackSw 0x1180920e400c05e41338d3df44c3073592972132632d81971dd8958178578d87937db5965134dc71c6996d9) nN mq aj aF)&&(chkTr (unpackSw 0x1110920ce14f01004d3cd30e2a32242602e11a21df85f7a051855449469e6da61a) 36507361314 ob ac aP))&&(chkTr (unpackSw 0x1060920e414c01805e41838d3df44731335928c2182631971dd8978138538d87957db5985534dc71e6996d9) 35433615393 mq aj aF))&&(chkTr (unpackSw 0x1d52e128325b18f7d888685e79258255a48e0dd01135a39b45e41d3dc31c6d9) oO lx ag ct))&&((((ct.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x50e69481a0a02083825d27528d21524c264e7c204e59071689c12228a4045446d08440d048d60d78d00d) q0 oO ah bZ))&&(bZ.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x602496db0e18435553cf28971b1038a159540f2c775915f8c15d344d0a1) om q0 ah b2)))&&((((b2.all (fun a=>ah.contains a))&&(checkNodeS os q1 4294975489 qU oF 141474 7 e2))&&(chkTr (unpackSw 0x820c21424233a03e146231f3642082482c88248605145545d469a6da75a) p5 os aq dl))&&(dl.all (fun a=>aC.contains a))))&&((((checkNodeS p6 2155872294 38656278528 ns 0 0 4 [])&&(chkTr (unpackSw 0x2c928975b71b8e18a14ce5cf59248d55051114310345140f) p7 p6 ad cu))&&(cu.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x1180920cc16401e06441338d3c745f31935e2972132572e319d1d889481e8588e079a5955195535de49b4da71b6d9) 9318435 p7 aj cv)))&&(((((((cv.all (fun a=>ad.contains a))&&(checkNodeS pk 36880 65545 511 0 0 3 []))&&(chkTr (unpackSw 0x1200820ce14801405a4243883d244c31835e2a32202642e31971dd8a181a85d8e07957db59d51e55a5db49a4dc71e69c61a) 36516274176 pk INP_ALL bF))&&(chkTr (unpackSw 0x44d2c78c17868448037c28855d3759) 143395 oG ac dm))&&((((dm.all (fun a=>ac.contains a))&&(checkNodeS mH 3229749282 34360532993 j7 le 0x239238238e38e1 8 e3))&&(aq.all (fun a=>aj.contains a)))&&(aq.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x1090950db15502104f4083943da45432028a21625c2db1a21da8a28138598d359c51c55d5dd4994da71b6de) mI mH aw dn)&&(dn.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x59649428a18811008f0d100e15204d8a27a071c61a) oP mI ap dp))&&(dp.all (fun a=>aw.contains a))))&&((((checkNodeS oQ 3221278726 12888842249 jb 32 32 9 dq)&&(chkTr (unpackSw 0x12309f0e216402106038d207513699) oQ oQ ak dr))&&(dr.all (fun a=>ap.contains a)))&&(chkTr (unpackSw oe) p8 kR INP_ALL bG))))&&(((((((checkNodeS ud 49664 30064837888 qU 0 0 3 [])&&(checkNodeS m4 3221226048 8592818304 ns 0 0 4 []))&&(chkTr (unpackSw 0x4e25e05634a459f52165c75c6dd61d1e32e225f1a02a42217d08ce85179288d80f05214d0ce01111008f) p9 m4 INP_ALL b9))&&(chkTr (unpackSw 0x2a35550c36db2618493cf2e44d504365b1c97e134f22119f) 13847808 p9 INP_ALL ds))&&((((chkTr (unpackSw 0x5855045414865c34c22a322225f1a42e11e00810c63903cd31281f86469c6d961e) ue 13847808 INP_ALL e4)&&(checkNodeS oR 49684 30064837896 j7 oF 137376 6 e5))&&(checkNodeS qa 2160066560 51540131840 511 0 0 3 []))&&(chkTr (unpackSw 0x1d42202d428e24219a7d78238ce89184579d4d65055c259054449c04509115010f0d101b34f45131e65c69d75c71c) 6391296 qa INP_ALL dt)))&&((((chkTr (unpackSw 0x4c25445035855c6481) pW 6391296 INP_ALL cN)&&(chkTr (unpackSw 0x4e45e056249f5a15236467426c46017036851cc28935240f) 27917289114 ld INP_ALL bH))&&(chkTr (unpackSw mN) lI kR INP_ALL bG))&&(chkTr (unpackSw m2) ks kR INP_ALL bG)))&&((((chkTr (unpackSw 0x11f0a20e31640210604213a33df4643223602a221f2612e41a31e059351655371969c6d9) 22548578325 pk INP_ALL bF)&&(chkTr (unpackSw 0x10708a0cb14c00904840938b3c744c30a34828a20724789f82285f59351655371969c6d9) 1365 pk INP_ALL bF))&&(chkTr (unpackSw 0x10a08c0cb14700904840b3873ca44930c34828a8a28248df5965185d371c69e759) 1820 pk INP_ALL bF))&&(checkNodeS uf 1073742420 30064772361 j7 lR 579479584 6 e6))))&&(((((((chkTr (unpackSw 0x11008a0e215602205c40f3893e145530a35b29b2082602d419c1da89a81b85a8d779b7dd5955145544944de69c61a) 27917395610 uf INP_ALL e7)&&(checkNodeS qb 2147533334 30064846216 jb ke 2304862726304 8 e8))&&(chkTr (unpackSw 0x11008f0d115200e04d2962152572d81941d38a27a071c61a) oH qb INP_ALL du))&&(chkTr (unpackSw lm) qc ly INP_ALL cp))&&((((chkTr (unpackSw kX) y6 ly INP_ALL cp)&&(checkNodeS 31138633536 1073795648 30064837888 ja 32 32 4 e9))&&(chkTr (unpackSw 0x10308f0c915502105b42138d3c745331f35929f22125f2d71a31dd8a185f8d67dc5955135534de71b6996d9) q2 pk INP_ALL bF))&&(checkNodeS qd 1073795652 12884902153 j7 32 32 6 fa)))&&((((chkTr (unpackSw 0x6547586d6695717613) og pN af aY)&&(chkTr (unpackSw 0x54448451c4e258a5d03c331c39b36140945b0c109905f10715c24721d1e32dd85f81a8da69e) oR og al aY))&&(aY.all (fun a=>af.contains a)))&&(checkNodeS kL wX ug je oq 0x208648619238a28a28a2 8 fb)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma v5:X nN aj 4:=U _ (G (G (G l3))) (Z (G (F (F lW))) pI)
lemma zQ:X 36507361314 ac 4:=U _ (H (G (G l3))) (Z (G (F (G lY))) rr)
lemma xM:X 35433615393 aj 4:=U _ (F (G (G l3))) (Z (G (F (F lW))) pI)
lemma zN:X lx ae 4:=O (G (H (F lW))) J (by decide +kernel)
lemma xL:X oO ag 4:=U _ (I (G (G l3))) (Z (G (H (G l3))) zN)
lemma u0:X q0 ah 4:=U _ (H (H (G l3))) (Z (F (H (G l3))) xL)
lemma zO:X om ah 4:=U _ (I (H (G l3))) (Z (G (F (G l3))) u0)
lemma Dc:X os aC 7:=O (H (F (G l3))) (E (Z (G (F (F lZ))) zO) (E (Z (G (F (F lZ))) uW) (E (Z (G (F (F lZ))) uV) J))) (by decide +kernel)
lemma zR:X p5 aq 7:=U _ (F (F (G l3))) (Z (I (F (G l3))) Dc)
lemma zP:X p6 ad 4:=O (G (I (G l3))) J (by decide +kernel)
lemma u2:X p7 ad 4:=U _ (H (I (G l3))) (Z (F (I (G l3))) zP)
lemma zS:X 9318435 aj 4:=U _ (I (I (G l3))) (Z (G (G (H l3))) u2)
lemma rJ:X pk INP_ALL 3:=O (H (G (H l3))) J (by decide +kernel)
lemma u3:X 36516274176 INP_ALL 3:=U _ (F (G (H l3))) (Y 1605 rJ)
lemma De:X 143395 ac 4:=U _ (I (G (H l3))) (Z (G (H (H l3))) xp)
lemma zT:X mH aq 8:=O (H (H (H l3))) (E (Z (F (H (H l3))) Dd) (E (Z (F (H (H l3))) v5) (E (Z (I (H (H l3))) xp) (E (Z (I (H (H l3))) zQ) (E (Z (F (H (H l3))) xM) (E zR (E (Z (F (H (H l3))) zS) (E (Y 2043 u3) (E (Z (I (H (H l3))) De) J))))))))) (by decide +kernel)
lemma Df:X mI aw 8:=U _ (G (F (H l3))) (Z (H (F (H l3))) zT)
lemma Dg:X oP ap 8:=U _ (F (F (H l3))) (Z (I (F (H l3))) Df)
lemma xN:X oQ ap 9:=O (G (I (H l3))) (E Dg J) (by decide +kernel)
lemma z8:X oQ ak 9:=U _ (H (I (H l3))) (Z (F (I (H l3))) xN)
lemma tB:X p8 INP_ALL 5:=U _ (I (I (H l3))) (Y 1637 pH)
lemma xO:X ud INP_ALL 3:=O (G (G (F l3))) J (by decide +kernel)
lemma rK:X m4 INP_ALL 4:=O (H (G (F l3))) J (by decide +kernel)
lemma s3:X p9 INP_ALL 4:=U _ (F (G (F l3))) (Y 746 rK)
lemma sv:X 13847808 INP_ALL 4:=U _ (I (G (F l3))) (Y 3628 s3)
lemma u4:X ue INP_ALL 4:=U _ (G (H (F l3))) (Y 3342 sv)
lemma u6:X oR INP_ALL 6:=O (H (H (F l3))) (E pJ (E xO (E u4 J))) (by decide +kernel)
lemma rL:X qa INP_ALL 3:=O (F (H (F l3))) J (by decide +kernel)
lemma qx:X 6391296 INP_ALL 3:=U _ (I (H (F l3))) (Y 3240 rL)
lemma rh:X pW INP_ALL 3:=U _ (G (F (F l3))) (Y 1550 qx)
lemma xQ:X 27917289114 INP_ALL 5:=U _ (H (F (F l3))) (Y 2842 sT)
lemma tA:X lI INP_ALL 5:=U _ (F (F (F l3))) (Y 1637 pH)
lemma qy:X ks INP_ALL 5:=U _ (I (F (F l3))) (Y 1637 pH)
lemma xP:X 22548578325 INP_ALL 3:=U _ (G (I (F l3))) (Y 1605 rJ)
lemma zU:X 1365 INP_ALL 3:=U _ (H (I (F l3))) (Y 1605 rJ)
lemma rM:X 1820 INP_ALL 3:=U _ (F (I (F l3))) (Y 1605 rJ)
lemma u5:X uf INP_ALL 6:=O (I (I (F l3))) (E tA (E qy (E xP (E zU (E rM J))))) (by decide +kernel)
lemma zV:X 27917395610 INP_ALL 6:=U _ (G (G (I l3))) (Y 1891 u5)
lemma sw:X qb INP_ALL 8:=O (H (G (I l3))) (E rH (E tB (E pJ (E u6 (E rh (E xQ (E zV J))))))) (by decide +kernel)
lemma rR:X oH INP_ALL 8:=U _ (F (G (I l3))) (Y 1959 sw)
lemma sx:X qc INP_ALL 5:=U _ (I (G (I l3))) (Y 1799 pJ)
lemma xR:X y6 INP_ALL 5:=U _ (G (H (I l3))) (Y 1799 pJ)
lemma xS:X 31138633536 INP_ALL 4:=O (H (H (I l3))) (E xO J) (by decide +kernel)
lemma v6:X q2 INP_ALL 3:=U _ (F (H (I l3))) (Y 1605 rJ)
lemma sy:X qd INP_ALL 6:=O (I (H (I l3))) (E tA J) (by decide +kernel)
lemma rN:X og af 7:=U _ (G (F (I l3))) (Z (G (G (H lY))) xu)
lemma xT:X oR al 7:=U _ (H (F (I l3))) (Z (F (F (I l3))) rN)
lemma Dj:T kL al 8 []:=N (I (F (I l3))) (E (Y 3583 pH) (E (Y 3583 pJ) (E (Y 3583 tA) (E (Y 3583 qy) (E (Y 3583 sx) (E (Y 3583 xR) (E (Y 3583 xS) (E (Y 3583 v6) (E (Y 3583 sy) (E (Y 3583 u6) (E (Y 3583 rh) (E (Y 3583 u5) (E xT J))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:((((((((((chkTr (unpackSw uh) lI nA ag ch)&&(chkTr (unpackSw 0x34965b4d51e17cf04330719f42171b59528f88910344f75b5d52c98e11433892213ca262) 20805 mw ag bS))&&(chkTr (unpackSw 0x3db31544f4213833495595d559f5014c775b72268464a14312404c8e17cb2c9) pl mi ag bj))&&(chkTr (unpackSw mk) q3 pl ag b3))&&((((b3.all (fun a=>ag.contains a))&&(checkNodeS kL wX ug je np 0x238e18648619238a28a28a2 8 fc))&&(checkNodeS kL wX ug je oM 0x8648619238a28a28a2 8 fd))&&(INP_ALL.all (fun a=>a==jx||ag.contains a))))&&((((INP_ALL.all (fun a=>a==jp||al.contains a))&&(chkTr (unpackSw 0x10a0900d616201605c40c3923d846432235e20c2572e31971dd89d81e8548e079c7da59d51a55a5de49e4db6de61a) mP kL INP_ALL dv))&&(chkTr (unpackSw py) sj mP INP_ALL cQ))&&(chkTr (unpackSw 0x20168308580450638229970589c59e41a25f6c45643e01d364605e7e44d835860148c30c5d2) qe sj INP_ALL dw)))&&((((checkNodeS ui 4243968 30067983616 oj 32 32 7 fe)&&(chkTr (unpackSw 0x54e4945084c25a05da30e38a34442245c00208711f15925c19a20c1d92a42de7a08248dd69e) 62277267072 ui ah bD))&&(bD.all (fun a=>af.contains a)))&&(chkTr (unpackSw uj) mJ lq ah bT)))&&(((((((checkNodeS jT nn m5 jY n6 2144 8 ff)&&(chkTr (unpackSw 0x48451c4e258a5d030639e36440c09905f10721d1e385c79981b7db89d8de69a) oS og al aY))&&(checkNodeS jT nn m5 jY 32 32 8 fg))&&(chkTr (unpackSw 0x1e22202e42a326119f7e18224d651604408435039065c69c) 14683648 qa INP_ALL dt))&&((((chkTr (unpackSw 0x7586547176d6695613) mJ lq INP_ALL cZ)&&(chkTr (unpackSw 0x2d62971d42581932154508e27587176546d66136955d6144) 45108338688 nt INP_ALL ca))&&(chkTr (unpackSw 0x1c12c428618224520365975c71c7df8e28a24d35d659614510434d450410) kK nI INP_ALL co))&&(checkNodeS BC 612368384 35129728 qU 0 0 3 [])))&&((((chkTr (unpackSw 0x4c45c25464855835016627606e462372169f1c62c42421832812057e48e27a18a135045031140f) 11814043659 BC INP_ALL fh)&&(checkNodeS qf 3221226050 8592818313 j7 oF 137376 6 fj))&&(chkTr (unpackSw 0x4e35e05624a15a451f64b7486ca60970c6871d12ce25018f29220d7ce8d285078f89180d0521510d000f10e08d) uk qf INP_ALL dx))&&(chkTr (unpackSw 0x82469208650c21839e60d4878a271010458a29641c64e4c8) qg uk INP_ALL fk)))&&((((chkTr (unpackSw oA) oS qg INP_ALL dy)&&(checkNodeS jT nn m5 jY le 9154708339050786 8 fl))&&(chkTr (unpackSw 0x1e42212e22a326019f7d88158d689785479305208f1501110ce00d35045065e75c) qh nz ai cf))&&(checkNodeS jT nn m5 jY le 8873233362340130 8 fm))))&&(((((((checkNodeS jT nn m5 jY lg 0x8628a2924922 8 fn)&&(INP_ALL.all (fun a=>a==kf||ai.contains a)))&&(lF.all (fun r=>[kf,kk,jq,jp].contains r)))&&(INP_ALL.all (fun a=>a==kk||af.contains a)))&&((((INP_ALL.all (fun a=>a==jq||ah.contains a))&&(chkTr (unpackSw 0x59010470a2968a241c55c2505cf1437492d58e145b4ce6481ce51b20f48d60718d) oT jT INP_ALL dz))&&(chkTr (unpackSw lm) qc ly ad aM))&&(chkTr (unpackSw 0x2c62841c12451822034464053423c43013838a27df71c6595964d3104041) nJ kK ad aN)))&&((((checkNodeS os q1 4294975489 qU 0 0 5 [])&&(chkTr (unpackSw 0x1c12032c62852441827df4c25035c658554448104d08f1521110d000e659) mw lx ad ct))&&(chkTr (unpackSw lm) q3 ob ad aP))&&(chkTr (unpackSw mT) 7516192775 qW ad bh)))&&((((chkTr (unpackSw 0x8016855062043828d975d1455dd2dc45a6234a31a23207172964146d63c8654) 20401094675 pl ad b3)&&(chkTr (unpackSw kX) 86037 mq ad aF))&&(checkNodeS mI 3221245974 21474910209 j7 lC 0x248e38e38e38e2861 8 fo))&&(chkTr (unpackSw oe) oP mI ac bB))))&&(((((((bB.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x55c4845104e259c5ca3db30336141b4490d905f11914725d19921b1e329c2dc85a89a8da6de) pm oP ag dA))&&(dA.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x4d55c356148959b50f6437466e460c7066921c92c125f28120d7e18c488481005214509134f) q4 og ag aY))&&((((chkTr (unpackSw 0x1ce20f2d129225018d8e34da51b5dd59e55c499145) ul mF INP_ALL bY)&&(chkTr (unpackSw 0x11008a16201605c38b46331735d2e11951db7987de4d9) 6389784 pk INP_ALL bF))&&(chkTr (unpackSw 0x1c42032c62852421817d080f8d289184e78d4d665c) pv lH ad aQ))&&(checkNodeS mz 2151710738 25772498952 j7 oF 141475 7 fp)))&&((((chkTr (unpackSw 0x10f0e114901505b40e39b3e044831435a2882641981de89a81b85a8de7977dd59d51b55a5de49a4dc71c61a) um mz ag dB)&&(dB.all (fun a=>ad.contains a)))&&(chkTr (unpackSw uj) qi ul INP_ALL fq))&&(chkTr (unpackSw 0x4d09f0d31071591d12232572dd3a03d445a5225dc61f6606a16e2723761824) qj sP INP_ALL cP)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma tC:X lI ag 6:=U _ (G (G (G l5))) (Z (H (H (I lV))) zk)
lemma zW:X 20805 ag 4:=U _ (H (G (G l5))) (Z (G (I (G lX))) uV)
lemma xU:X pl ag 4:=U _ (F (G (G l5))) (Z (H (F (H lY))) rF)
lemma v7:X q3 ag 4:=U _ (I (G (G l5))) (Z (G (H (G l5))) xU)
lemma Dh:T kL ag 8 mn:=N (H (H (G l5))) (E (Y 3839 pH) (E (Y 3839 pJ) (E (Y 3839 tA) (E (Y 3839 qy) (E (Y 3839 sx) (E (Y 3839 xR) (E (Y 3839 xS) (E (Y 3839 v6) (E (Y 3839 sy) (E (Y 3839 u6) (E (Y 3839 rh) (E (Y 3839 u5) (E tC (E zW (E v7 J))))))))))))))) (by decide +kernel)
lemma Di:T kL INP_ALL 8 si:=N (F (H (G l5))) (E pH (E pJ (E tA (E qy (E sx (E xR (E xS (E v6 (E sy (E u6 (E rh (E u5 J)))))))))))) (by decide +kernel)
lemma Dk:T kL INP_ALL 8 mn:=B jx (I (H (G l5))) Dh Di
lemma Dl:T kL INP_ALL 8 []:=B jp (G (F (G l5))) Dj Dk
lemma rO:X kL INP_ALL 8:=subRefuteFrom_of_rootFree Dl
lemma pE:X mP INP_ALL 8:=U _ (H (F (G l5))) (Y 1895 rO)
lemma sB:X sj INP_ALL 8:=U _ (F (F (G l5))) (Y 3727 pE)
lemma rS:X qe INP_ALL 8:=U _ (I (F (G l5))) (Y 1943 sB)
lemma Dm:X ui af 7:=O (G (I (G l5))) (E rD J) (by decide +kernel)
lemma Dn:X 62277267072 ah 7:=U _ (H (I (G l5))) (Z (F (I (G l5))) Dm)
lemma zX:X mJ ah 6:=U _ (I (I (G l5))) (Z (F (H (H lX))) vO)
lemma Dv:T jT ah 8 []:=N (G (G (H l5))) (E Dn (E zX J)) (by decide +kernel)
lemma zY:X oS al 7:=U _ (H (G (H l5))) (Z (F (F (I l3))) rN)
lemma Dt:T jT al 8 jl:=N (F (G (H l5))) (E zY J) (by decide +kernel)
lemma ri:X 14683648 INP_ALL 3:=U _ (I (G (H l5))) (Y 3240 rL)
lemma s4:X mJ INP_ALL 5:=U _ (G (H (H l5))) (Y 3252 w5)
lemma s5:X 45108338688 INP_ALL 5:=U _ (H (H (H l5))) (Y 2726 rn)
lemma xV:X kK INP_ALL 5:=U _ (F (H (H l5))) (Y 2275 tw)
lemma zZ:X BC INP_ALL 3:=O (I (H (H l5))) J (by decide +kernel)
lemma v8:X 11814043659 INP_ALL 3:=U _ (G (F (H l5))) (Y 2458 zZ)
lemma v9:X qf INP_ALL 6:=O (H (F (H l5))) (E xV (E v8 (E rK J))) (by decide +kernel)
lemma u7:X uk INP_ALL 6:=U _ (F (F (H l5))) (Y 747 v9)
lemma z3:X qg INP_ALL 6:=U _ (I (F (H l5))) (Y 1852 u7)
lemma sC:X oS INP_ALL 6:=U _ (G (I (H l5))) (Y 3638 z3)
lemma Dr:T jT af 8 jB:=N (H (I (H l5))) (E (Y 4087 rn) (E (Y 4087 rL) (E (Y 4087 qx) (E (Y 4087 ri) (E (Y 4087 s4) (E (Y 4087 s5) (E (Y 4087 qw) (E (Y 4087 sC) (E rN J))))))))) (by decide +kernel)
lemma Do:X qh ai 8:=U _ (F (I (H l5))) (Z (F (H (F lV))) w9)
lemma Dp:T jT ai 8 mQ:=N (I (I (H l5))) (E (Y 4063 rn) (E (Y 4063 rL) (E (Y 4063 qx) (E (Y 4063 ri) (E (Y 4063 s4) (E (Y 4063 s5) (E (Y 4063 qw) (E (Y 4063 sC) (E Do J))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:T jT INP_ALL 8 lF:=N (G (G (F l5))) (E rn (E rL (E qx (E ri (E s4 (E s5 (E qw (E sC J)))))))) (by decide +kernel)
lemma Ds:T jT INP_ALL 8 mQ:=B kf (H (G (F l5))) Dp (rootFree_reqMono (F (G (F l5))) Dq)
lemma Du:T jT INP_ALL 8 jB:=B kk (I (G (F l5))) Dr Ds
lemma Dw:T jT INP_ALL 8 jl:=B jp (G (F (G l5))) Dt (rootFree_reqMono (H (F (H lW))) Du)
lemma Dx:T jT INP_ALL 8 []:=B jq (G (H (F l5))) Dv Dw
lemma qM:X jT INP_ALL 8:=subRefuteFrom_of_rootFree Dx
lemma sH:X oT INP_ALL 8:=U _ (H (H (F l5))) (Y 3758 qM)
lemma Dy:X qc ad 6:=U _ (F (H (F l5))) (Z (I (G (I lW))) rq)
lemma z4:X nJ ad 6:=U _ (I (H (F l5))) (Z (H (G (I lW))) rp)
lemma qD:X os INP_ALL 5:=O (G (F (F l5))) J (by decide +kernel)
lemma xW:X mw ad 4:=U _ (H (F (F l5))) (Z (G (H (G l3))) zN)
lemma z5:X q3 ad 4:=U _ (F (F (F l5))) (Z (G (F (G lY))) rr)
lemma z6:X 7516192775 ad 4:=U _ (I (F (F l5))) (Z (F (F (F lW))) sY)
lemma z7:X 20401094675 ad 4:=U _ (G (I (F l5))) (Z (G (H (G l5))) xU)
lemma Dz:X 86037 ad 4:=U _ (H (I (F l5))) (Z (G (F (F lW))) pI)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sD:X mI ad 8:=O (F (I (F l5))) (E Dy (E z4 (E (Y 4094 qD) (E u2 (E sY (E xW (E z5 (E z6 (E z7 (E Dz (E (Y 4094 xP) J))))))))))) (by decide +kernel)
lemma sE:X oP ac 8:=U _ (I (I (F l5))) (Z (G (G (I l5))) sD)
lemma wf:X pm ag 8:=U _ (H (G (I l5))) (Z (F (G (I l5))) sE)
lemma xY:X q4 ag 7:=U _ (I (G (I l5))) (Z (F (F (I l3))) rN)
lemma s6:X ul INP_ALL 7:=U _ (G (H (I l5))) (Y 2283 qK)
lemma rj:X 6389784 INP_ALL 3:=U _ (H (H (I l5))) (Y 1605 rJ)
lemma u8:X pv ad 4:=U _ (F (H (I l5))) (Z (F (H (H lV))) ro)
lemma xX:X mz ad 7:=O (I (H (I l5))) (E (Y 4094 rj) (E u8 (E qH J))) (by decide +kernel)
lemma xZ:X um ag 7:=U _ (G (F (I l5))) (Z (H (F (I l5))) xX)
lemma sI:X qi INP_ALL 7:=U _ (F (F (I l5))) (Y 1269 s6)
lemma wc:X qj INP_ALL 7:=U _ (I (F (I l5))) (Y 1359 rI)
abbrev ye:List St:=(Rq j8 on fG ac jA jZ i7 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12).flatMap (kidsL j8 jZ i7 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DF:(Rq j8 on fG ac jA jZ i7 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12).all (fun s=>!isGoalW on s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DE:(ye.take 10).all (Fn j8 on nG jZ i7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DD:(ye.drop 10).all (Fn j8 on nG jZ i7 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:((((((((((chkTr (unpackSw 0x25018d2911ce2d220f) 28991139867 qj INP_ALL dC)&&(chkTr (unpackSw mR) sQ oR INP_ALL fr))&&(chkTr (unpackSw 0x2106009f0e212316419b1da21925c29d2de30f49561f6606a16e2723764) 7635496960 sQ INP_ALL cR))&&(chkTr (unpackSw 0x5855445c64c2503481) oU oS INP_ALL fs))&&((((chkTr (unpackSw 0x2571932961d42d52188638e10d100d11004e14f0926dd75b) qk oU INP_ALL ft)&&(chkTr (unpackSw 0x5555956db71b1ce2d224f18d2902118618a104e1520d100d10f090) 7518056448 m4 INP_ALL b9))&&(chkTr (unpackSw 0x1ce2122d128d25018f7c28068c58818447835185d759304e09114d10f0d001269e75d719) 3727374 m4 INP_ALL b9))&&(chkTr (unpackSw un) sR 3727374 INP_ALL fu)))&&((((chkTr (unpackSw 0x431c931f3613a03e24234644d561f6606a16e27237647e1) 7518027783 sR INP_ALL fv)&&(checkNodeS q5 q1 4296810497 ja mu 8788064 6 fw))&&(chkTr (unpackSw 0x4e25dc48458a51066460670c6921e318521178280e08d) 28998107163 qf INP_ALL dx))&&(chkTr (unpackSw od) y7 p6 ad cu)))&&((((chkTr (unpackSw 0x1de2582062921a405b0d510f02165d7526d768f7116233513d43204d74a27e3) BD y7 ag cw)&&(cw.all (fun a=>ad.contains a)))&&(checkNodeS ni 67158022 BB j7 n6 n6 5 fx))&&(chkTr (unpackSw 0x55c4995de59d51b4da) 436314138 ng INP_ALL bE)))&&(((((((chkTr (unpackSw 0x1d42d32971982562156547587176136d66957c28c18857868448035d344d) nO nI INP_ALL co)&&(chkTr (unpackSw 0x4da5db55e49959c51d75d6db2c92492898e18618a11430c310344f3cf40f) q6 nO INP_ALL dD))&&(chkTr (unpackSw 0x8e375d1455d72cb451) 22906404864 mZ INP_ALL cM))&&(chkTr (unpackSw 0x1d52e128324f19b7d78038e388585179d5d758254e49a1450d201e45131c75d) 374956032 m4 INP_ALL b9))&&((((chkTr (unpackSw 0x11b0e114f00905541a3953e044e30835429d21b2632da19d1d789c8e079c7d659e5d449a719) 15267266574 ue INP_ALL fy)&&(chkTr (unpackSw 0x4d65dc56248458a51065c6e460670c6921e22e42601822a220e8637858110440c508d3503d1) 27924103194 m4 INP_ALL b9))&&(chkTr (unpackSw 0x1ca2ca28705014e0d208f10d0116527506ce68f71160d40d4e25e056452159f4a37e48e2) 14176800768 y7 ac cw))&&(chkTr (unpackSw 0x1e12d528324f19b8d488284e79a4c25035d758555149d1450d201e45131c75d) pR lH ag aQ)))&&((((checkNodeS j8 on nG jZ i7 0x279e79e79e79e79e79e79e79a69a69a69a69a69a69a69659659659659659659249249249249238e38e38e38e28a28a2 12 fz)&&(chkTr (unpackSw kF) qh kE ah cr))&&(chkTr (unpackSw 0x3d73164534183953545584976dd61d75d0e302215f1240a10608647a324b18b2cb) 19332145152 pv af bM))&&(checkNodeS jT nn m5 jY ke 2373600028897 10 fA)))&&((((chkTr (unpackSw 0x10408641c39e3dd45b31935a2962182572d51931d48a282459d51b55c5de4994da) oT jT an dE)&&(dE.all (fun a=>ay.contains a)))&&(checkNodeS j8 on nG jZ 32 33 12 fB))&&(chkTr (unpackSw 0x820c11424233a03df4613223642082472c88248e05145535d469a6d975a) lx ob ad aP))))&&(((((((chkTr (unpackSw kX) 20805 ob ad aP)&&(chkTr (unpackSw 0x5414845054c65835c23df3223a336442146024720b1cc6d969d65e) 7516193223 kD ad aK))&&(checkNodeS q7 3221246022 4294975873 j7 lg 0x8618e38e38e3 8 fC))&&(chkTr (unpackSw 0x10708d0d315905f4093d545b3612572dd1e38548da5dc) mI q7 ao b4))&&((((b4.all (fun a=>ad.contains a))&&(chkTr (unpackSw mk) mE ua INP_ALL fD))&&(chkTr (unpackSw 0x51969f81308120738d5de7644dd6637d70451cb3515a372355f6d38590c12473cd) mj um ao dF))&&(dF.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x2105f0a00e212316419b1d921a25c29d2de32036139f3e24234644954d561a65b) q4 sQ INP_ALL cR)&&(chkTr (unpackSw 0x4709f0d310d15918d1cb2232572912dd3513a03d445a4d75225dc65d6a47e3) my lI ao cd))&&(checkNodeS ni 67158022 BB j7 32 32 5 fE))&&(checkNodeS j8 on nG jZ i7 0x279e79e79e79e79e79e79e69a69a69a69a69a69a69659659659659659659659249249249249238e38e38e38e28a28a2 12 fF)))&&((((ap.all (fun a=>ac.contains a))&&(ap.all (fun a=>ao.contains a)))&&(checkNodeS j8 on nG jZ i7 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12 fG))&&(ac.all (fun a=>a==jp||bi.contains a)))))&&(((((((checkNodeS jH pn oV jY 32 33 9 fH)&&(chkTr (unpackSw m2) ks kR ad bg))&&(chkTr (unpackSw 0x418a31049c6167a20431c934f4db6557e108520b39151d69782359d5de) ol o7 al bs))&&(checkNodeS jH pn oV jY mu 9054370 9 fI))&&((((aJ.all (fun a=>ad.contains a))&&(aJ.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x59528910340f8a171b) lI ks aI aL))&&(checkNodeS jH pn oV jY 32 33 9 fJ)))&&((((chkTr (unpackSw 0x1030c114140938b3c744a30c34824c2c78958178538d67987d45585d371b6d9759) 1311045 mg ad aX)&&(chkTr (unpackSw 0x10340938b3ca44c3073488958178568d87937d471b) y3 mg ad aX))&&(chkTr (unpackSw mN) pT mg ad aX))&&(chkTr (unpackSw mT) q2 12483 ad bO)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sJ:X 28991139867 INP_ALL 7:=U _ (G (G (G l6))) (Y 1763 wc)
lemma tD:X sQ INP_ALL 6:=U _ (H (G (G l6))) (Y 1831 u6)
lemma wg:X 7635496960 INP_ALL 6:=U _ (F (G (G l6))) (Y 463 tD)
lemma wd:X oU INP_ALL 6:=U _ (I (G (G l6))) (Y 3630 sC)
lemma tE:X qk INP_ALL 6:=U _ (G (H (G l6))) (Y 3623 wd)
lemma sF:X 7518056448 INP_ALL 4:=U _ (H (H (G l6))) (Y 746 rK)
lemma qN:X 3727374 INP_ALL 4:=U _ (F (H (G l6))) (Y 746 rK)
lemma rk:X sR INP_ALL 4:=U _ (I (H (G l6))) (Y 909 qN)
lemma s7:X 7518027783 INP_ALL 4:=U _ (G (F (G l6))) (Y 461 rk)
lemma qO:X q5 INP_ALL 6:=O (H (F (G l6))) (E qD (E sF (E s7 (E rk J)))) (by decide +kernel)
lemma tF:X 28998107163 INP_ALL 6:=U _ (F (F (G l6))) (Y 747 v9)
lemma we:X y7 ad 4:=U _ (I (F (G l6))) (Z (F (I (G l3))) zP)
lemma u9:X BD ag 4:=U _ (G (I (G l6))) (Z (H (I (G l6))) we)
lemma x8:X ni ag 5:=O (F (I (G l6))) (E (Y 3839 qN) (E u9 J)) (by decide +kernel)
lemma s9:X 436314138 INP_ALL 5:=U _ (I (I (G l6))) (Y 1677 pb)
lemma s8:X nO INP_ALL 5:=U _ (G (G (H l6))) (Y 2275 tw)
lemma wh:X q6 INP_ALL 5:=U _ (H (G (H l6))) (Y 2281 s8)
lemma wi:X 22906404864 INP_ALL 5:=U _ (F (G (H l6))) (Y 2424 vu)
lemma tG:X 374956032 INP_ALL 4:=U _ (I (G (H l6))) (Y 746 rK)
lemma wj:X 15267266574 INP_ALL 4:=U _ (G (H (H l6))) (Y 1829 u4)
lemma tH:X 27924103194 INP_ALL 4:=U _ (H (H (H l6))) (Y 746 rK)
lemma x9:X 14176800768 ac 4:=U _ (F (H (H l6))) (Z (H (I (G l6))) we)
lemma z9:X pR ag 4:=U _ (I (H (H l6))) (Z (F (H (H lV))) ro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DK:T j8 ak 12 jD:=N (G (F (H l6))) (E (Z (H (F (F lY))) rs) (E (Z (H (F (F lY))) sG) (E (Z (H (F (F lY))) rP) (E (Z (H (F (F lY))) rQ) (E z8 (E (Y 3835 rR) (E (Y 3835 rS) (E (Y 3835 sH) (E (Z (H (F (F lY))) re) (E vX (E (Z (H (F (F lY))) sE) (E (Z (F (F (F lY))) wf) (E xE (E (Z (H (F (F lY))) rG) (E (Z (H (F (F lY))) tv) (E (Y 3835 rg) (E (Z (F (F (F lY))) xY) (E (Y 3835 s6) (E (Z (H (F (F lY))) tz) (E (Z (F (F (F lY))) xZ) (E (Y 3835 sI) (E (Y 3835 sJ) (E (Y 3835 wg) (E (Y 3835 u7) (E (Y 3835 tE) (E (Y 3835 qO) (E (Y 3835 tF) (E (Z (H (F (F lY))) so) (E (Z (H (F (F lY))) vR) (E (Z (H (F (F lY))) sp) (E (Z (H (F (F lY))) vS) (E (Z (H (F (F lY))) vW) (E (Z (H (F (F lY))) tu) (E (Z (H (F (F lY))) tx) (E (Z (F (F (F lY))) x8) (E (Y 3835 pH) (E (Y 3835 rB) (E (Y 3835 qD) (E (Y 3835 sx) (E (Y 3835 rf) (E (Y 3835 tB) (E (Y 3835 ps) (E (Y 3835 s9) (E (Y 3835 qL) (E (Y 3835 wh) (E (Y 3835 qJ) (E (Y 3835 tr) (E (Y 3835 wi) (E (Y 3835 u4) (E (Y 3835 sF) (E (Y 3835 qN) (E (Z (F (F (F lY))) u9) (E (Y 3835 tG) (E (Y 3835 rk) (E (Y 3835 s7) (E (Y 3835 wj) (E (Y 3835 tH) (E (Z (H (F (F lY))) x9) (E (Z (H (F (F lY))) qI) (E (Z (F (F (F lY))) z9) (E (Z (H (F (F lY))) rd) (E (Z (H (F (F lY))) sX) (E (Z (H (F (F lY))) uR) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma ya:X qh ah 8:=U _ (H (F (H l6))) (Z (I (G (I lZ))) zM)
lemma yb:X 19332145152 af 4:=U _ (F (F (H l6))) (Z (G (H (I lU))) sX)
lemma Aa:X jT ay 10:=O (I (F (H l6))) (E (Z (G (H (G lW))) ya) (E (Z (G (H (G lW))) zX) (E (Z (I (G (G lW))) rN) (E (Z (I (G (G lW))) tm) (E (Z (I (G (G lW))) yb) (E xh (E xi J))))))) (by decide +kernel)
lemma Ab:X oT an 10:=U _ (G (I (H l6))) (Z (H (I (H l6))) Aa)
lemma DI:T j8 an 12 jg:=N (F (I (H l6))) (E Ab J) (by decide +kernel)
lemma DA:X lx ad 4:=U _ (I (I (H l6))) (Z (G (F (G lY))) rr)
lemma DB:X 20805 ad 4:=U _ (G (G (F l6))) (Z (G (F (G lY))) rr)
lemma DC:X 7516193223 ad 6:=U _ (H (G (F l6))) (Z (H (H (I lW))) qC)
lemma ta:X q7 ad 8:=O (F (G (F l6))) (E z6 (E DA (E xW (E z5 (E DB (E sY (E DC (E vY J)))))))) (by decide +kernel)
lemma wk:X mI ao 8:=U _ (I (G (F l6))) (Z (G (H (F l6))) ta)
lemma rt:X mE INP_ALL 7:=U _ (H (H (F l6))) (Y 1404 rg)
lemma Ac:X mj ao 7:=U _ (F (H (F l6))) (Z (I (H (F l6))) xZ)
lemma yc:X q4 INP_ALL 6:=U _ (G (F (F l6))) (Y 463 tD)
lemma yd:X my ao 6:=U _ (H (F (F l6))) (Z (F (I (H lV))) tq)
lemma va:X ni INP_ALL 5:=O (F (F (F l6))) (E qN J) (by decide +kernel)
lemma DG:T j8 ap 12 jr:=N (I (F (F l6))) (E (Z (G (I (F l6))) rs) (E (Z (G (I (F l6))) sG) (E (Z (G (I (F l6))) rP) (E (Z (G (I (F l6))) rQ) (E xN (E (Y 4027 rR) (E (Y 4027 rS) (E (Y 4027 sH) (E (Z (G (I (F l6))) re) (E (Z (H (I (F l6))) wk) (E (Z (G (I (F l6))) sE) (E xw (E xD (E (Z (G (I (F l6))) rG) (E (Z (G (I (F l6))) tv) (E (Y 4027 rt) (E (Y 4027 rg) (E (Z (H (I (F l6))) Ac) (E (Y 4027 s6) (E (Z (G (I (F l6))) tz) (E (Y 4027 sI) (E (Y 4027 sJ) (E (Y 4027 wg) (E (Y 4027 u7) (E (Y 4027 tE) (E (Y 4027 yc) (E (Y 4027 qO) (E (Y 4027 tF) (E (Z (H (I (F l6))) yd) (E (Z (G (I (F l6))) so) (E (Z (G (I (F l6))) vR) (E (Z (G (I (F l6))) sp) (E (Z (G (I (F l6))) vS) (E (Z (G (I (F l6))) vW) (E (Z (G (I (F l6))) tu) (E (Z (G (I (F l6))) tx) (E (Y 4027 va) (E (Y 4027 pH) (E (Y 4027 qD) (E (Y 4027 sx) (E (Y 4027 rf) (E (Y 4027 tB) (E (Y 4027 ps) (E (Y 4027 s9) (E (Y 4027 qL) (E (Y 4027 wh) (E (Y 4027 qJ) (E (Y 4027 tr) (E (Y 4027 wi) (E (Y 4027 u4) (E (Y 4027 sF) (E (Y 4027 qN) (E (Y 4027 tG) (E (Y 4027 rk) (E (Y 4027 s7) (E (Y 4027 wj) (E (Y 4027 tH) (E (Z (G (I (F l6))) x9) (E (Z (G (I (F l6))) qI) (E (Z (G (I (F l6))) rd) (E (Z (G (I (F l6))) sX) (E (Z (G (I (F l6))) uR) (E (Z (G (I (F l6))) vV) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DH:T j8 ac 12 jA:=N (F (I (F l6))) (E rs (E sG (E rP (E rQ (E (Y 4091 rR) (E (Y 4091 rS) (E (Y 4091 sH) (E re (E sE (E rG (E tv (E (Y 4091 rt) (E (Y 4091 rg) (E (Y 4091 s6) (E (Y 4091 uZ) (E tz (E (Y 4091 sI) (E (Y 4091 sJ) (E (Y 4091 wg) (E (Y 4091 u7) (E (Y 4091 tE) (E (Y 4091 yc) (E (Y 4091 qO) (E (Y 4091 tF) (E so (E vR (E sp (E vS (E vW (E tu (E tx (E (Y 4091 va) (E (Y 4091 pH) (E (Y 4091 rB) (E (Y 4091 qD) (E (Y 4091 sx) (E (Y 4091 rf) (E (Y 4091 tB) (E (Y 4091 ps) (E (Y 4091 s9) (E (Y 4091 qL) (E (Y 4091 wh) (E (Y 4091 qJ) (E (Y 4091 tr) (E (Y 4091 wi) (E (Y 4091 u4) (E (Y 4091 sF) (E (Y 4091 qN) (E (Y 4091 tG) (E (Y 4091 rk) (E (Y 4091 s7) (E (Y 4091 wj) (E (Y 4091 tH) (E x9 (E qI (E rd (E sX (E uR (E vV (E vZ (E rE (E xC (E zH J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR j8 on nG jZ i7 9 (Rq j8 on fG ac jA jZ i7 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12) DF (all_first ye (Fn j8 on nG jZ i7 11) 10 DE DD))
lemma DJ:T j8 ac 12 jr:=B jP (G (I (G lZ))) DG DH
lemma DL:T j8 ac 12 jg:=B jq (G (F (G lZ))) DI DJ
lemma DN:T j8 ac 12 jD:=B jx (F (F (G lZ))) DK DL
lemma DP:T j8 ac 12 kI:=B jp (I (I (F l6))) DM DN
lemma DQ:T j8 ac 12 []:=B jj (F (H (G lZ))) DO DP
lemma wP:X j8 ac 12:=subRefuteFrom_of_rootFree DQ
lemma DY:T jH aD 9 []:=N (G (G (I l6))) (E rC J) (by decide +kernel)
lemma yf:X ks ad 6:=U _ (H (G (I l6))) (Z (G (I (H lV))) tp)
lemma yg:X ol al 6:=U _ (F (G (I l6))) (Z (I (H (I lV))) vF)
lemma DW:T jH aJ 9 kI:=N (I (G (I l6))) (E (Z (G (H (I l6))) tq) (E (Z (G (H (I l6))) yf) (E (Z (G (H (I l6))) sU) (E (Z (H (H (I l6))) yg) J)))) (by decide +kernel)
lemma DR:X lI aI 7:=U _ (F (H (I l6))) (Z (I (F (G lV))) rC)
lemma DU:T jH aI 9 jD:=N (I (H (I l6))) (E DR J) (by decide +kernel)
lemma Ad:X 1311045 ad 4:=U _ (G (F (I l6))) (Z (H (H (F lU))) qH)
lemma yh:X y3 ad 4:=U _ (H (F (I l6))) (Z (H (H (F lU))) qH)
lemma Ae:X pT ad 4:=U _ (F (F (I l6))) (Z (H (H (F lU))) qH)
lemma Af:X q2 ad 4:=U _ (I (F (I l6))) (Z (I (I (F lV))) xe)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7:((((((((((chkTr (unpackSw 0xc114140b3893c744a30c3482a322125f2e21a41e05535d36d9759) 18253612113 pW ad a4)&&(checkNodeS jH pn oV jY kJ 0x8a48a49249238a2 9 fK))&&(aG.all (fun a=>ad.contains a)))&&(aG.all (fun a=>ao.contains a)))&&((((chkTr (unpackSw 0x4d504365b1c97e134f) ol o2 INP_ALL cb)&&(chkTr (unpackSw 0xd60131170541580953d6313417354458395) 26850100800 ks INP_ALL cS))&&(checkNodeS jH pn oV jY np 0x259659249249238e38a28a2 9 fL))&&(ad.all (fun a=>a==jP||aG.contains a))))&&((((ad.all (fun a=>a==jx||aI.contains a))&&(ad.all (fun a=>a==jp||aJ.contains a)))&&(ad.all (fun a=>a==jj||aD.contains a)))&&(chkTr (unpackSw 0x10709f0d314d05940c3a43d835e2232571dd8557db4dc) jH jH ao bk)))&&((((bk.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x4dc5d04a258a50474e6207086822d11a32058cd80114f) kD kD al aK))&&(chkTr (unpackSw 0x1ca65c0507e24d634424b6dd0d18635573c511115208f00d) 229432 q0 al b2))&&(chkTr (unpackSw 0x82269c08451620a3907a261c00449618a310) mi oO al bZ)))&&(((((((chkTr (unpackSw mC) pP ly al aM)&&(chkTr (unpackSw nH) ly ly al aM))&&(chkTr (unpackSw 0x1060a40cc15201e05840c3a23ca44a31c35628a22319d1d789e81f85d8dc7997d359c51955e5dd49b4d961a) oh nm al bx))&&(checkNodeS jU li nP jb ke 2304829442338 9 fM))&&((((chkTr (unpackSw vt) 14114165 jU ao dG)&&(dG.all (fun a=>al.contains a)))&&(checkNodeS jt lN lr i5 n6 tY 11 fN))&&(chkTr (unpackSw 0x3d831e40c38636449c58a5044e270768165f0ca00714c10b08b06384a7878cc88980b7cb288) uo mi aj bj)))&&((((chkTr (unpackSw 0x48451c4e258a5d030639e36440c09905f10725c19921b1e129b2de81a89a69d) ql nm aj bx)&&(chkTr (unpackSw 0x54448451c4e258a5d03c630639e36440c0c109905f10725919c21b1e129b2de85f81a89a69d) 44023585385 nm aj bx))&&(chkTr (unpackSw 0x1060980e415200c05e4123973e330b35d28c21325f1d98a48167dc5984db71e) 48330181485 jH aj bk))&&(checkNodeS 53700198450 2160066610 51540131840 qU 32 32 4 fO)))&&((((chkTr (unpackSw 0x860c63923d220c24c82486451855869e6de) 53687296050 p7 ad cv)&&(checkNodeS qm 2160197682 51540205568 j7 n6 tY 6 fP))&&(chkTr (unpackSw 0x10f0910cd15200e0504153973d34583143562a122325f2e41a01e28607a059571b6d961a) oh qm ac cx))&&(cx.all (fun a=>ad.contains a)))))&&(((((((checkNodeS nQ 1082315364 47248050441 i6 ke 2440120916325 10 fQ)&&(checkNodeS nQ 1082315364 47248050441 i6 jk 34939230565 10 fR))&&(aj.all (fun a=>a==lG||aq.contains a)))&&(checkNodeS jt lN lr i5 32 32 11 fS))&&((((chkTr (unpackSw 0x1d62c421c2901a205809e11202465570f6213544583d63954143204d74a37e3) oa n7 al a8)&&(chkTr (unpackSw 0x75070a6626c468461640c3643c63863181e32452051978428027940c3015555) oU pN al aY))&&(checkNodeS j9 li m6 i9 ke 2373549176867 10 fT))&&(checkNodeS jt lN lr i5 32 32 11 dH)))&&((((chkTr (unpackSw 0x2319730b49161d7850601d435408521139750b69d8230e324b3d15576dd8452974171642d8458) m7 lx au bu)&&(chkTr (unpackSw 0x58f10371b2898954215508505d28d24e104365b1c97cf35548d78d) qG m7 ag b5))&&(b5.all (fun a=>au.contains a)))&&(checkNodeS k5 4243988 3212552 ja mu 9316577 8 fU)))&&((((ax.all (fun a=>af.contains a))&&(ax.all (fun a=>ag.contains a)))&&(checkNodeS kg ot nR i9 32 33 10 bl))&&(chkTr (unpackSw 0x1d42152d82932571967d48158d889685379704e08f15210d0d10104103cd7196d9) mE k5 a6 bn))))&&(((((((bn.all (fun a=>ax.contains a))&&(checkNodeS kg ot nR i9 32 33 10 b8))&&(chkTr (unpackSw 0x11008f0d115200d04e2962152572d81931d48a271c) k5 k5 aE bn))&&(chkTr (unpackSw 0x10308f0c916101505b4093903ca46231635c28a2e31971dd8a18227987de5955164d971b69c) ob mq ag aF))&&((((chkTr (unpackSw 0x404418a1ca3103504964d661c65c7a27e2) k5 sP INP_ALL cP)&&(checkNodeS kg ot nR i9 kJ 0x9228a59659248e2 10 fV))&&(ag.all (fun a=>a==pB||aE.contains a)))&&(mo.all (fun r=>[pB,63,lG,kk,kf].contains r))))&&((((ag.all (fun a=>a==kf||a6.contains a))&&(jI.all (fun r=>[kf,63,lG,kk].contains r)))&&(ag.all (fun a=>a==63||aI.contains a)))&&(ag.all (fun a=>a==lG||ak.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yi:X 18253612113 ad 4:=U _ (G (G (G l7))) (Z (F (G (H lW))) sn)
lemma DS:T jH aG 9 jg:=N (H (G (G l7))) (E (Z (F (G (G l7))) tq) (E (Z (F (G (G l7))) yf) (E (Y 4030 rB) (E (Z (F (G (G l7))) Ad) (E (Z (F (G (G l7))) yh) (E (Z (F (G (G l7))) Ae) (E (Z (F (G (G l7))) Af) (E (Z (F (G (G l7))) sU) (E (Z (F (G (G l7))) yi) (E (Z (I (G (G l7))) yd) J)))))))))) (by decide +kernel)
lemma qE:X ol INP_ALL 5:=U _ (G (H (G l7))) (Y 1675 rc)
lemma wl:X 26850100800 INP_ALL 5:=U _ (H (H (G l7))) (Y 1635 qy)
lemma DT:T jH ad 9 nZ:=N (F (H (G l7))) (E sU (E (Y 4094 u5) (E yf (E tq (E (Y 4094 rB) (E (Y 4094 qE) (E (Y 4094 wl) (E Ae (E yh (E Af (E Ad (E yi (E (Y 4094 xP) (E (Y 4094 zU) (E (Y 4094 rM) J))))))))))))))) (by decide +kernel)
lemma DV:T jH ad 9 jg:=B jP (I (H (G l7))) DS DT
lemma DX:T jH ad 9 jD:=B jx (G (F (G l7))) DU DV
lemma DZ:T jH ad 9 kI:=B jp (H (F (G l7))) DW DX
lemma D0:T jH ad 9 []:=B jj (F (F (G l7))) DY DZ
lemma sK:X jH ad 9:=subRefuteFrom_of_rootFree D0
lemma vb:X jH ao 9:=U _ (I (F (G l7))) (Z (G (I (G l7))) sK)
lemma Ag:X kD al 6:=U _ (H (I (G l7))) (Z (H (H (I lW))) qC)
lemma D1:X 229432 al 4:=U _ (F (I (G l7))) (Z (G (F (G l3))) u0)
lemma D2:X mi al 4:=U _ (I (I (G l7))) (Z (F (H (G l3))) xL)
lemma D3:X pP al 6:=U _ (G (G (H l7))) (Z (I (G (I lW))) rq)
lemma D4:X ly al 6:=U _ (H (G (H l7))) (Z (I (G (I lW))) rq)
lemma D5:X oh al 7:=U _ (F (G (H l7))) (Z (G (I (H lY))) sq)
lemma tI:X jU al 9:=O (I (G (H l7))) (E Ag (E D1 (E D2 (E yg (E D3 (E D4 (E D5 J))))))) (by decide +kernel)
lemma yj:X 14114165 ao 9:=U _ (G (H (H l7))) (Z (H (H (H l7))) tI)
lemma Fc:T jt ao 11 []:=N (F (H (H l7))) (E vb (E yj J)) (by decide +kernel)
lemma wm:X uo aj 4:=U _ (I (H (H l7))) (Z (H (F (H lY))) rF)
lemma yk:X ql aj 7:=U _ (G (F (H l7))) (Z (G (I (H lY))) sq)
lemma yl:X 44023585385 aj 7:=U _ (H (F (H l7))) (Z (G (I (H lY))) sq)
lemma wn:X 48330181485 aj 9:=U _ (F (F (H l7))) (Z (G (I (G l7))) sK)
lemma Ah:X 53700198450 INP_ALL 4:=O (I (F (H l7))) (E rL J) (by decide +kernel)
lemma D6:X 53687296050 ad 4:=U _ (G (I (H l7))) (Z (G (G (H l3))) u2)
lemma Ai:X qm ad 6:=O (H (I (H l7))) (E (Y 4094 Ah) (E D6 J)) (by decide +kernel)
lemma wo:X oh ac 6:=U _ (F (I (H l7))) (Z (I (I (H l7))) Ai)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D7:T nQ aq 10 []:=N (G (G (F l7))) (E (Z (F (H (H l3))) wm) (E (Z (F (H (H l3))) v5) (E (Z (F (H (H l3))) xM) (E (Z (F (H (H l3))) yk) (E (Z (F (H (H l3))) yl) (E (Z (F (H (H l3))) wn) (E (Z (I (H (H l3))) wo) J))))))) (by decide +kernel)
lemma D8:T nQ aj 10 [lG]:=N (H (G (F l7))) (E wm (E v5 (E xM (E yk (E yl (E wn J)))))) (by decide +kernel)
lemma D9:T nQ aj 10 []:=B lG (F (G (F l7))) D7 D8
lemma Aj:X nQ aj 10:=subRefuteFrom_of_rootFree D9
lemma Fa:T jt aj 11 k6:=N (I (G (F l7))) (E Aj J) (by decide +kernel)
lemma Ea:X oa al 6:=U _ (G (H (F l7))) (Z (I (G (H lU))) tj)
lemma Eb:X oU al 7:=U _ (H (H (F l7))) (Z (G (G (H lY))) xu)
lemma Ec:X j9 al 10:=O (F (H (F l7))) (E yg (E tI (E (Y 3583 tE) (E Ea (E zY (E xT (E Eb J))))))) (by decide +kernel)
lemma E8:T jt al 11 mt:=N (I (H (F l7))) (E Ec J) (by decide +kernel)
lemma wp:X m7 au 4:=U _ (G (F (F l7))) (Z (F (H (F lW))) vI)
lemma vc:X qG ag 4:=U _ (H (F (F l7))) (Z (F (F (F l7))) wp)
lemma sL:X k5 ax 8:=O (I (F (F l7))) (E (Z (G (I (F l7))) rD) (E (Z (H (I (F l7))) vc) (E (Y 3831 qE) (E (Z (G (I (F l7))) sW) J)))) (by decide +kernel)
lemma El:T kg ax 10 []:=N (F (I (F l7))) (E sL J) (by decide +kernel)
lemma Ej:T kg ak 10 mx:=N (F (I (F l7))) (E sZ J) (by decide +kernel)
lemma Eh:T kg aI 10 pA:=N (F (I (F l7))) (E v0 J) (by decide +kernel)
lemma Ak:X mE a6 8:=U _ (I (I (F l7))) (Z (G (G (I l7))) sL)
lemma Ef:T kg a6 10 oW:=N (H (G (I l7))) (E Ak J) (by decide +kernel)
lemma Al:X k5 aE 8:=U _ (F (G (I l7))) (Z (G (G (I l7))) sL)
lemma Ed:T kg aE 10 jI:=N (F (I (F l7))) (E Al J) (by decide +kernel)
lemma wq:X ob ag 4:=U _ (I (G (I l7))) (Z (G (F (F lW))) pI)
lemma pF:X k5 INP_ALL 7:=U _ (G (H (I l7))) (Y 1359 rI)
lemma Ee:T kg ag 10 mo:=N (H (H (I l7))) (E (Y 3839 rt) (E tC (E (Y 3839 rB) (E (Y 3839 qL) (E zW (E wq (E v7 (E (Y 3839 pF) (E (Y 3839 rI) (E (Y 3839 qE) J)))))))))) (by decide +kernel)
lemma Eg:T kg ag 10 jI:=B pB (F (H (I l7))) Ed (rootFree_reqMono (I (H (I l7))) Ee)
lemma Ei:T kg ag 10 oW:=B kf (G (F (I l7))) Ef (rootFree_reqMono (H (F (I l7))) Eg)
lemma Ek:T kg ag 10 pA:=B 63 (F (F (I l7))) Eh Ei
lemma Em:T kg ag 10 mx:=B lG (I (F (I l7))) Ej Ek
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:((((((((((ag.all (fun a=>a==kk||ax.contains a))&&(checkNodeS jt lN lr i5 32 32 11 fW))&&(chkTr (unpackSw 0x2888567938947d78d881510240e71a) oo lJ aA bw))&&(checkNodeS jU li nP jb 32 33 9 fX))&&((((checkNodeS jU li nP jb 32 32 9 bl)&&(bi.all (fun a=>al.contains a)))&&(chkTr (unpackSw mr) pP ly aq bW))&&(chkTr (unpackSw lh) kD ly aq bW)))&&((((chkTr (unpackSw 0x1100920d114f00d04e28a20c8a282459651871c69e) 229432 mq ac aF)&&(chkTr (unpackSw 0x3cf30f5554956db61b0c30038617a1249189) oO mi ac bj))&&(checkNodeS up 12763188 3211272 oj mu 8530082 7 fY))&&(checkNodeS jU li nP jb mu 9050274 9 fZ)))&&((((chkTr (unpackSw 0x58a50954b4875cc4c811008f0d100d15204e8a271c) o6 ol INP_ALL f0)&&(chkTr (unpackSw mr) pP ly INP_ALL cp))&&(chkTr (unpackSw 0x6427466c46017056837c28c6844781885803) oa ld INP_ALL bH))&&(chkTr (unpackSw 0x10a0890cb14700c04840b3893ca44c30734828a2c78a28df5965d371c759) 3640 pk INP_ALL bF)))&&(((((((checkNodeS jU li nP jb pc 0x9659659659249249248e38e38e38a2861 9 f1)&&(ac.all (fun a=>a==jk||aq.contains a)))&&(jf.all (fun r=>[jk,jx,jp,jj].contains r)))&&(jg.all (fun r=>[jp,jx,jj].contains r)))&&((((checkNodeS j9 li m6 i9 32 32 10 cy)&&(chkTr (unpackSw 0x4e25e05644a359f52165c75c61d1e42e226019f2a32217a305014e0d201110d08f352450) nO kD ai aK))&&(chkTr (unpackSw 0x1e12e42a31a025f2226627647236216e069f7c38c68857828418044d549555534f30f3cf) q6 kK ai aN))&&(chkTr (unpackSw 0x1e32e429f1a026222165d7197df89f4d759304510135140d) mh nh ai a2)))&&((((chkTr (unpackSw 0x1e02e42a319f262221) mZ nh ai a2)&&(checkNodeS m8 3833593894 38706872321 je mu 9054370 9 f2))&&(chkTr (unpackSw 0x1c62042c12822431857d88168d38948557974d35d705209014d10e0cf01135e39c45941a3db31d) k8 m8 af cz))&&(cz.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x4c25c65444815855036427466c4601705683) mK k8 ad cA)&&(cA.all (fun a=>af.contains a)))&&(checkNodeS jt lN lr i5 32 33 11 f3))&&(checkNodeS jt lN lr i5 32 33 11 f4))))&&(((((((chkTr (unpackSw 0x1e02e42a319f2622216427467056016c4683) qn nh ai a2)&&(chkTr (unpackSw 0x3df3224644233a03615535146e261f7647236a16600c108285f820247208) my ng ai cl))&&(chkTr (unpackSw mr) mK kL INP_ALL dv))&&(chkTr (unpackSw 0x1580130d6095054117) k8 mK INP_ALL f5))&&((((chkTr (unpackSw 0x10b08a0c914700c04839044d8978168558d37987d469c759) oh qd INP_ALL dI)&&(checkNodeS wY 885178368 137428992 oj 32 32 6 f6))&&(chkTr (unpackSw uq) up wY INP_ALL f7))&&(checkNodeS jU li nP jb ke 2303756208290 8 f8)))&&((((chkTr (unpackSw 0x5550c36db2498613cf4d504365b1c97e134f) ur p9 INP_ALL ds)&&(chkTr (unpackSw 0x82268409651c20a3907461587a261601c48418a310705117642054) ut ur INP_ALL bo))&&(checkNodeS uu 885178368 64561938432 je mu 8530080 7 f9))&&(chkTr (unpackSw mk) 64440483900 uu INP_ALL ga)))&&((((chkTr (unpackSw 0xc0520980e410615e1cd21325f28c2d93943e041245a5615985db6e371e8a4) 47256177452 nu aj bp)&&(checkNodeS j9 li m6 i9 jk 37086439712 9 gb))&&(chkTr (unpackSw 0x2921e425819e2063633d731d38585479a8027467056426d561b683495504003) qk sc au cq))&&(checkNodeS j9 li m6 i9 n6 tY 9 gc))))&&(((((((checkNodeS j9 li m6 i9 n6 2146 9 ge)&&(chkTr (unpackSw nl) 3728270 sQ INP_ALL cR))&&(chkTr (unpackSw 0x5535143df3223a03614234640c10822472086d969a) 7518028231 3728270 INP_ALL gf))&&(checkNodeS wZ 3288334406 4347134337 0x3fffffffffffff oF 137312 8 gg))&&((((chkTr (unpackSw 0x7647236616df6a06224644233603e23a131f1c92477e185f0430c14d5553) uv wZ ag dJ)&&(dJ.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x56249f5214e35a05e43510451cb65d) 30072227612 uv ag dK))&&(dK.all (fun a=>ag.contains a))))&&((((checkNodeS j9 li m6 i9 32 32 9 gh)&&(checkNodeS w1 3221225536 4296802688 qU 0 0 3 []))&&(chkTr (unpackSw 0x1d52162d42972531987c38048c28858417864c45015c35855464820460861410c134f3904503cd65b69c75c6d9) 47256174636 w1 INP_ALL gi))&&(checkNodeS j9 li m6 i9 lg 0x9248e58a28a0 9 gj)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma En:T kg ag 10 []:=B kk (G (G (G l8))) El Em
lemma Am:X kg ag 10:=subRefuteFrom_of_rootFree En
lemma E6:T jt ag 11 la:=N (H (G (G l8))) (E Am J) (by decide +kernel)
lemma ym:X oo aA 7:=U _ (F (G (G l8))) (Z (I (I (G lX))) vN)
lemma Ex:T jU aA 9 []:=N (I (G (G l8))) (E ym J) (by decide +kernel)
lemma Ev:T jU ak 9 kI:=N (G (H (G l8))) (E sZ J) (by decide +kernel)
lemma Et:T jU bi 9 ry:=rootFree_of_subRefuteFrom _ (Z (H (H (G l8))) tI)
lemma Eo:X pP aq 6:=U _ (F (H (G l8))) (Z (F (H (F lY))) xx)
lemma Ep:X kD aq 6:=U _ (I (H (G l8))) (Z (F (H (F lY))) xx)
lemma yn:X 229432 ac 4:=U _ (G (F (G l8))) (Z (G (F (F lW))) pI)
lemma yo:X oO ac 4:=U _ (H (F (G l8))) (Z (H (F (H lY))) rF)
lemma wr:X up ac 7:=O (F (F (G l8))) (E rF (E yn (E yo (E tu J)))) (by decide +kernel)
lemma Er:T jU aq 9 jg:=N (I (F (G l8))) (E Eo (E Ep (E (Z (I (H (H l3))) wr) (E (Z (I (H (H l3))) wo) J)))) (by decide +kernel)
lemma tb:X o6 INP_ALL 5:=U _ (G (I (G l8))) (Y 1803 qE)
lemma qP:X pP INP_ALL 5:=U _ (H (I (G l8))) (Y 1799 pJ)
lemma sM:X oa INP_ALL 5:=U _ (F (I (G l8))) (Y 2842 sT)
lemma rT:X 3640 INP_ALL 3:=U _ (I (I (G l8))) (Y 1605 rJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:T jU ac 9 jf:=N (G (G (H l8))) (E (Y 4091 pF) (E wr (E wo (E tu (E (Y 4091 qE) (E (Y 4091 tb) (E (Y 4091 pJ) (E (Y 4091 qw) (E (Y 4091 qP) (E (Y 4091 sM) (E (Y 4091 sv) (E vV (E yo (E rF (E yn (E uY (E (Y 4091 rh) (E (Y 4091 qx) (E (Y 4091 rM) (E (Y 4091 rT) (E (Y 4091 rj) (E (Y 4091 ri) J)))))))))))))))))))))) (by decide +kernel)
lemma Eu:T jU ac 9 jg:=B jk (H (G (H l8))) Er (rootFree_reqMono (F (G (H l8))) Es)
lemma Ew:T jU ac 9 ry:=B jp (I (I (F l6))) Et (rootFree_reqMono (I (G (H l8))) Eu)
lemma Ey:T jU ac 9 kI:=B jx (F (F (G lZ))) Ev Ew
lemma Ez:T jU ac 9 []:=B jj (F (H (G lZ))) Ex Ey
lemma vd:X jU ac 9:=subRefuteFrom_of_rootFree Ez
lemma wt:X j9 ac 10:=O (G (H (H l8))) (E vd J) (by decide +kernel)
lemma E4:T jt ac 11 kv:=N (I (H (F l7))) (E wt J) (by decide +kernel)
lemma EA:X nO ai 6:=U _ (H (H (H l8))) (Z (H (H (I lW))) qC)
lemma yp:X q6 ai 6:=U _ (F (H (H l8))) (Z (H (G (I lW))) rp)
lemma EB:X mh ai 6:=U _ (I (H (H l8))) (Z (I (H (H lU))) tk)
lemma EC:X mZ ai 6:=U _ (G (F (H l8))) (Z (I (H (H lU))) tk)
lemma An:X m8 ai 9:=O (H (F (H l8))) (E EA (E yp (E EB (E EC J)))) (by decide +kernel)
lemma wu:X k8 af 9:=U _ (F (F (H l8))) (Z (I (F (H l8))) An)
lemma Ao:X mK ad 9:=U _ (G (I (H l8))) (Z (H (I (H l8))) wu)
lemma E2:T jt ad 11 k0:=N (F (I (H l8))) (E Ao J) (by decide +kernel)
lemma E0:T jt af 11 kT:=N (I (I (H l8))) (E wu J) (by decide +kernel)
lemma EO:X qn ai 6:=U _ (G (G (F l8))) (Z (I (H (H lU))) tk)
lemma EP:X my ai 6:=U _ (H (G (F l8))) (Z (I (G (G lY))) so)
lemma qQ:X mK INP_ALL 8:=U _ (F (G (F l8))) (Y 1895 rO)
lemma rV:X k8 INP_ALL 8:=U _ (I (G (F l8))) (Y 3687 qQ)
lemma rU:X oh INP_ALL 6:=U _ (G (H (F l8))) (Y 871 sy)
lemma Ap:X wY INP_ALL 6:=O (H (H (F l8))) (E v2 J) (by decide +kernel)
lemma tJ:X up INP_ALL 6:=U _ (F (H (F l8))) (Y 3868 Ap)
lemma ru:X jU INP_ALL 8:=O (I (H (F l8))) (E qw (E qP (E pF (E rT (E sM (E rU (E tJ J))))))) (by decide +kernel)
lemma wv:X ur INP_ALL 4:=U _ (G (F (F l8))) (Y 3628 s3)
lemma Aq:X ut INP_ALL 4:=U _ (H (F (F l8))) (Y 3372 wv)
lemma tK:X uu INP_ALL 7:=O (F (F (F l8))) (E u7 (E wv (E Aq (E Ap J)))) (by decide +kernel)
lemma tL:X 64440483900 INP_ALL 7:=U _ (I (F (F l8))) (Y 3900 tK)
lemma ED:X 47256177452 aj 6:=U _ (G (I (F l8))) (Z (F (F (G lU))) sU)
lemma EL:T j9 aj 9 []:=N (H (I (F l8))) (E (Y 2047 ru) (E (Y 2047 wv) (E (Y 2047 sC) (E (Y 2047 tL) (E ED (E (Y 2047 wd) J)))))) (by decide +kernel)
lemma EE:X qk au 7:=U _ (F (I (F l8))) (Z (I (G (F lZ))) rG)
lemma EJ:T j9 au 9 n0:=N (I (I (F l8))) (E EE (E (Y 3071 pF) J)) (by decide +kernel)
lemma EH:T j9 al 9 nq:=N (G (G (I l8))) (E Ag (E xT J)) (by decide +kernel)
lemma rv:X 3728270 INP_ALL 6:=U _ (H (G (I l8))) (Y 463 tD)
lemma ww:X 7518028231 INP_ALL 6:=U _ (F (G (I l8))) (Y 911 rv)
lemma Ar:X wZ ah 8:=O (I (G (I l8))) (E (Y 3967 xH) (E (Y 3967 yc) (E (Y 3967 ww) J))) (by decide +kernel)
lemma wx:X uv ag 8:=U _ (G (H (I l8))) (Z (H (H (I l8))) Ar)
lemma As:X 30072227612 ag 8:=U _ (F (H (I l8))) (Z (I (H (I l8))) wx)
lemma EF:T j9 ag 9 jm:=N (G (F (I l8))) (E As J) (by decide +kernel)
lemma yq:X w1 INP_ALL 3:=O (H (F (I l8))) J (by decide +kernel)
lemma At:X 47256174636 INP_ALL 3:=U _ (F (F (I l8))) (Y 490 yq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EG:T j9 INP_ALL 9 jf:=N (I (F (I l8))) (E ru (E tE (E wd (E sC (E At (E sM (E s3 (E wv J)))))))) (by decide +kernel)
abbrev vg:List St:=(Rq jt lN gm INP_ALL jy i5 qA 0x268a49659659659659228a38e3 11).flatMap (kidsL jt i5 qA 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ET:(Rq jt lN gm INP_ALL jy i5 qA 0x268a49659659659659228a38e3 11).all (fun s=>!isGoalW lN s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ES:(vg.take 6).all (Fn jt lN lr i5 qA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ER:((vg.drop 6).take 25).all (Fn jt lN lr i5 qA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EQ:(vg.drop 31).all (Fn jt lN lr i5 qA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:((((((((((INP_ALL.all (fun a=>a==jj||au.contains a))&&(INP_ALL.all (fun a=>a==jk||aj.contains a)))&&(checkNodeS jt lN lr i5 lg 0x8659628a2924 11 gk))&&(chkTr (unpackSw 0xb30848960c78a0514cf6527d00976988160e36e4706) jH jH ae dL))&&((((dL.all (fun a=>ao.contains a))&&(checkNodeS jt lN lr i5 32 33 11 cT))&&(chkTr (unpackSw 0x3511cb7e30454d765d) 203889 wU INP_ALL cO))&&(chkTr (unpackSw 0x5535145983c730a38834940c44b0c108210685f8208a46d969a71e) 9701733 ng INP_ALL bE)))&&((((chkTr (unpackSw mk) qn mZ INP_ALL cM)&&(chkTr (unpackSw 0x3512e419f2622211e32a01580130d609505711465d) mB wU INP_ALL cO))&&(chkTr (unpackSw 0x1170980d615501305439220c82469e) ql qd INP_ALL dI))&&(chkTr (unpackSw 0x970e315100b05d3983e430c35e21325f1d98167dc4db) jH jH au bk)))&&((((checkNodeS jt lN lr i5 qo 0x8668a49659659659659228a38e3 11 gl)&&(checkNodeS jt lN lr i5 qA 0x268a49659659659659228a38e3 11 gm))&&(jy.all (fun r=>[jj,63,pB,lG,kk,kf,jP,jx,jp,jk].contains r)))&&(INP_ALL.all (fun a=>a==pB||ae.contains a))))&&(((((((jJ.all (fun r=>[pB,63,lG,kk,kf,jP,jx,jp,jk].contains r))&&(jL.all (fun r=>[kf,63,lG,kk,jP,jx,jp,jk].contains r)))&&(j0.all (fun r=>[kk,63,lG,jP,jx,jp,jk].contains r)))&&(INP_ALL.all (fun a=>a==63||ad.contains a)))&&((((INP_ALL.all (fun a=>a==lG||ac.contains a))&&(kv.all (fun r=>[jx,jP,jp,jk].contains r)))&&(la.all (fun r=>[jp,jP,jk].contains r)))&&(mt.all (fun r=>[jk,jP].contains r))))&&((((INP_ALL.all (fun a=>a==jP||ao.contains a))&&(chkTr (unpackSw 0x11d09b0dc15e01905a) 66537905984 jt INP_ALL cB))&&(chkTr (unpackSw nl) r8 sg ad bX))&&(chkTr (unpackSw oL) oo oc INP_ALL dh)))&&((((chkTr (unpackSw 0x5444835014c55825c630f3510e202109f0631201642621a121f1e32a02e461b65d) pZ oo INP_ALL gn)&&(checkNodeS m9 w2 12884910473 jb lR 546187554 9 gp))&&(chkTr (unpackSw 0x1140a00c815a00e41339f3c74592962222dc89882485c8de7997da5185dd69e) 46171077355 m9 ah b6))&&(b6.all (fun a=>ad.contains a)))))&&(((((((checkNodeS jv lO lt i5 n6 2209 11 gq)&&(chkTr (unpackSw 0x419030a49662279c0451d134b4d76637dd08520b39151769d8232917232d2764) p8 o7 al bs))&&(checkNodeS nc 3221278742 30064844809 BE jk 37053417762 9 gr))&&(checkNodeS nc 3221278742 30064844809 BE lR 546195746 9 gt))&&((((chkTr (unpackSw 0x10708d0d315905f40c3923d845e31936420c2572dd1e38248548da59d51e55e5db4994da6de) 37590284515 nc ao dM)&&(dM.all (fun a=>ad.contains a)))&&(checkNodeS jv lO lt i5 32 33 11 gu))&&(chkTr (unpackSw 0x2d128d1ce25019220f44d40d8c58817c284478680375d7195d7593141101) 45097328682 kK ac aN)))&&((((checkNodeS uw 2160230450 60132237320 je lg 0x862924923823 9 gv)&&(chkTr (unpackSw 0x1070810d314d01905f40c38d3d831e36420725719d1e381f85479a51349c699) 46182349504 uw aj dN))&&(dN.all (fun a=>ac.contains a)))&&(checkNodeS jv lO lt i5 n6 tY 11 gw)))&&((((chkTr (unpackSw 0x1ce24f2102912d218d5550c36db861) mj nM af cs)&&(chkTr (unpackSw 0x58a51c4845d04e221d1852d11e309914d05f41d39b3dc31945b36181a8da69e) nB mj al bB))&&(bB.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x2086a008281451a38e28871410289a5a040e6e285661f7937648d8) oB nB al dO))))&&(((((((dO.all (fun a=>al.contains a))&&(chkTr (unpackSw ux) nz oB al dP))&&(dP.all (fun a=>al.contains a)))&&(chkTr (unpackSw lB) lE kW al cC))&&((((cC.all (fun a=>ac.contains a))&&(checkNodeS jv lO lt i5 n6 2146 11 gx))&&(chkTr (unpackSw 0x11f08d0d31410070594243923d844730c35e2a32242572df1a31dd8a18558df7db59b51e5545d949d4da71e6996da) nS k5 an bn))&&(checkNodeS kp q8 qp jb 32 32 9 dQ)))&&((((checkNodeS kp q8 qp jb 32 33 9 gy)&&(chkTr (unpackSw 0x4845104e258a5dc3dc30639236440c45e08605f10715920c1e32dd8248da69e) kp m9 ao b6))&&(chkTr (unpackSw 0x20e2c229426019a7ce80f8c389584f79b5115c555149d0920d201e35a38d45e41d3db3196d9) nS k5 aA bn))&&(chkTr (unpackSw mr) uy mD INP_ALL di)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma EI:T j9 INP_ALL 9 jm:=B jx (I (H (G l5))) EF EG
lemma EK:T j9 INP_ALL 9 nq:=B jp (G (F (G l5))) EH EI
lemma EM:T j9 INP_ALL 9 n0:=B jj (G (G (G l9))) EJ EK
lemma EN:T j9 INP_ALL 9 []:=B jk (H (G (G l9))) EL EM
lemma yr:X j9 INP_ALL 9:=subRefuteFrom_of_rootFree EN
lemma EY:T jt ai 11 j0:=N (F (G (G l9))) (E EO (E EP (E (Y 4063 qQ) (E (Y 4063 rV) (E (Y 4063 rR) (E (Y 4063 pH) (E (Y 4063 qL) (E (Y 4063 yr) J)))))))) (by decide +kernel)
lemma yu:X jH ae 9:=U _ (I (G (G l9))) (Z (G (H (G l9))) vb)
lemma EW:T jt ae 11 jL:=N (H (H (G l9))) (E yu J) (by decide +kernel)
lemma tM:X 203889 INP_ALL 5:=U _ (F (H (G l9))) (Y 2247 sr)
lemma yv:X 9701733 INP_ALL 5:=U _ (I (H (G l9))) (Y 1677 pb)
lemma tc:X qn INP_ALL 5:=U _ (G (F (G l9))) (Y 2424 vu)
lemma ve:X mB INP_ALL 5:=U _ (H (F (G l9))) (Y 2247 sr)
lemma vf:X ql INP_ALL 6:=U _ (F (F (G l9))) (Y 871 sy)
lemma Au:X jH au 9:=U _ (I (F (G l9))) (Z (G (I (G l7))) sK)
lemma EU:T jt au 11 jJ:=N (G (I (G l9))) (E (Y 3071 rI) (E (Y 3071 pF) (E (Y 3071 rt) (E (Y 3071 qQ) (E (Y 3071 rO) (E (Y 3071 sy) (E (Y 3071 qP) (E (Y 3071 rf) (E (Y 3071 tM) (E (Y 3071 qw) (E (Y 3071 qy) (E (Y 3071 yv) (E (Y 3071 tc) (E (Y 3071 ve) (E (Y 3071 vf) (E (Y 3071 rV) (E (Y 3071 s3) (E Au J)))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EV:T jt INP_ALL 11 jy:=N (H (I (G l9))) (E rI (E pF (E rt (E qQ (E rO (E sy (E qP (E rf (E tM (E qw (E qy (E yv (E tc (E ve (E vf (E rV (E s3 J))))))))))))))))) (expandR jt lN lr i5 qA 8 (Rq jt lN gm INP_ALL jy i5 qA 0x268a49659659659659228a38e3 11) ET (all_first vg (Fn jt lN lr i5 qA 10) 6 ES (all_next vg (Fn jt lN lr i5 qA 10) 6 25 ER EQ)))
lemma EX:T jt INP_ALL 11 jJ:=B jj (G (G (G l9))) EU (rootFree_reqMono (F (I (G l9))) EV)
lemma EZ:T jt INP_ALL 11 jL:=B pB (I (I (G l9))) EW (rootFree_reqMono (G (G (H l9))) EX)
lemma E1:T jt INP_ALL 11 j0:=B kf (H (G (F l5))) EY (rootFree_reqMono (H (G (H l9))) EZ)
lemma E3:T jt INP_ALL 11 kT:=B kk (I (G (F l5))) E0 (rootFree_reqMono (F (G (H l9))) E1)
lemma E5:T jt INP_ALL 11 k0:=B 63 (I (G (H l9))) E2 E3
lemma E7:T jt INP_ALL 11 kv:=B lG (G (H (H l9))) E4 E5
lemma E9:T jt INP_ALL 11 la:=B jx (I (H (G l5))) E6 (rootFree_reqMono (H (H (H l9))) E7)
lemma Fb:T jt INP_ALL 11 mt:=B jp (G (F (G l5))) E8 (rootFree_reqMono (F (H (H l9))) E9)
lemma Fd:T jt INP_ALL 11 k6:=B jk (H (G (G l9))) Fa (rootFree_reqMono (I (H (H l9))) Fb)
lemma Fe:T jt INP_ALL 11 []:=B jP (G (F (H l9))) Fc Fd
lemma tN:X jt INP_ALL 11:=subRefuteFrom_of_rootFree Fe
lemma th:X 66537905984 INP_ALL 11:=U _ (H (F (H l9))) (Y 3951 tN)
lemma Av:X r8 ad 6:=U _ (F (F (H l9))) (Z (H (F (I lY))) vY)
lemma sN:X oo INP_ALL 5:=U _ (I (F (H l9))) (Y 1820 v2)
lemma rW:X pZ INP_ALL 5:=U _ (G (I (H l9))) (Y 1805 sN)
lemma wy:X m9 ad 9:=O (H (I (H l9))) (E tq (E ts (E Av (E (Y 4094 rW) (E ta J))))) (by decide +kernel)
lemma yw:X 46171077355 ah 9:=U _ (F (I (H l9))) (Z (I (I (H l9))) wy)
lemma F7:T jv ah 11 []:=N (G (G (F l9))) (E yw (E ya J)) (by decide +kernel)
lemma Ff:X p8 al 6:=U _ (H (G (F l9))) (Z (I (H (I lV))) vF)
lemma Fg:T nc aJ 9 []:=N (F (G (F l9))) (E (Z (G (H (I l6))) tp) (E (Z (G (H (I l6))) qH) (E (Z (G (H (I l6))) ts) (E (Y 3582 rW) (E (Z (G (H (I l6))) sD) (E (Z (H (H (I l6))) Ff) J)))))) (by decide +kernel)
lemma Fh:T nc ad 9 mn:=N (I (G (F l9))) (E tp (E qH (E ts (E (Y 4094 rW) (E sD J))))) (by decide +kernel)
lemma Fi:T nc ad 9 []:=B jp (H (F (G l7))) Fg Fh
lemma Aw:X nc ad 9:=subRefuteFrom_of_rootFree Fi
lemma yx:X 37590284515 ao 9:=U _ (G (H (F l9))) (Z (H (H (F l9))) Aw)
lemma F5:T jv ao 11 jl:=N (F (H (F l9))) (E yx J) (by decide +kernel)
lemma Fj:X 45097328682 ac 6:=U _ (I (H (F l9))) (Z (H (G (I lW))) rp)
lemma wz:X uw ac 9:=O (G (F (F l9))) (E (Y 4091 s4) (E re (E (Y 4091 s5) (E rF (E zQ (E yn (E Fj (E sq J)))))))) (by decide +kernel)
lemma wB:X 46182349504 aj 9:=U _ (H (F (F l9))) (Z (F (F (F l9))) wz)
lemma F3:T jv aj 11 jC:=N (I (F (F l9))) (E wB (E wn J)) (by decide +kernel)
lemma wC:X mj af 8:=U _ (G (I (F l9))) (Z (I (H (I lZ))) v4)
lemma Ax:X nB al 8:=U _ (H (I (F l9))) (Z (F (I (F l9))) wC)
lemma Ay:X oB al 8:=U _ (I (I (F l9))) (Z (G (G (I l9))) Ax)
lemma Fk:X nz al 8:=U _ (H (G (I l9))) (Z (F (G (I l9))) Ay)
lemma Az:X lE al 9:=U _ (I (G (I l9))) (Z (G (H (I l9))) sG)
lemma F1:T jv al 11 jo:=N (H (H (I l9))) (E Fk (E Az J)) (by decide +kernel)
lemma Fl:X nS an 8:=U _ (F (H (I l9))) (Z (G (G (I l7))) sL)
lemma Fv:T kp an 9 []:=N (I (H (I l9))) (E Fl J) (by decide +kernel)
lemma Ft:T kp aq 9 jl:=N (G (F (I l9))) (E zR J) (by decide +kernel)
lemma AA:X kp ao 9:=U _ (H (F (I l9))) (Z (I (I (H l9))) wy)
lemma Fr:T kp ap 9 jV:=rootFree_of_subRefuteFrom _ (Z (H (I (F l6))) AA)
lemma Fm:X nS aA 8:=U _ (F (F (I l9))) (Z (G (G (I l7))) sL)
lemma Fp:T kp aA 9 jo:=N (I (H (I l9))) (E Fm J) (by decide +kernel)
lemma td:X uy INP_ALL 7:=U _ (I (F (I l9))) (Y 935 rH)
abbrev yB:List St:=(Rq jv lO gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11).flatMap (kidsL jv i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FN:(Rq jv lO gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11).all (fun s=>!isGoalW lO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FM:(yB.take 15).all (Fn jv lO lt i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FL:(yB.drop 15).all (Fn jv lO lt i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:((((((((((chkTr (unpackSw 0x5841017032818824060d36d52538543d814d74f2cd8ce05f6611df099219007) nS uy INP_ALL gz)&&(chkTr (unpackSw 0x3cd5414845c65855034c26c46017467056836420c185f247) 200753 mi ac bj))&&(checkNodeS kp q8 qp jb ke 2443376208161 9 gA))&&(jM.all (fun r=>[jj,jP,jq,jk].contains r)))&&((((jV.all (fun r=>n1.contains r))&&(chkTr (unpackSw 0x3d530344f40939b3614845d558a51c4e260675b70c66414310705f8e18882c9) m9 kp ag dR))&&(dR.all (fun a=>ac.contains a)))&&(chkTr (unpackSw mR) 1864128 ud INP_ALL bD)))&&((((checkNodeS w3 3221246016 4296810880 j7 oF 141473 6 gB)&&(checkNodeS sR 20486 1843201 ns 0 0 4 []))&&(checkNodeS q5 q1 4296810497 ja 32 34 7 gC))&&(checkNodeS nT w2 12888842633 i9 ke 2374588840163 10 gD)))&&((((checkNodeS nT w2 12888842633 i9 jk 34922707171 10 gE)&&(checkNodeS jv lO lt i5 32 32 11 gF))&&(checkNodeS jv lO lt i5 32 34 11 gG))&&(checkNodeS jv lO lt i5 32 34 11 dq)))&&(((((((checkNodeS jv lO lt i5 32 34 11 gH)&&(chkTr (unpackSw 0x12309f0e116202406038d3cd44d2972132552d61981d482485f5185536996d9759) mH q7 ai b4))&&(checkNodeS jv lO lt i5 32 34 11 dS))&&(checkNodeS jv lO lt i5 32 34 11 gI))&&((((chkTr (unpackSw 0x4d36591c77df04d1520d000e11108f) mG nO INP_ALL dD)&&(chkTr (unpackSw 0x5544942a32212601a22e41df11108f0ce01015204d3cd30e85f7a06da61a) 40812306470 oh INP_ALL dT))&&(chkTr (unpackSw 0x44f3cf2d51932582161d42978e18611560130d509805411775b6db) nF nt INP_ALL ca))&&(chkTr (unpackSw t0) p5 os INP_ALL gJ)))&&((((chkTr (unpackSw px) 39738298405 oh INP_ALL dT)&&(chkTr (unpackSw 0x2476d90c185f5533cd28771910189f59340d20769908181f51338d) 143395 q0 ah b2))&&(checkNodeS ml w4 uz jb oq 0x238638628a28628e28a1 8 gK))&&(chkTr (unpackSw 0x82469e08651820c392) uA pm aj cD)))&&((((cD.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x6546d6717758695613) mH uA aj cD))&&(cD.all (fun a=>aj.contains a)))&&(checkNodeS ml w4 uz jb lC 0x1f8628a28628e28a1 8 gL))))&&(((((((checkNodeS ml w4 uz jb kJ 0x8628a28628e28a1 8 gM)&&(chkTr (unpackSw 0x2892c98a18e110314340f44f5955d571b75b) 16106128335 qj INP_ALL dC))&&(chkTr (unpackSw 0x4e25ca48459c51066374b6056911e418621278280e08d) 46170901227 mF INP_ALL bY))&&(chkTr (unpackSw ux) t6 o2 INP_ALL cb))&&((((chkTr (unpackSw 0x28c1cc8a47e40d60131180571540953d631341435845739571e65e) qq ks INP_ALL cS)&&(checkNodeS BF 612368422 35129728 ja 32 32 4 gN))&&(chkTr (unpackSw 0x68f80f7528d264e7ce7118916d085060d78d) 10119590 BF INP_ALL gO))&&(chkTr (unpackSw kF) 11184768 ut INP_ALL gP)))&&((((checkNodeS jv lO lt i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11 gQ)&&(jE.all (fun r=>[kf,pB,lG,kk,jP,jq,jx,jp,jk].contains r)))&&(j5.all (fun r=>[jx,jP,jq,jp,jk].contains r)))&&(js.all (fun r=>n2.contains r))))&&((((jo.all (fun r=>pd.contains r))&&(chkTr (unpackSw 0x74d7076596d369f60144e4083413d43a03022c12811c22582241868e08a07df8557831421010d75d45944d3) qr j4 ah b7))&&(b7.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x58a5225504845dc4d028922124f1832db1e211b0a40d200615e05c4223a03ce31c45a8a179b8dd61e) nU j4 ah b7))))&&(((((((checkNodeS jw lP lu jh n6 tY 11 gR)&&(chkTr (unpackSw 0x49c5224d058a5c431a3a04084420dc01909f05a10715919d2232dd79b8db61e) 31632656192 jH ao bk))&&(checkNodeS jw lP lu jh n6 tY 11 gS))&&(checkNodeS jw lP lu jh n6 2210 11 gT))&&((((chkTr (unpackSw 0x11f0810d914d01304742339f3dd46331734b2a121325b2df1951d38a281985c8dd7967db59b55a5d94946de) qs mz au bN)&&(chkTr (unpackSw 0x8a128971b10359540f8e12c975b1435d544f) qt qs ag cE))&&(cE.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x10309b0d514f00906141b39d3d745b30b36329521c2562d71961e289c8198538d57967d659951a5545dc69e) 119275975 nu ag bp)))&&((((chkTr (unpackSw 0x904f09b0d511b1611cd2192532992df31935139d3d741b4634994db51a55b59d5e061f66369e6e07217647e1864) 238551950 nu ag bp)&&(chkTr (unpackSw 0x10708d0d915305f4093db45536125d2d71e385a8d459d51b55c5dc4994da6de) qr jG ag bC))&&(bC.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x470930d911f14d1931c921525b2a12cf31f3613973dd4234634d555a5a05e161f6606a16de7247637e1863) 15270937472 tZ ag dU)))&&((((dU.all (fun a=>ae.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma rX:X nS INP_ALL 7:=U _ (G (G (G lS))) (Y 2727 td)
lemma Fo:X 200753 ac 4:=U _ (H (G (G lS))) (Z (H (F (H lY))) rF)
lemma Fq:T kp ac 9 jM:=N (F (G (G lS))) (E (Y 4091 rX) (E xC (E sp (E Fo (E xz (E (Y 4091 ps) (E (Y 4091 qJ) J))))))) (by decide +kernel)
lemma Fs:T kp ac 9 jo:=B jj (F (H (G lZ))) Fp (rootFree_reqMono (I (G (G lS))) Fq)
lemma Fu:T kp ac 9 jV:=B jP (G (I (G lZ))) Fr Fs
lemma Fw:T kp ac 9 jl:=B jk (H (G (H l8))) Ft (rootFree_reqMono (G (H (G lS))) Fu)
lemma Fx:T kp ac 9 []:=B jq (G (F (G lZ))) Fv Fw
lemma wD:X kp ac 9:=subRefuteFrom_of_rootFree Fx
lemma wE:X m9 ag 9:=U _ (H (H (G lS))) (Z (F (H (G lS))) wD)
lemma yy:X 1864128 INP_ALL 3:=U _ (I (H (G lS))) (Y 1830 xO)
lemma AB:X w3 af 6:=O (G (F (G lS))) (E (Y 4087 sF) (E (Y 4087 yy) (E (Y 4087 yq) J))) (by decide +kernel)
lemma Fy:X sR ax 4:=O (H (F (G lS))) J (by decide +kernel)
lemma Fz:X q5 ax 7:=O (F (F (G lS))) (E Fy J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FA:T nT ax 10 []:=N (I (F (G lS))) (E (Z (H (I (F l7))) tC) (E (Y 3831 tD) (E (Y 3831 ww) (E (Z (H (I (F l7))) wx) (E (Z (H (I (F l7))) wE) (E (Z (G (I (F l7))) AB) (E Fz J))))))) (by decide +kernel)
lemma FB:T nT ag 10 mx:=N (G (I (G lS))) (E (Y 3839 qO) (E tC (E (Y 3839 tD) (E (Y 3839 ww) (E wx (E wE J)))))) (by decide +kernel)
lemma FC:T nT ag 10 []:=B kk (G (G (G l8))) FA FB
lemma AC:X nT ag 10:=subRefuteFrom_of_rootFree FC
lemma FZ:T jv ag 11 js:=N (H (I (G lS))) (E AC J) (by decide +kernel)
lemma FX:T jv af 11 j5:=N (F (I (G lS))) (E v3 J) (by decide +kernel)
lemma FV:T jv ac 11 kA:=N (I (I (G lS))) (E sE J) (by decide +kernel)
lemma FT:T jv ae 11 kq:=N (G (G (H lS))) (E w9 J) (by decide +kernel)
lemma yz:X mH ai 8:=U _ (H (G (H lS))) (Z (G (H (F l6))) ta)
lemma FQ:T jv ai 11 kh:=N (F (G (H lS))) (E yz J) (by decide +kernel)
lemma FO:T jv ad 11 jE:=N (I (G (H lS))) (E ta J) (by decide +kernel)
lemma te:X mG INP_ALL 5:=U _ (G (H (H lS))) (Y 2281 s8)
lemma wF:X 40812306470 INP_ALL 6:=U _ (H (H (H lS))) (Y 2831 rU)
lemma vh:X nF INP_ALL 5:=U _ (F (H (H lS))) (Y 2726 rn)
lemma sO:X p5 INP_ALL 5:=U _ (I (H (H lS))) (Y 485 qD)
lemma wG:X 39738298405 INP_ALL 6:=U _ (G (F (H lS))) (Y 2831 rU)
lemma FD:X 143395 ah 4:=U _ (H (F (H lS))) (Z (G (F (G l3))) u0)
lemma FH:T ml ah 8 []:=N (F (F (H lS))) (E (Y 3967 qO) (E (Y 3967 te) (E (Y 3967 tc) (E (Y 3967 rk) (E (Y 3967 qD) (E (Y 3967 wF) (E (Y 3967 vh) (E (Y 3967 s8) (E (Y 3967 sO) (E (Y 3967 wG) (E uW (E xq (E FD J))))))))))))) (by decide +kernel)
lemma yA:X uA aj 8:=U _ (I (F (H lS))) (Z (G (I (H lS))) wf)
lemma FE:X mH aj 8:=U _ (H (I (H lS))) (Z (F (I (H lS))) yA)
lemma FF:T ml aj 8 jl:=N (I (I (H lS))) (E (Y 2047 qO) (E (Y 2047 te) (E (Y 2047 tc) (E (Y 2047 rk) (E (Y 2047 qD) (E (Y 2047 wF) (E (Y 2047 vh) (E (Y 2047 s8) (E (Y 2047 sO) (E (Y 2047 wG) (E FE J))))))))))) (by decide +kernel)
lemma FG:T ml INP_ALL 8 jV:=N (G (G (F lS))) (E qO (E te (E tc (E rk (E qD (E wF (E vh (E s8 (E sO (E wG J)))))))))) (by decide +kernel)
lemma FI:T ml INP_ALL 8 jl:=B jk (H (G (G l9))) FF (rootFree_reqMono (G (H (G lS))) FG)
lemma FJ:T ml INP_ALL 8 []:=B jq (G (H (F l5))) FH FI
lemma tO:X ml INP_ALL 8:=subRefuteFrom_of_rootFree FJ
lemma AD:X 16106128335 INP_ALL 7:=U _ (H (G (F lS))) (Y 1763 wc)
lemma vi:X 46170901227 INP_ALL 7:=U _ (F (G (F lS))) (Y 2283 qK)
lemma qR:X t6 INP_ALL 5:=U _ (I (G (F lS))) (Y 1675 rc)
lemma AE:X qq INP_ALL 5:=U _ (G (H (F lS))) (Y 1635 qy)
lemma FK:X BF INP_ALL 4:=O (H (H (F lS))) (E zZ J) (by decide +kernel)
lemma tP:X 10119590 INP_ALL 4:=U _ (F (H (F lS))) (Y 2459 FK)
lemma rY:X 11184768 INP_ALL 4:=U _ (I (H (F lS))) (Y 3636 Aq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FP:T jv INP_ALL 11 j1:=N (G (F (F lS))) (E tO (E rH (E qK (E td (E AD (E vi (E sy (E tD (E rv (E rU (E v9 (E vf (E ww (E qO (E wF (E wG (E rn (E zL (E tA (E xG (E xV (E te (E qD (E sO (E tw (E sr (E ss (E s5 (E rW (E xF (E zK (E su (E qR (E vh (E s8 (E sM (E tc (E yv (E AE (E tP (E rK (E sF (E rY (E qN (E rk (E s7 (E yy (E yq (E v8 (E At (E sl (E u3 (E v6 J))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR jv lO lt i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 8 (Rq jv lO gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11) FN (all_first yB (Fn jv lO lt i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10) 15 FM FL))
lemma FR:T jv INP_ALL 11 jE:=B 63 (I (G (H l9))) FO FP
lemma FU:T jv INP_ALL 11 kh:=B kf (H (G (F l5))) FQ (rootFree_reqMono (H (F (F lS))) FR)
lemma FW:T jv INP_ALL 11 kq:=B pB (I (I (G l9))) FT FU
lemma FY:T jv INP_ALL 11 kA:=B lG (G (H (H l9))) FV FW
lemma F0:T jv INP_ALL 11 j5:=B kk (I (G (F l5))) FX FY
lemma F2:T jv INP_ALL 11 js:=B jx (I (H (G l5))) FZ (rootFree_reqMono (F (F (F lS))) F0)
lemma F4:T jv INP_ALL 11 jo:=B jp (G (F (G l5))) F1 (rootFree_reqMono (I (F (F lS))) F2)
lemma F6:T jv INP_ALL 11 jC:=B jk (H (G (G l9))) F3 (rootFree_reqMono (G (I (F lS))) F4)
lemma F8:T jv INP_ALL 11 jl:=B jP (G (F (H l9))) F5 F6
lemma F9:T jv INP_ALL 11 []:=B jq (G (H (F l5))) F7 F8
lemma tT:X jv INP_ALL 11:=subRefuteFrom_of_rootFree F9
lemma AF:X qr ah 9:=U _ (H (I (F lS))) (Z (F (I (F lS))) rQ)
lemma AG:X nU ah 9:=U _ (I (I (F lS))) (Z (F (I (F lS))) rQ)
lemma GD:T jw ah 11 []:=N (G (G (I lS))) (E AF (E AG J)) (by decide +kernel)
lemma AH:X 31632656192 ao 9:=U _ (H (G (I lS))) (Z (G (I (G l7))) sK)
lemma GB:T jw ao 11 jl:=N (F (G (I lS))) (E vb (E AH J)) (by decide +kernel)
lemma Gz:T jw al 11 jC:=N (I (G (I lS))) (E Ax (E Ay J)) (by decide +kernel)
lemma yC:X qs au 8:=U _ (G (H (I lS))) (Z (G (F (F lV))) re)
lemma wH:X qt ag 8:=U _ (H (H (I lS))) (Z (F (H (I lS))) yC)
lemma Ga:X 119275975 ag 6:=U _ (I (H (I lS))) (Z (F (F (G lU))) sU)
lemma AI:X 238551950 ag 6:=U _ (G (F (I lS))) (Z (F (F (G lU))) sU)
lemma AJ:X qr ag 9:=U _ (H (F (I lS))) (Z (F (F (I lS))) rs)
lemma Gb:X 15270937472 ag 6:=U _ (I (F (I lS))) (Z (G (I (I lS))) xd)
abbrev vj:List St:=(Rq jw lP g0 INP_ALL ji jh pc 0x9a29a59659659659659659659238e38e5 11).flatMap (kidsL jw jh pc 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gh:(Rq jw lP g0 INP_ALL ji jh pc 0x9a29a59659659659659659659238e38e5 11).all (fun s=>!isGoalW lP s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gg:(vj.take 5).all (Fn jw lP lu jh pc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gf:((vj.drop 5).take 25).all (Fn jw lP lu jh pc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ge:(vj.drop 30).all (Fn jw lP lu jh pc 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ma:((((((((((checkNodeS 16361718735 3288334918 13073383817 0x7ffffffffffffffffffffff ke 2440137939107 10 gU)&&(checkNodeS jw lP lu jh 32 32 11 gV))&&(checkNodeS jw lP lu jh n6 2209 11 gW))&&(chkTr (unpackSw 0x840c518d1ce21025128f2d23913d14994da51c55d59b5de69d6dd822863) qt mj ar bB))&&((((checkNodeS jw lP lu jh 32 34 11 gX)&&(checkNodeS jw lP lu jh 32 34 11 gY))&&(checkNodeS jw lP lu jh 32 33 11 cT))&&(chkTr (unpackSw 0x51455429120e24f18d2d21d011d09a0db01915e05c4233a03e131f46436269c6da) nU j4 ai b7)))&&((((checkNodeS jw lP lu jh 32 33 11 gZ)&&(chkTr (unpackSw 0x26019f2a31e22e42210d40131170561580953d63134173544583955546da) nE ks INP_ALL cS))&&(chkTr (unpackSw uB) 20406076627 mF INP_ALL bY))&&(chkTr (unpackSw 0x54948a50b4c85875cc3db31c39d35a41945e0e10220a306011f16424b18985d79b8197da89c8de) mv ng INP_ALL bE)))&&((((chkTr (unpackSw 0x4e05df5614a45a35226487476c960c70b68a1410c344d3cf) nA ld INP_ALL bH)&&(chkTr (unpackSw 0x2476d90c185f5533cd1c76590417df4d334d) 357827904 mX INP_ALL cL))&&(chkTr (unpackSw 0x2086820a081451a38e28872011489a58240e6c40e28566540547d460101f7937461648d8) o5 mX INP_ALL cL))&&(checkNodeS jw lP lu jh pc 0x9a29a59659659659659659659238e38e5 11 g0)))&&(((((((ji.all (fun r=>[kf,63,pB,kk,q9,jP,jq,jx,jp,jj].contains r))&&(jF.all (fun r=>[pB,63,kk,q9,jP,jq,jx,jp,jj].contains r)))&&(INP_ALL.all (fun a=>a==q9||ar.contains a)))&&(jA.all (fun r=>[jj,jP,jq,jx,jp].contains r)))&&((((kz.all (fun r=>[jx,jP,jq,jp].contains r))&&(lj.all (fun r=>[jp,jP,jq].contains r)))&&(chkTr (unpackSw 0x39069c51620a822084) 62292467712 nK ah bo))&&(checkNodeS ju lQ lv i5 n6 2146 11 g1)))&&((((chkTr (unpackSw 0x10608640c38b3ca44930734828920c8a482459851871e69e) oX jG ae bC)&&(chkTr (unpackSw 0x1e421229e25818680e89a85478251059c48408d11941b) oX oX aj dV))&&(dV.all (fun a=>ae.contains a)))&&(checkNodeS ju lQ lv i5 n6 tY 11 g2)))&&((((chkTr (unpackSw 0x3d830640c39e36448458a51c4e26c460174670768165f0031090617a1888189) mP k8 al cA)&&(chkTr (unpackSw pt) mB kD af aK))&&(chkTr (unpackSw oY) 13581504 og af aY))&&(checkNodeS jR nj m3 jb ke 2304862996578 9 g3))))&&(((((((chkTr (unpackSw nV) 62277267130 jR al cF)&&(cF.all (fun a=>af.contains a)))&&(checkNodeS ju lQ lv i5 n6 tY 11 g4))&&(chkTr (unpackSw 0x6130137171177581586540546d60d6695095) nM qs au cE))&&((((chkTr (unpackSw nW) jG jG au bC)&&(checkNodeS ju lQ lv i5 n6 2146 11 g5))&&(checkNodeS ju lQ lv i5 32 33 11 g6))&&(checkNodeS ju lQ lv i5 32 34 11 dS)))&&((((checkNodeS ju lQ lv i5 32 33 11 g7)&&(chkTr (unpackSw 0x24785f5530c13cd6d9) pC mP INP_ALL cQ))&&(checkNodeS ju lQ lv i5 mU mV 11 g8))&&(chkTr (unpackSw 0x2119530348961b78f04f1c93614d565b7c32150e32573c554b6dd8511114231642d8464) qi mD aw cn)))&&((((checkNodeS jG pg oK jb 32 32 9 g9)&&(chkTr (unpackSw 0x8420a39051669c822) 28998217728 mj af bB))&&(checkNodeS jG pg oK jb 32 32 9 hk))&&(chkTr (unpackSw nW) jG jG al dW))))&&(((((((dW.all (fun a=>af.contains a))&&(aD.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x1210a00e316202405f42039f3e14633223642892082482c818889f8248605955145545d449471b69a6da75a61a) nJ lJ aG bw))&&(checkNodeS jG pg oK jb 32 33 9 hB))&&((((chkTr (unpackSw t8) qF ng INP_ALL bE)&&(chkTr (unpackSw 0x5444835014c55825c630f3510ca00908704b10814c1891cb7a17e361b65d) 798723 pu ad bf))&&(checkNodeS jG pg oK jb 0x20820820820820820820820820820820 0x259659249249248e38e38e38a28a1861 9 hC))&&(ad.all (fun a=>a==jq||aw.contains a))))&&((((chkTr (unpackSw m2) nU jG ad cG)&&(cG.all (fun a=>ad.contains a)))&&(checkNodeS ju lQ lv i5 mU mV 11 hE))&&(checkNodeS ju lQ lv i5 mU mV 11 hG)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AK:X 16361718735 ag 10:=O (G (G (G ma))) (E tC (E xY (E wH (E Ga (E AI (E AJ (E Gb J))))))) (by decide +kernel)
lemma Gx:T jw ag 11 lj:=N (H (G (G ma))) (E AK J) (by decide +kernel)
lemma Gv:T jw au 11 kz:=N (F (G (G ma))) (E Au (E yC J)) (by decide +kernel)
lemma Gc:X qt ar 8:=U _ (I (G (G ma))) (Z (F (I (F l9))) wC)
lemma Gt:T jw ar 11 jA:=N (G (H (G ma))) (E Gc J) (by decide +kernel)
lemma Gr:T jw af 11 kw:=N (H (H (G ma))) (E v4 J) (by decide +kernel)
lemma Gp:T jw ad 11 kl:=N (F (H (G ma))) (E sK J) (by decide +kernel)
lemma Gn:T jw ae 11 kd:=N (F (H (G ma))) (E yu J) (by decide +kernel)
lemma Gd:X nU ai 9:=U _ (I (H (G ma))) (Z (F (I (F lS))) rQ)
lemma Gl:T jw ai 11 jF:=N (G (F (G ma))) (E Gd J) (by decide +kernel)
lemma wI:X nE INP_ALL 5:=U _ (H (F (G ma))) (Y 1635 qy)
lemma tf:X 20406076627 INP_ALL 7:=U _ (F (F (G ma))) (Y 2283 qK)
lemma Gi:X mv INP_ALL 5:=U _ (I (F (G ma))) (Y 1677 pb)
lemma Gj:X nA INP_ALL 5:=U _ (G (I (G ma))) (Y 2842 sT)
lemma Gk:X 357827904 INP_ALL 5:=U _ (H (I (G ma))) (Y 1818 uL)
lemma yD:X o5 INP_ALL 5:=U _ (F (I (G ma))) (Y 1818 uL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gm:T jw INP_ALL 11 ji:=N (I (I (G ma))) (E wI (E xH (E tf (E AD (E wc (E tF (E qy (E Gi (E xQ (E wh (E tr (E Gj (E wi (E Gk (E uL (E yD (E rc (E wl (E qE (E wj (E rS (E tH J)))))))))))))))))))))) (expandR jw lP lu jh pc 8 (Rq jw lP g0 INP_ALL ji jh pc 0x9a29a59659659659659659659238e38e5 11) Gh (all_first vj (Fn jw lP lu jh pc 10) 5 Gg (all_next vj (Fn jw lP lu jh pc 10) 5 25 Gf Ge)))
lemma Go:T jw INP_ALL 11 jF:=B kf (H (G (F l5))) Gl (rootFree_reqMono (G (G (H ma))) Gm)
lemma Gq:T jw INP_ALL 11 kd:=B pB (I (I (G l9))) Gn (rootFree_reqMono (H (G (H ma))) Go)
lemma Gs:T jw INP_ALL 11 kl:=B 63 (I (G (H l9))) Gp Gq
lemma Gu:T jw INP_ALL 11 kw:=B kk (I (G (F l5))) Gr Gs
lemma Gw:T jw INP_ALL 11 jA:=B q9 (F (G (H ma))) Gt Gu
lemma Gy:T jw INP_ALL 11 kz:=B jj (G (G (G l9))) Gv (rootFree_reqMono (I (G (H ma))) Gw)
lemma GA:T jw INP_ALL 11 lj:=B jx (I (H (G l5))) Gx (rootFree_reqMono (G (H (H ma))) Gy)
lemma GC:T jw INP_ALL 11 jC:=B jp (G (F (G l5))) Gz (rootFree_reqMono (H (H (H ma))) GA)
lemma GE:T jw INP_ALL 11 jl:=B jP (G (F (H l9))) GB GC
lemma GF:T jw INP_ALL 11 []:=B jq (G (H (F l5))) GD GE
lemma tU:X jw INP_ALL 11:=subRefuteFrom_of_rootFree GF
lemma yE:X 62292467712 ah 8:=U _ (F (H (H ma))) (Z (H (G (G lZ))) ty)
lemma Hg:T ju ah 11 []:=N (I (H (H ma))) (E yE (E yw J)) (by decide +kernel)
lemma AL:X oX ae 9:=U _ (G (F (H ma))) (Z (F (F (I lS))) rs)
lemma yF:X oX aj 9:=U _ (H (F (H ma))) (Z (F (F (H ma))) AL)
lemma He:T ju aj 11 jl:=N (I (F (H ma))) (E wB (E yF J)) (by decide +kernel)
lemma GG:X mP al 9:=U _ (G (I (H ma))) (Z (H (I (H l8))) wu)
lemma AM:X mB af 6:=U _ (H (I (H ma))) (Z (H (H (I lW))) qC)
lemma AN:X 13581504 af 7:=U _ (F (I (H ma))) (Z (F (F (I l3))) rN)
lemma wJ:X jR af 9:=O (I (I (H ma))) (E uU (E (Y 4087 rX) (E tm (E AM (E yb (E xr (E AN J))))))) (by decide +kernel)
lemma GH:X 62277267130 al 9:=U _ (G (G (F ma))) (Z (H (G (F ma))) wJ)
lemma Hc:T ju al 11 jV:=N (F (G (F ma))) (E GG (E GH J)) (by decide +kernel)
lemma GI:X nM au 8:=U _ (I (G (F ma))) (Z (F (H (I lS))) yC)
lemma AO:X jG au 9:=U _ (G (H (F ma))) (Z (F (F (I lS))) rs)
lemma Ha:T ju au 11 lc:=N (H (H (F ma))) (E GI (E AO J)) (by decide +kernel)
lemma G8:T ju af 11 kt:=N (F (H (F ma))) (E wJ J) (by decide +kernel)
lemma G6:T ju ai 11 kU:=N (I (H (F ma))) (E yz J) (by decide +kernel)
lemma G4:T ju ae 11 jW:=N (G (F (F ma))) (E AL J) (by decide +kernel)
lemma rx:X pC INP_ALL 8:=U _ (H (F (F ma))) (Y 3727 pE)
lemma G2:T ju ac 11 kr:=N (F (F (F ma))) (E (Y 4091 rW) (E (Y 4091 rX) (E (Y 4091 vi) (E (Y 4091 sJ) (E (Y 4091 td) (E (Y 4091 qM) (E (Y 4091 qQ) (E (Y 4091 qy) (E (Y 4091 rf) (E (Y 4091 sr) (E (Y 4091 pb) (E (Y 4091 tM) (E (Y 4091 qP) (E (Y 4091 qJ) (E (Y 4091 tf) (E (Y 4091 pE) (E (Y 4091 rx) (E (Y 4091 sO) (E wD J))))))))))))))))))) (by decide +kernel)
lemma AP:X qi aw 8:=U _ (I (F (F ma))) (Z (G (I (F lY))) xy)
lemma GV:T jG aw 9 []:=N (G (I (F ma))) (E AP J) (by decide +kernel)
lemma AQ:X 28998217728 af 8:=U _ (H (I (F ma))) (Z (F (I (F l9))) wC)
lemma GJ:X jG af 9:=O (F (I (F ma))) (E AQ J) (by decide +kernel)
lemma GK:X jG al 9:=U _ (I (I (F ma))) (Z (G (G (I ma))) GJ)
lemma GT:T jG aJ 9 jl:=rootFree_of_subRefuteFrom _ (Z (H (H (I l6))) GK)
lemma GR:T jG aD 9 jB:=rootFree_of_subRefuteFrom _ (Z (H (G (I ma))) AO)
lemma GM:X nJ aG 7:=U _ (F (G (I ma))) (Z (I (I (G lX))) vN)
lemma GP:T jG aG 9 jn:=N (I (G (I ma))) (E GM J) (by decide +kernel)
lemma wK:X qF INP_ALL 5:=U _ (G (H (I ma))) (Y 1677 pb)
lemma GN:X 798723 ad 4:=U _ (H (H (I ma))) (Z (I (H (F lU))) sW)
lemma GQ:T jG ad 9 n3:=N (F (H (I ma))) (E xX (E (Y 4094 sI) (E (Y 4094 sJ) (E (Y 4094 tF) (E tp (E z4 (E (Y 4094 pb) (E (Y 4094 rW) (E (Y 4094 wK) (E (Y 4094 rf) (E (Y 4094 tB) (E (Y 4094 ps) (E (Y 4094 tH) (E qH (E u8 (E xW (E z7 (E GN (E (Y 4094 v8) (E (Y 4094 rJ) (E (Y 4094 rj) J))))))))))))))))))))) (by decide +kernel)
lemma GS:T jG ad 9 jn:=B jP (I (H (G l7))) GP GQ
lemma GU:T jG ad 9 jB:=B jj (F (F (G l7))) GR (rootFree_reqMono (I (H (H lW))) GS)
lemma GW:T jG ad 9 jl:=B jp (H (F (G l7))) GT (rootFree_reqMono (H (F (H lW))) GU)
lemma GX:T jG ad 9 []:=B jq (I (H (I ma))) GV GW
lemma yG:X jG ad 9:=subRefuteFrom_of_rootFree GX
lemma AR:X nU ad 9:=U _ (G (F (I ma))) (Z (H (F (I ma))) yG)
lemma G0:T ju ad 11 jK:=N (F (F (I ma))) (E (Y 4094 rW) (E (Y 4094 rX) (E (Y 4094 vi) (E (Y 4094 sJ) (E (Y 4094 td) (E (Y 4094 qM) (E (Y 4094 qQ) (E (Y 4094 qy) (E (Y 4094 rf) (E (Y 4094 sr) (E (Y 4094 pb) (E (Y 4094 tM) (E (Y 4094 qP) (E (Y 4094 qJ) (E (Y 4094 tf) (E (Y 4094 pE) (E (Y 4094 rx) (E (Y 4094 sO) (E AR J))))))))))))))))))) (by decide +kernel)
lemma GY:T ju ao 11 ka:=N (I (F (I ma))) (E (Y 4031 rW) (E (Y 4031 rX) (E (Y 4031 vi) (E (Y 4031 sJ) (E (Y 4031 td) (E (Y 4031 qM) (E (Y 4031 qQ) (E (Y 4031 qy) (E (Y 4031 rf) (E (Y 4031 sr) (E (Y 4031 pb) (E (Y 4031 tM) (E (Y 4031 qP) (E (Y 4031 qJ) (E (Y 4031 tf) (E (Y 4031 pE) (E (Y 4031 rx) (E (Y 4031 sO) (E yx J))))))))))))))))))) (by decide +kernel)
abbrev yI:List St:=(Rt jd kx hX ay i6 kJ 0x8e38609228e3921 10).flatMap (kidsL jd i6 kJ 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hw:(Rt jd kx hX ay i6 kJ 0x8e38609228e3921 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:(yI.take 17).all (Fn jd kx kQ i6 kJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:(yI.drop 17).all (Fn jd kx kQ i6 kJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:((((((((((chkTr (unpackSw kF) og qg INP_ALL dy)&&(checkNodeS ju lQ lv i5 i7 0x279e79e79e79e79a69a69a59659659659659659659659659659659659659659659249249249238e38e38e38e28a28a2 11 hH))&&(jz.all (fun r=>[jP,63,pB,lG,kk,kf,jq,jp,jj,jk].contains r)))&&(jK.all (fun r=>[lG,pB,kk,kf,jq,jp,jj,jk].contains r)))&&((((jW.all (fun r=>[kf,kk,jq,jp,jj,jk].contains r))&&(kt.all (fun r=>[jj,jq,jp,jk].contains r)))&&(lc.all (fun r=>[jp,jq,jk].contains r)))&&(chkTr (unpackSw oD) uC ju INP_ALL aZ)))&&((((chkTr (unpackSw 0x2c944f8e175b5d5143) 33806219231 uC INP_ALL ax)&&(checkNodeS ra 12730368 1650048 oj 32 33 6 hI))&&(chkTr (unpackSw 0x21168f09280d50e39029d71011e89959a41c2500cc8475481da64e0587d319e61200678649830c2d2752164) pw ni ac dX))&&(dX.all (fun a=>ag.contains a))))&&((((checkNodeS lE 8569382 3680648 je mu 8792291 8 hJ)&&(checkNodeS jd kx kQ i6 le 0x248638e3965823 10 hO))&&(chkTr (unpackSw 0x10240e2888948158568d87937d771a) y8 qb INP_ALL du))&&(chkTr (unpackSw 0x810c138d3cd2a321f2612e41a21e082285f59d51955b5de49c4da69c6d9) 15978240 pX aS bg)))&&(((((((bg.all (fun a=>az.contains a))&&(checkNodeS jU li nP jb 32 32 9 hQ))&&(aU.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x2d22911ce24f19020d4644233603e132239f6db61b5c65854c25434845010c1003) o6 ks a5 aL))&&((((checkNodeS jU li nP jb 32 33 9 hU)&&(chkTr (unpackSw lh) uo ob af aP))&&(checkNodeS jU li nP jb pD 0x9659659659249248e38e38e28a28a1 9 hV))&&(af.all (fun a=>a==jx||ax.contains a))))&&((((af.all (fun a=>a==jj||a5.contains a))&&(jm.all (fun r=>[jj,jp,jk].contains r)))&&(af.all (fun a=>a==jp||aU.contains a)))&&(af.all (fun a=>a==jk||aS.contains a))))&&((((chkTr (unpackSw 0x8b0e315d01105742338a3e245c3223562612db1a11d589d81b8648de79c7d85585da49a759) pw w3 ah b4)&&(b4.all (fun a=>af.contains a)))&&(checkNodeS lE 8569382 3680648 je ke 2443325610146 8 hW))&&(chkTr (unpackSw 0x71864c6e46926064153493e1303294260182896784113) BG ra ag dY))))&&(((((((dY.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x6988160932143978dc1592da45d7ca04734b89010d0df) ra BG af dZ))&&(dZ.all (fun a=>ag.contains a)))&&(checkNodeS jd kx kQ i6 kJ 0x8e38609228e3921 10 hX))&&((((checkNodeS jd kx kQ i6 ke 2238257707297 10 hY)&&(af.all (fun a=>a==jq||ay.contains a)))&&(checkNodeS jd kx kQ i6 32 32 10 hZ))&&(checkNodeS jd kx kQ i6 32 33 10 bl)))&&((((chkTr (unpackSw 0x319b1da21925c29d2de30f4957a1) 119304192 1864128 INP_ALL h5)&&(chkTr (unpackSw 0x35431341571b58f2898a11034583d6) mh lq ah bT))&&(checkNodeS lK 3833745408 38706880512 je lR 579741861 9 h6))&&(chkTr (unpackSw 0x74564b6e369761144640534c3e43983062c32971c92612151988c47e18167841410580934d5) mP lK aR d0)))&&((((d0.all (fun a=>ay.contains a))&&(checkNodeS jd kx kQ i6 32 32 10 d1))&&(chkTr (unpackSw 0x1230970dd16301104b4243983de46332334c2a121525b2d71981d58a281685c8dd79e7db59b51455a5da49b71e6d9) uD pY a7 ck))&&(checkNodeS jd kx kQ i6 32 33 10 cU))))&&(((((((chkTr (unpackSw 0x1d120f2ce29024d1927d78158d48968537984d050f5d158d55248e0451451040c135d39b45a41c3d931e) mJ oI aC bU)&&(checkNodeS jR nj m3 jb 32 33 9 h7))&&(chkTr (unpackSw 0x5644a25214e35a05df3d23123510c600604525f1a42211e02a32e27e36de61e65d) mG kD ai aK))&&(chkTr (unpackSw 0x5534815074d959f5cd3cd30638c35e4240c108a05c12225f1a220b1dd2a32e48237db6d969d) mB kD ao aK))&&((((chkTr (unpackSw mS) oG pM ai bP)&&(checkNodeS jR nj m3 jb lR 613034211 9 h8))&&(aH.all (fun a=>ai.contains a)))&&(aH.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x4e35e05624a459f52165d75d61d1d12ce25019228d20f7df8e304d1510d000e11208f35244d311) mJ oE ai bR)&&(chkTr (unpackSw 0x51d69782308520b3915d775d8e31452cb4514da59d55c499) nE mv au bd))&&(checkNodeS jR nj m3 jb mu 9316578 9 h9))&&(a1.all (fun a=>ai.contains a))))&&((((a1.all (fun a=>au.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma rZ:X og INP_ALL 6:=U _ (G (G (G lT))) (Y 3638 z3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GZ:T ju INP_ALL 11 jz:=N (H (G (G lT))) (E rV (E qQ (E pE (E rx (E qM (E qK (E td (E rX (E wc (E tf (E sI (E vi (E sJ (E rZ (E zV (E v9 (E vf (E sC (E wd (E tF (E rn (E pH (E rc (E qy (E xV (E qw (E te (E sO (E tw (E sr (E ss (E s4 (E s5 (E pb (E rW (E wK (E rf (E tB (E xQ (E qR (E qP (E s8 (E wI (E ps (E ve (E tM (E qJ (E AE (E wl (E rK (E s3 (E Ah (E rY (E tH (E v8 (E sl (E rh (E rJ (E u3 (E rL (E qx (E rT (E rj J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma G1:T ju INP_ALL 11 ka:=B jP (G (F (H l9))) GY (rootFree_reqMono (F (G (G lT))) GZ)
lemma G3:T ju INP_ALL 11 jK:=B 63 (I (G (H l9))) G0 G1
lemma G5:T ju INP_ALL 11 kr:=B lG (G (H (H l9))) G2 (rootFree_reqMono (I (G (G lT))) G3)
lemma G7:T ju INP_ALL 11 jW:=B pB (I (I (G l9))) G4 G5
lemma G9:T ju INP_ALL 11 kU:=B kf (H (G (F l5))) G6 (rootFree_reqMono (G (H (G lT))) G7)
lemma Hb:T ju INP_ALL 11 kt:=B kk (I (G (F l5))) G8 G9
lemma Hd:T ju INP_ALL 11 lc:=B jj (G (G (G l9))) Ha (rootFree_reqMono (H (H (G lT))) Hb)
lemma Hf:T ju INP_ALL 11 jV:=B jp (G (F (G l5))) Hc (rootFree_reqMono (F (H (G lT))) Hd)
lemma Hh:T ju INP_ALL 11 jl:=B jk (H (G (G l9))) He (rootFree_reqMono (G (H (G lS))) Hf)
lemma Hi:T ju INP_ALL 11 []:=B jq (G (H (F l5))) Hg Hh
lemma tQ:X ju INP_ALL 11:=subRefuteFrom_of_rootFree Hi
lemma tR:X uC INP_ALL 11:=U _ (I (H (G lT))) (Y 3823 tQ)
lemma vl:X 33806219231 INP_ALL 11:=U _ (G (F (G lT))) (Y 3831 tR)
lemma AT:X ra ac 6:=O (H (F (G lT))) (E yo J) (by decide +kernel)
lemma AS:X pw ac 5:=U _ (F (F (G lT))) (Z (I (F (G lT))) x8)
lemma wL:X lE ac 8:=O (G (I (G lT))) (E vM (E xv (E AS (E wo J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk:X jd ac 10:=O (H (I (G lT))) (E so (E vd (E xv (E vM (E AT (E (Y 4091 rZ) (E vz (E wL (E AS J))))))))) (by decide +kernel)
lemma qz:X y8 INP_ALL 8:=U _ (F (I (G lT))) (Y 1959 sw)
lemma Hj:X 15978240 aS 8:=U _ (I (I (G lT))) (Z (G (G (H lT))) xo)
lemma Hr:T jU aS 9 []:=N (H (G (H lT))) (E Hj J) (by decide +kernel)
lemma Hp:T jU aU 9 n0:=rootFree_of_subRefuteFrom _ (Z (F (G (H lT))) tI)
lemma Hk:X o6 a5 7:=U _ (I (G (H lT))) (Z (I (F (G lV))) rC)
lemma Hn:T jU a5 9 n4:=N (G (H (H lT))) (E Hk J) (by decide +kernel)
lemma Hl:T jU ax 9 jm:=N (G (H (G l8))) (E sL J) (by decide +kernel)
lemma AU:X uo af 4:=U _ (H (H (H lT))) (Z (G (F (G lY))) rr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:T jU af 9 jf:=N (F (H (H lT))) (E (Y 4087 pF) (E (Y 4087 rU) (E (Y 4087 tJ) (E rD (E qC (E (Y 4087 qE) (E (Y 4087 pJ) (E (Y 4087 qP) (E (Y 4087 sN) (E (Y 4087 sM) (E (Y 4087 sv) (E sW (E vU (E AU (E (Y 4087 rh) (E (Y 4087 qx) (E (Y 4087 rM) (E (Y 4087 rT) (E (Y 4087 rj) (E (Y 4087 ri) J)))))))))))))))))))) (by decide +kernel)
lemma Ho:T jU af 9 jm:=B jx (I (H (H lT))) Hl Hm
lemma Hq:T jU af 9 n4:=B jj (G (F (H lT))) Hn (rootFree_reqMono (H (F (H lT))) Ho)
lemma Hs:T jU af 9 n0:=B jp (F (F (H lT))) Hp Hq
lemma Ht:T jU af 9 []:=B jk (I (F (H lT))) Hr Hs
lemma yJ:X jU af 9:=subRefuteFrom_of_rootFree Ht
lemma yH:X pw ah 6:=U _ (G (I (H lT))) (Z (H (I (H lT))) AB)
lemma yK:X lE ah 8:=O (F (I (H lT))) (E (Y 3967 ss) (E (Y 3967 qR) (E (Y 3967 rv) (E u0 (E yH (E (Y 3967 tP) (E (Y 3967 rY) J))))))) (by decide +kernel)
lemma AV:X BG ag 6:=U _ (I (I (H lT))) (Z (G (G (F lT))) AT)
lemma Hx:X ra af 6:=U _ (H (G (F lT))) (Z (F (G (F lT))) AV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hy:T jd ay 10 []:=N (I (G (F lT))) (E (Y 3959 qz) (E (Y 3959 pb) (E (Y 3959 rv) (E (Z (I (G (G lW))) rD) (E (Z (I (G (G lW))) rN) (E (Y 3959 qR) (E (Z (I (G (G lW))) yJ) (E (Z (G (H (G lW))) yK) (E (Z (G (H (G lW))) yH) (E (Z (I (G (G lW))) Hx) J)))))))))) (expandR jd kx kQ i6 kJ 7 (Rt jd kx hX ay i6 kJ 0x8e38609228e3921 10) Hw (all_first yI (Fn jd kx kQ i6 kJ 9) 17 Hv Hu))
lemma Hz:T jd af 10 jl:=N (G (H (F lT))) (E (Y 4087 qz) (E (Y 4087 pb) (E (Y 4087 rv) (E rD (E rN (E (Y 4087 qR) (E yJ J))))))) (by decide +kernel)
lemma Ja:T jd af 10 []:=B jq (H (H (F lT))) Hy Hz
lemma H2:T jd aB 10 mx:=N (F (H (F lT))) (E (Z (F (H (I lX))) Az) J) (by decide +kernel)
lemma H0:T jd aE 10 mW:=N (I (H (F lT))) (E Al J) (by decide +kernel)
lemma HA:X 119304192 INP_ALL 3:=U _ (G (F (F lT))) (Y 462 yy)
lemma AW:X mh ah 6:=U _ (H (F (F lT))) (Z (F (H (H lX))) vO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HB:X lK ay 9:=O (F (F (F lT))) (E (Y 3959 HA) (E (Z (G (H (G lW))) AW) (E (Z (G (H (G lW))) xq) (E (Y 3959 te) (E (Y 3959 wg) J))))) (by decide +kernel)
lemma HC:X mP aR 9:=U _ (I (F (F lT))) (Z (G (I (F lT))) HB)
lemma HY:T jd aR 10 lw:=N (H (I (F lT))) (E HC J) (by decide +kernel)
lemma AX:X uD a7 8:=U _ (F (I (F lT))) (Z (H (F (H lX))) zA)
lemma HW:T jd a7 10 kH:=N (I (I (F lT))) (E AX J) (by decide +kernel)
lemma HD:X mJ aC 7:=U _ (G (G (I lT))) (Z (H (G (F lX))) vQ)
lemma HP:T jR aC 9 []:=N (H (G (I lT))) (E HD J) (by decide +kernel)
lemma AY:X mG ai 6:=U _ (F (G (I lT))) (Z (H (H (I lW))) qC)
lemma HE:X mB ao 6:=U _ (I (G (I lT))) (Z (H (H (I lW))) qC)
lemma AZ:X oG ai 4:=U _ (G (H (I lT))) (Z (F (I (F lW))) vK)
lemma HN:T jR aH 9 jl:=N (H (H (I lT))) (E (Y 3999 wI) (E (Y 3999 ps) (E (Z (F (H (I lT))) AY) (E (Z (I (H (I lT))) HE) (E (Z (F (H (I lT))) AZ) J))))) (by decide +kernel)
lemma A0:X mJ ai 6:=U _ (G (F (I lT))) (Z (G (F (G lX))) uU)
lemma HF:X nE au 6:=U _ (H (F (I lT))) (Z (H (F (H lU))) uO)
lemma HL:T jR a1 9 jC:=N (F (F (I lT))) (E (Z (I (F (I lT))) A0) (E (Y 3039 ve) (E (Z (G (I (I lT))) HF) (E (Y 3039 ps) J)))) (by decide +kernel)
abbrev r3:List St:=(Rq jd kx ij ah kM i6 lC 0x248e19658e4924861 10).flatMap (kidsL jd i6 lC 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:(Rq jd kx ij ah kM i6 lC 0x248e19658e4924861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ip:(r3.take 14).all (Fn jd kx kQ i6 lC 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Io:((r3.drop 14).take 11).all (Fn jd kx kQ i6 lC 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma In:((r3.drop 25).take 10).all (Fn jd kx kQ i6 lC 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im:((r3.drop 35).take 7).all (Fn jd kx kQ i6 lC 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Il:(r3.drop 42).all (Fn jd kx kQ i6 lC 9)=true:=by decide +kernel
abbrev yN:List St:=(Rq jd kx il aj kM i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10).flatMap (kidsL jd i6 0x820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma It:(Rq jd kx il aj kM i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Is:(yN.take 30).all (Fn jd kx kQ i6 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ir:(yN.drop 30).all (Fn jd kx kQ i6 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb:((((((((((chkTr (unpackSw 0x75971a44d40e2d32941d72562151988d88977d48568157931411025d3594) mG qY bt d2)&&(d2.all (fun a=>aT.contains a)))&&(checkNodeS jR nj m3 jb 32 33 9 ia))&&(chkTr (unpackSw 0x4e45e056249f5a352165e1cc046352) m1 m1 ai aW))&&((((chkTr (unpackSw 0x12309f0e416102206038d3d244d2972132582d51961d48228df5165d36996de759) nN ob ai aP)&&(checkNodeS jR nj m3 jb lC 0x259649248e38e28a1 9 ib))&&(ai.all (fun a=>a==jk||bt.contains a)))&&(jM.all (fun r=>[jk,jP,jq,jj].contains r))))&&((((jX.all (fun r=>pe.contains r))&&(ai.all (fun a=>a==jP||aH.contains a)))&&(chkTr (unpackSw 0x56248451c4e258a5d03e130339b35c40945b0df09905f10715926019f21a1e22a22dc86381d8da6da69e65d) y8 jR au d3))&&(d3.all (fun a=>ai.contains a))))&&((((checkNodeS jd kx kQ i6 32 32 10 cV)&&(aV.all (fun a=>au.contains a)))&&(chkTr (unpackSw uq) oa ld ae a9))&&(checkNodeS jd kx kQ i6 0x820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659659249249249249238e38e38e38a1861 10 ic)))&&(((((((ky.all (fun r=>[jj,kk,jq,jx,jp,jk].contains r))&&(ae.all (fun a=>a==jk||a7.contains a)))&&(kc.all (fun r=>[jk,kk,jq,jx,jp].contains r)))&&(kH.all (fun r=>[jq,kk,jx,jp].contains r)))&&((((lw.all (fun r=>[jx,kk,jp].contains r))&&(mW.all (fun r=>[jp,kk].contains r)))&&(checkNodeS jd kx kQ i6 32 32 10 cy))&&(chkTr (unpackSw 0x11808c0e401e0524143883e031a29526119b89679c49d) nm qm aj cx)))&&((((chkTr (unpackSw 0x5444815034c55825c63511cb7e365d) qZ kD ad aK)&&(chkTr (unpackSw mr) pP ly ad aM))&&(chkTr (unpackSw 0x51e69882408620c3924da59d55c499) 11182122 BD aj d4))&&(d4.all (fun a=>ag.contains a))))&&((((checkNodeS mP 12747314 2698376 je qo 0x9659659649249248e38e38a28a2 9 ie)&&(aO.all (fun a=>aj.contains a)))&&(aO.all (fun a=>ad.contains a)))&&(checkNodeS 704815104 537034752 167780352 511 0 0 3 []))))&&(((((((chkTr (unpackSw 0x5584925244c659e5cc3c630e3a034241a4480c800209f11914724c22229c8647a089b6de61a) 45801799680 pu aj bf)&&(chkTr (unpackSw 0x1cc25e2122a42d818635e3dc39c4224563044d855a51e5a04820460d909911f6db7217e4861) 38168166400 y4 aj cg))&&(chkTr (unpackSw 0x1e425e2062981920601640da0a011400e6626a27166103614643e23a04153204e35234a37df) oZ kK aj aN))&&(checkNodeS uE 3758264320 43134230528 ja jk 36030003491 8 ig))&&((((chkTr (unpackSw 0x12309d0d716301104b42439e3d846332334c2a121b2552dd19e1db8a281c8568d77987d55985195534de71969a6de) uD uE aw d5)&&(d5.all (fun a=>az.contains a)))&&(checkNodeS jd kx kQ i6 0x20820820820820820820820820820820820820820820820820820820 0x269a69a69a59659659659659659249249249248e38e38e38e38a1861 10 ii))&&(ad.all (fun a=>a==jk||aO.contains a))))&&((((jm.all (fun r=>[jk,jp,jj].contains r))&&(jD.all (fun r=>[jj,jp].contains r)))&&(checkNodeS jd kx kQ i6 lC 0x248e19658e4924861 10 ij))&&(aS.all (fun a=>af.contains a))))&&((((checkNodeS kW se sf je jk 37086963939 8 ik)&&(chkTr (unpackSw 0x1d72dd24b2112851a305815e0dd09211e02465575b6d168f7126213564513cf3225d55575174a08e1863823) lE kW aj d6))&&(d6.all (fun a=>ad.contains a)))&&(checkNodeS 14377014 12730422 1646592 oj 0 0 5 []))))&&(((((((checkNodeS jd kx kQ i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10 il)&&(kM.all (fun r=>[lG,63,pB,kk].contains r)))&&(aj.all (fun a=>a==kk||aS.contains a)))&&(po.all (fun r=>[kk,63,pB].contains r)))&&((((aj.all (fun a=>a==63||aO.contains a))&&(aj.all (fun a=>a==pB||a7.contains a)))&&(chkTr (unpackSw 0x75b65b44f34f2c91c98e17e11430435d54d5) 469876736 r6 ar bv))&&(chkTr (unpackSw 0x59d55c5db1437552c98e144f4da499) sd nm ag bE)))&&((((bE.all (fun a=>aj.contains a))&&(checkNodeS kW se sf je lR 562706595 8 im))&&(aZ.all (fun a=>ar.contains a)))&&(aZ.all (fun a=>ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma HG:X mG bt 7:=U _ (G (G (G mb))) (Z (H (G (G mb))) zB)
lemma HJ:T jR bt 9 jX:=N (F (G (G mb))) (E HG J) (by decide +kernel)
lemma HH:X m1 ai 4:=U _ (I (G (G mb))) (Z (I (G (F lU))) tm)
lemma HI:X nN ai 4:=U _ (G (H (G mb))) (Z (G (F (G lY))) rr)
lemma HK:T jR ai 9 jM:=N (H (H (G mb))) (E (Y 4063 rX) (E AY (E A0 (E (Y 4063 wI) (E (Y 4063 ps) (E (Y 4063 ve) (E HH (E HI (E AZ (E (Y 4063 u3) (E (Y 4063 rL) J))))))))))) (by decide +kernel)
lemma HM:T jR ai 9 jX:=B jk (F (H (G mb))) HJ (rootFree_reqMono (I (H (G mb))) HK)
lemma HO:T jR ai 9 jC:=B jj (I (I (F lZ))) HL (rootFree_reqMono (G (F (G mb))) HM)
lemma HQ:T jR ai 9 jl:=B jP (H (F (G mb))) HN HO
lemma HR:T jR ai 9 []:=B jq (H (G (I lZ))) HP HQ
lemma HS:X jR ai 9:=subRefuteFrom_of_rootFree HR
lemma yL:X y8 au 9:=U _ (F (F (G mb))) (Z (I (F (G mb))) HS)
lemma HU:T jd aV 10 kc:=N (G (I (G mb))) (E (Z (H (I (G mb))) yL) J) (by decide +kernel)
lemma HT:X oa ae 6:=U _ (F (I (G mb))) (Z (H (H (H lU))) uN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HV:T jd ae 10 ky:=N (I (I (G mb))) (E (Y 4093 pE) (E (Y 4093 qz) (E (Y 4093 ru) (E (Y 4093 pF) (E (Y 4093 rZ) (E (Y 4093 rv) (E (Y 4093 rU) (E (Y 4093 tJ) (E zl (E uT (E HT (E (Y 4093 tb) (E (Y 4093 pJ) (E (Y 4093 qw) (E (Y 4093 ss) (E (Y 4093 pb) (E (Y 4093 su) (E (Y 4093 qR) (E (Y 4093 qP) (E (Y 4093 sN) (E (Y 4093 tP) (E (Y 4093 sv) (E (Y 4093 rY) (E (Y 4093 qN) (E vD (E vE (E zE (E (Y 4093 sl) (E (Y 4093 rh) (E (Y 4093 qx) (E (Y 4093 rM) (E (Y 4093 rT) (E (Y 4093 rj) (E (Y 4093 ri) J)))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma HX:T jd ae 10 kc:=B jj (F (H (H lW))) HU (rootFree_reqMono (G (G (H mb))) HV)
lemma HZ:T jd ae 10 kH:=B jk (H (G (H mb))) HW (rootFree_reqMono (F (G (H mb))) HX)
lemma H1:T jd ae 10 lw:=B jq (F (F (H lW))) HY (rootFree_reqMono (I (G (H mb))) HZ)
lemma H3:T jd ae 10 mW:=B jx (G (H (H lW))) H0 (rootFree_reqMono (G (H (H mb))) H1)
lemma I8:T jd ae 10 mx:=B jp (G (F (H lW))) H2 (rootFree_reqMono (H (H (H mb))) H3)
lemma I6:T jd ac 10 MH:=rootFree_of_subRefuteFrom _ vk
lemma Ii:T jd aJ 10 []:=N (F (H (H mb))) (E (Z (H (H (I l6))) tI) J) (by decide +kernel)
lemma Ig:T jd aD 10 mn:=N (G (I (G mb))) (E (Z (H (G (I ma))) yL) J) (by decide +kernel)
lemma wM:X nm aj 6:=U _ (I (H (H mb))) (Z (I (I (H l7))) Ai)
lemma A3:X qZ ad 6:=U _ (G (F (H mb))) (Z (H (H (I lW))) qC)
lemma yM:X pP ad 6:=U _ (H (F (H mb))) (Z (I (G (I lW))) rq)
lemma A4:X 11182122 aj 4:=U _ (F (F (H mb))) (Z (I (F (H mb))) u9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H4:X mP aO 9:=O (G (I (H mb))) (E (Y 2046 rZ) (E (Z (H (I (H mb))) wM) (E (Z (F (I (H mb))) A3) (E (Z (F (I (H mb))) yM) (E (Y 2046 rc) (E (Y 2046 qw) (E (Y 2046 pb) (E (Y 2046 qR) (E (Y 2046 rY) (E (Z (H (I (H mb))) A4) (E (Z (F (I (H mb))) u8) (E (Z (F (I (H mb))) sn) (E (Z (H (I (H mb))) wm) (E (Y 2046 sl) (E (Y 2046 qx) (E (Y 2046 rT) (E (Y 2046 rj) (E (Y 2046 ri) J)))))))))))))))))) (by decide +kernel)
lemma Ie:T jd aO 10 jD:=N (H (I (F lT))) (E H4 J) (by decide +kernel)
lemma Ib:T jd aI 10 jm:=N (I (H (F lT))) (E v0 J) (by decide +kernel)
lemma H5:X 704815104 az 3:=O (I (I (H mb))) J (by decide +kernel)
lemma H6:X 45801799680 aj 4:=U _ (G (G (F mb))) (Z (I (H (F lU))) sW)
lemma H7:X 38168166400 aj 4:=U _ (H (G (F mb))) (Z (H (G (I lV))) vE)
lemma A5:X oZ aj 6:=U _ (F (G (F mb))) (Z (H (G (I lW))) rp)
lemma H8:X uE az 8:=O (I (G (F mb))) (E (Z (F (H (G lV))) vC) (E H5 (E (Z (F (H (G lV))) H6) (E (Z (F (H (G lV))) xn) (E (Z (F (H (G lV))) H7) (E (Z (F (H (G lV))) A5) J)))))) (by decide +kernel)
lemma A6:X uD aw 8:=U _ (G (H (F mb))) (Z (H (H (F mb))) H8)
lemma H9:T jd aw 10 jf:=N (I (I (F lT))) (E A6 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:T jd ad 10 mY:=N (F (H (F mb))) (E (Y 4094 pE) (E (Y 4094 qz) (E (Y 4094 ru) (E (Y 4094 pF) (E (Y 4094 rZ) (E (Y 4094 rv) (E (Y 4094 rU) (E (Y 4094 tJ) (E rq (E A3 (E Av (E yM (E (Y 4094 rc) (E (Y 4094 qE) (E (Y 4094 tb) (E (Y 4094 qw) (E (Y 4094 pb) (E (Y 4094 qR) (E (Y 4094 sN) (E (Y 4094 sM) (E (Y 4094 tP) (E (Y 4094 sv) (E (Y 4094 rY) (E (Y 4094 qN) (E we (E u8 (E yh (E sn (E pI (E rr (E ts (E (Y 4094 sl) (E (Y 4094 qx) (E (Y 4094 rM) (E (Y 4094 rT) (E (Y 4094 rj) (E (Y 4094 ri) J))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Ic:T jd ad 10 jf:=B jq (I (H (I ma))) H9 Ia
lemma If:T jd ad 10 jm:=B jx (G (F (G l7))) Ib Ic
lemma Ih:T jd ad 10 jD:=B jk (I (H (F mb))) Ie (rootFree_reqMono (G (F (F mb))) If)
lemma Ij:T jd ad 10 mn:=B jj (F (F (G l7))) Ig (rootFree_reqMono (H (F (F mb))) Ih)
lemma Ik:T jd ad 10 []:=B jp (H (F (G l7))) Ii Ij
lemma wN:X jd ad 10:=subRefuteFrom_of_rootFree Ik
lemma I4:T jd ad 10 ou:=rootFree_of_subRefuteFrom _ wN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I2:T jd ah 10 kM:=N (F (F (F mb))) (E (Y 3967 pE) (E (Y 3967 qz) (E (Y 3967 qR) (E (Y 3967 pb) (E (Y 3967 su) (E (Y 3967 rZ) (E u0 (E (Y 3967 sv) (E yK (E yH (E (Y 3967 ss) J))))))))))) (expandR jd kx kQ i6 lC 7 (Rq jd kx ij ah kM i6 lC 0x248e19658e4924861 10) Iq (all_first r3 (Fn jd kx kQ i6 lC 9) 14 Ip (all_next r3 (Fn jd kx kQ i6 lC 9) 14 11 Io (all_next r3 (Fn jd kx kQ i6 lC 9) 25 10 In (all_next r3 (Fn jd kx kQ i6 lC 9) 35 7 Im Il)))))
lemma I0:T jd au 10 k3:=N (G (I (G mb))) (E yL J) (by decide +kernel)
lemma IB:T jd a7 10 []:=N (I (I (F lT))) (E AX J) (by decide +kernel)
lemma Iz:T jd aO 10 [pB]:=rootFree_of_subRefuteFrom _ (Z (F (I (H mb))) wN)
lemma Ix:T jd aS 10 BH:=N (F (H (H mb))) (E (Z (I (F (F mb))) yJ) J) (by decide +kernel)
lemma Iv:T jd aq 10 po:=rootFree_of_subRefuteFrom _ (Z (I (H (H l3))) vk)
lemma A7:X kW ad 8:=O (G (I (F mb))) (E ts (E u8 (E (Y 4094 sN) (E we (E (Y 4094 s9) (E (Y 4094 pb) J)))))) (by decide +kernel)
lemma A8:X lE aj 8:=U _ (H (I (F mb))) (Z (F (I (F mb))) A7)
lemma Iu:X 14377014 aj 5:=O (I (I (F mb))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iw:T jd aj 10 kM:=N (G (G (I mb))) (E (Y 2047 pE) (E (Y 2047 qz) (E (Y 2047 ru) (E A8 (E (Y 2047 pF) (E (Y 2047 rZ) (E wM (E (Y 2047 rv) (E (Y 2047 rU) (E (Y 2047 tJ) (E Iu (E (Y 2047 rc) (E (Y 2047 qE) (E (Y 2047 tb) (E (Y 2047 pJ) (E (Y 2047 qw) (E (Y 2047 ss) (E (Y 2047 pb) (E (Y 2047 su) (E (Y 2047 qR) (E (Y 2047 qP) (E (Y 2047 sN) (E (Y 2047 sM) (E (Y 2047 tP) (E (Y 2047 sv) (E (Y 2047 rY) (E (Y 2047 qN) (E A4 (E wm (E (Y 2047 sl) (E (Y 2047 rh) (E (Y 2047 qx) (E (Y 2047 rM) (E (Y 2047 rT) (E (Y 2047 rj) (E (Y 2047 ri) J)))))))))))))))))))))))))))))))))))) (expandR jd kx kQ i6 0x820820820820820820820820820820820820820820820820820820 7 (Rq jd kx il aj kM i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10) It (all_first yN (Fn jd kx kQ i6 0x820820820820820820820820820820820820820820820820820820 9) 30 Is Ir))
lemma Iy:T jd aj 10 po:=B lG (F (G (F l7))) Iv (rootFree_reqMono (H (G (I mb))) Iw)
lemma IA:T jd aj 10 BH:=B kk (F (G (I mb))) Ix (rootFree_reqMono (I (G (I mb))) Iy)
lemma IC:T jd aj 10 [pB]:=B 63 (G (H (I mb))) Iz IA
lemma IE:T jd aj 10 []:=B pB (H (H (I mb))) IB IC
lemma A9:X jd aj 10:=subRefuteFrom_of_rootFree IE
lemma IY:T jd aj 10 lp:=rootFree_of_subRefuteFrom _ A9
lemma Ba:X 469876736 ar 4:=U _ (F (H (I mb))) (Z (G (I (F lW))) vJ)
lemma Bb:X sd ag 6:=U _ (I (H (I mb))) (Z (G (F (I mb))) wM)
lemma IF:T kW aZ 8 []:=N (H (F (I mb))) (E (Z (F (F (I mb))) Ba) (E (Y 3823 va) (E (Y 3823 tG) (E (Y 3823 s9) (E (Z (I (F (I mb))) Bb) J))))) (by decide +kernel)
abbrev yO:List St:=(Rq jd kx ip ag j3 i6 ke 2307011270753 10).flatMap (kidsL jd i6 ke 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IL:(Rq jd kx ip ag j3 i6 ke 2307011270753 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IK:(yO.take 32).all (Fn jd kx kQ i6 ke 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IJ:(yO.drop 32).all (Fn jd kx kQ i6 ke 9)=true:=by decide +kernel
abbrev rl:List St:=(Rq jd kx iq INP_ALL kb i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10).flatMap (kidsL jd i6 0x20820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IT:(Rq jd kx iq INP_ALL kb i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IS:(rl.take 13).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IR:((rl.drop 13).take 13).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IQ:((rl.drop 26).take 5).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IP:((rl.drop 31).take 13).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IN:((rl.drop 44).take 10).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IM:(rl.drop 54).all (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
abbrev vp:List St:=(Rq ja mm iA aj k4 i8 pD 0xa65968a68a69a659649628e39e4925 14).flatMap (kidsL ja i8 pD 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:(Rq ja mm iA aj k4 i8 pD 0xa65968a68a69a659649628e39e4925 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:(vp.take 6).all (Fn ja mm lL i8 pD 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jg:((vp.drop 6).take 8).all (Fn ja mm lL i8 pD 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jf:(vp.drop 14).all (Fn ja mm lL i8 pD 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma md:((((((((((checkNodeS kW se sf je mu 9058467 8 io)&&(ar.all (fun a=>a==jx||aZ.contains a)))&&(chkTr (unpackSw lB) lE kW ag d7))&&(d7.all (fun a=>ar.contains a)))&&((((checkNodeS jd kx kQ i6 ke 2307011270753 10 ip)&&(checkNodeS jd kx kQ i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10 iq))&&(kb.all (fun r=>[jp,63,pB,lG,kk,jq,jx,jj,jk].contains r)))&&(jS.all (fun r=>[jx,63,pB,lG,kk,jq,jj,jk].contains r))))&&((((j3.all (fun r=>[jk,63,pB,lG,kk,jq,jj].contains r))&&(lp.all (fun r=>[jj,63,pB,lG,kk,jq].contains r)))&&(k3.all (fun r=>[jq,63,pB,lG,kk].contains r)))&&(ou.all (fun r=>[lG,pB,kk].contains r))))&&((((chkTr (unpackSw vt) 14646775 jd INP_ALL ir)&&(checkNodeS ku o8 o9 i9 32 32 10 it))&&(chkTr (unpackSw 0x5494a14cf59b5c33ca32238934a41c4440cc02404c11e24719f2211e22992e47a089a6d961a) qu jH aj bk))&&(chkTr (unpackSw 0x4994da51b55c59d5de) 855850227 pC INP_ALL iu)))&&(((((((chkTr (unpackSw 0x56148f5094c959b5c33e030e38834941a4420e400208c04c11e25f1892997a082089c61a69a) m8 mP INP_ALL cQ)&&(chkTr (unpackSw 0x1c76597df4d304d15211100e0d008f) lK m8 INP_ALL iv))&&(chkTr (unpackSw un) 6124992 7989120 ac d8))&&(d8.all (fun a=>ac.contains a)))&&((((checkNodeS uF 3225440320 21476746624 jY jk 36012964067 8 iw)&&(chkTr (unpackSw 0x2cf2891e125b18321540f3643de3063988a185a7828147587156546d56056975554841030c3) 49404185518 uF aj d9))&&(d9.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x5532a322125f1a22e41e011d09b0d901c15e05a3cd) uG jU INP_ALL ix)))&&((((chkTr (unpackSw mk) 56922427445 uG INP_ALL iy)&&(chkTr (unpackSw oD) 63250345600 jT INP_ALL dz))&&(chkTr (unpackSw uH) 385971671 sj INP_ALL dw))&&(checkNodeS ja mm lL i8 i7 0x269a69a69a69a69a69a59659659659659659659659659659659659659659249249249249249238e38e38a28a28a28a1 14 iz)))&&((((chkKill nC 11 14 a7)&&(a7.all (fun a=>ae.contains a)))&&(chkTr (unpackSw uh) mK nD aO bQ))&&(chkKill mK 10 14 aO))))&&(((((((chkTr (unpackSw 0x619830c49262479e0441d634a4d06627dc08621239850c69e8242503d610628c41259872489e2d8458) 44034162688 pK aj bI)&&(checkNodeS ja mm lL i8 pD 0xa65968a68a69a659649628e39e4925 14 iA))&&(chkTr (unpackSw uB) qe m8 ai cz))&&(chkTr (unpackSw 0x5574955143c53033823414044460e30210a005f12216425d19b21a1d929c2de86361a69a) 25082032151 m9 ai b6))&&((((chkTr (unpackSw 0x824233a03e246431f36120851469a) jc jc ai ea)&&(ea.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x3df3224644233a03615535146e261f7647236a16600df0221641230a0061247208) 5453905920 pv ai bM))&&(chkTr (unpackSw 0x1200a10e316202405f4143953d745631835329a21b25d2dc19e1d989f8608df7a05935545d34947196da75961a) 19634061312 pW ai a4)))&&((((chkTr (unpackSw 0x3df3224644233a13605536d90e201f1641230a106085f247) 18543280128 pO ai bV)&&(chkTr (unpackSw 0x7607246636e26a161f44840c34b3ca3893072cb2888e38a01421025d4594) 19629416448 nv ai aW))&&(chkTr (unpackSw 0x2e32a41e025f1a22214644233603e231f3a18e385f75d6d95c55864c2541484503) 18538823697 o4 ai br))&&(chkTr (unpackSw 0x2e32a41e226019f2214644233603e231f3a18e37e275d65c5d74d6145044) pV ld ai a9)))&&((((chkTr (unpackSw py) pm mH ai eb)&&(eb.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x36365f4e11e406230b60748918c7a400a70b58f29211074c5db15c6890966ca) p4 nK ai bo))&&(chkTr (unpackSw 0x11d09c0da15e01905b4233a23e046431f36129d21a25b2de1991dc820860516554) j4 jG ai bC))))&&(((((((chkTr (unpackSw 0xb19731149d6237850491d534f4db6617c309521b5216a10ca25655c6e210c29841259e72488615e2e45de764) my oI aH bU)&&(checkNodeS lM 3560984598 21527076865 i6 rb 0x8e18a29249a69a69a38e1861 11 iB))&&(checkNodeS lM 3560984598 21527076865 i6 np 0x218a29249a69a69a38e1861 11 iC))&&(chkKill lM 11 14 a1))&&((((checkNodeS j2 ov nX i9 32 32 11 ec)&&(checkNodeS j2 ov nX i9 32 32 11 iD))&&(checkNodeS j2 ov nX i9 32 32 11 ed))&&(chkTr (unpackSw 0x1da2dd29e19925b21c6427457066016c36848e38615d755504e15111200d0cf090) 45108169344 j6 aU a3)))&&((((chkTr (unpackSw 0x1c22c324520628418104e14f0d109211000d75b6dd3544553d73984163138e1863) kD oo aU cH)&&(cH.all (fun a=>aA.contains a)))&&(chkTr (unpackSw 0x2496db8615550c33cf) nx j6 aU a3))&&(checkNodeS jT nn m5 jY oF 141474 10 iE)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma IG:T kW ar 8 [jx]:=N (G (G (G md))) (E Ba (E (Y 4079 va) (E (Y 4079 tG) (E (Y 4079 s9) J)))) (by decide +kernel)
lemma IH:T kW ar 8 []:=B jx (H (G (G md))) IF IG
lemma II:X kW ar 8:=subRefuteFrom_of_rootFree IH
lemma Bc:X lE ag 8:=U _ (F (G (G md))) (Z (I (G (G md))) II)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IW:T jd ag 10 j3:=N (G (H (G md))) (E (Y 3839 ru) (E (Y 3839 qz) (E wq (E vc (E (Y 3839 tb) (E (Y 3839 qE) (E Bc J))))))) (expandR jd kx kQ i6 ke 7 (Rq jd kx ip ag j3 i6 ke 2307011270753 10) IL (all_first yO (Fn jd kx kQ i6 ke 9) 32 IK IJ))
lemma IU:T jd al 10 jS:=N (F (H (H mb))) (E tI J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IV:T jd INP_ALL 10 kb:=N (H (H (G md))) (E pE (E qz (E ru (E pF (E rZ (E rv (E rU (E tJ (E rc (E qE (E tb (E pJ (E qw (E ss (E pb (E su (E qR (E qP (E sN (E sM (E tP (E sv (E rY (E qN (E sl (E rh (E qx (E rM (E rT (E rj (E ri J))))))))))))))))))))))))))))))) (expandR jd kx kQ i6 0x20820820820820820820820820820820820820820820820 7 (Rq jd kx iq INP_ALL kb i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10) IT (all_first rl (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9) 13 IS (all_next rl (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9) 13 13 IR (all_next rl (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9) 26 5 IQ (all_next rl (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9) 31 13 IP (all_next rl (Fn jd kx kQ i6 0x20820820820820820820820820820820820820820820820 9) 44 10 IN IM))))))
lemma IX:T jd INP_ALL 10 jS:=B jp (G (F (G l5))) IU (rootFree_reqMono (F (H (G md))) IV)
lemma IZ:T jd INP_ALL 10 j3:=B jx (I (H (G l5))) IW (rootFree_reqMono (I (H (G md))) IX)
lemma I1:T jd INP_ALL 10 lp:=B jk (H (G (G l9))) IY (rootFree_reqMono (G (F (G md))) IZ)
lemma I3:T jd INP_ALL 10 k3:=B jj (G (G (G l9))) I0 (rootFree_reqMono (H (F (G md))) I1)
lemma I5:T jd INP_ALL 10 kM:=B jq (G (H (F l5))) I2 (rootFree_reqMono (F (F (G md))) I3)
lemma I7:T jd INP_ALL 10 ou:=B 63 (I (G (H l9))) I4 I5
lemma I9:T jd INP_ALL 10 MH:=B lG (G (H (H l9))) I6 (rootFree_reqMono (I (F (G md))) I7)
lemma Jb:T jd INP_ALL 10 mx:=B pB (I (I (G l9))) I8 I9
lemma Jc:T jd INP_ALL 10 []:=B kk (I (G (F l5))) Ja Jb
lemma Bd:X jd INP_ALL 10:=subRefuteFrom_of_rootFree Jc
lemma r4:X 14646775 INP_ALL 10:=U _ (G (I (G md))) (Y 3983 Bd)
lemma wQ:X ku ac 10:=O (H (I (G md))) (E sG J) (by decide +kernel)
lemma Be:X qu aj 9:=U _ (F (I (G md))) (Z (G (I (G l7))) sK)
lemma tV:X 855850227 INP_ALL 8:=U _ (I (I (G md))) (Y 3279 rx)
lemma tS:X m8 INP_ALL 8:=U _ (G (G (H md))) (Y 3727 pE)
lemma vm:X lK INP_ALL 8:=U _ (H (G (H md))) (Y 2553 tS)
lemma Jd:X 6124992 ac 6:=U _ (F (G (H md))) (Z (I (G (H md))) vz)
lemma wO:X uF ac 8:=O (G (H (H md))) (E rd (E rE (E qI (E (Y 4091 ps) (E (Y 4091 qL) (E Jd J)))))) (by decide +kernel)
lemma Bf:X 49404185518 aj 8:=U _ (H (H (H md))) (Z (F (H (H md))) wO)
lemma tg:X uG INP_ALL 8:=U _ (I (H (H md))) (Y 3855 ru)
lemma tW:X 56922427445 INP_ALL 8:=U _ (G (F (H md))) (Y 3452 tg)
lemma vn:X 63250345600 INP_ALL 8:=U _ (H (F (H md))) (Y 3758 qM)
lemma vo:X 385971671 INP_ALL 8:=U _ (F (F (H md))) (Y 1943 sB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LV:T ja aq 14 ji:=N (I (F (H md))) (E (Z (I (H (H l3))) wP) (E (Y 2043 tN) (E (Y 2043 th) (E (Y 2043 tT) (E (Y 2043 tU) (E (Y 2043 tQ) (E (Y 2043 tR) (E (Y 2043 vl) (E (Z (I (H (H l3))) vk) (E (Y 2043 r4) (E (Z (F (H (H l3))) Aj) (E (Z (I (H (H l3))) wt) (E (Z (I (H (H l3))) wQ) (E (Z (I (H (H l3))) wz) (E (Z (F (H (H l3))) wB) (E (Z (I (H (H l3))) rs) (E (Z (F (H (H l3))) yF) (E (Z (I (H (H l3))) vd) (E (Z (I (H (H l3))) sG) (E (Z (F (H (H l3))) wn) (E (Z (F (H (H l3))) Be) (E (Z (I (H (H l3))) rP) (E (Z (I (H (H l3))) rQ) (E (Z (I (H (H l3))) wD) (E (Y 2043 rV) (E (Y 2043 qQ) (E (Y 2043 rO) (E (Y 2043 pE) (E (Y 2043 rx) (E (Y 2043 tV) (E (Y 2043 sw) (E (Y 2043 qz) (E (Z (I (H (H l3))) wL) (E (Y 2043 vm) (E (Y 2043 tS) (E (Y 2043 rR) (E (Z (I (H (H l3))) wO) (E (Z (F (H (H l3))) Bf) (E (Y 2043 tg) (E (Y 2043 tW) (E (Y 2043 rS) (E (Y 2043 qM) (E (Y 2043 tO) (E (Y 2043 sB) (E (Y 2043 sH) (E (Y 2043 vn) (E (Y 2043 vo) (E (Z (I (H (H l3))) re) (E zT (E (Z (I (H (H l3))) sE) (E (Z (F (H (H l3))) yA) (E (Y 2043 tK) (E (Y 2043 tL) (E (Z (I (H (H l3))) sq) (E (Y 2043 rH) (E (Y 2043 pF) (E (Z (I (H (H l3))) rG) (E (Z (I (H (H l3))) tv) (E (Z (I (H (H l3))) wr) (E (Y 2043 qK) (E (Y 2043 rI) (E (Z (F (H (H l3))) yk) (E (Z (F (H (H l3))) yl) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma LW:T ja a7 14 [63,lG,kk,q9,kf,jP,jq,jx,jp,jj]:=killP (G (I (H md))) (Z (H (I (H md))) vH)
lemma Je:X mK aO 10:=U _ (F (I (H md))) (Z (G (H (G lX))) vL)
lemma LX:T ja aO 14 [pB,lG,kk,q9,kf,jP,jq,jx,jp,jj]:=killP (I (I (H md))) Je
lemma Jj:X 44034162688 aj 4:=U _ (G (G (F md))) (Z (H (I (G lU))) w6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LY:T ja aj 14 k4:=N (H (G (F md))) (E (Y 2047 tV) (E wB (E yF (E wM (E (Y 2047 r4) (E A9 (E (Y 2047 th) (E yA (E Be (E Bf (E (Y 2047 tg) (E xn (E Jj (E vC (E (Y 2047 xj) (E v5 (E (Y 2047 qR) (E A8 (E (Y 2047 tW) (E zS J)))))))))))))))))))) (expandR ja mm lL i8 pD 11 (Rq ja mm iA aj k4 i8 pD 0xa65968a68a69a659649628e39e4925 14) Ji (all_first vp (Fn ja mm lL i8 pD 13) 6 Jh (all_next vp (Fn ja mm lL i8 pD 13) 6 8 Jg Jf)))
lemma Bg:X qe ai 9:=U _ (F (G (F md))) (Z (I (F (H l8))) An)
lemma Bh:X 25082032151 ai 9:=U _ (I (G (F md))) (Z (I (I (H l9))) wy)
lemma wR:X jc ai 9:=U _ (G (H (F md))) (Z (H (H (F md))) rP)
lemma Bi:X 5453905920 ai 4:=U _ (F (H (F md))) (Z (G (H (I lU))) sX)
lemma Bj:X 19634061312 ai 4:=U _ (I (H (F md))) (Z (F (G (H lW))) sn)
lemma Bk:X 18543280128 ai 4:=U _ (G (F (F md))) (Z (G (H (H lY))) vT)
lemma Bl:X 19629416448 ai 4:=U _ (H (F (F md))) (Z (H (G (F lU))) vw)
lemma Bm:X 18538823697 ai 4:=U _ (F (F (F md))) (Z (G (F (I lU))) vy)
lemma Bn:X pV ai 6:=U _ (I (F (F md))) (Z (H (H (H lU))) uN)
lemma Bo:X pm ai 8:=U _ (G (I (F md))) (Z (H (I (F md))) yz)
lemma Bp:X p4 ai 8:=U _ (F (I (F md))) (Z (H (G (G lZ))) ty)
lemma Bq:X j4 ai 9:=U _ (I (I (F md))) (Z (F (F (I lS))) rs)
lemma Jk:X my aH 7:=U _ (G (G (I md))) (Z (H (G (F lX))) vQ)
lemma Jl:T lM aH 11 []:=N (H (G (I md))) (E (Z (F (H (I lT))) Bg) (E (Z (F (H (I lT))) Bh) (E (Z (F (H (I lT))) wR) (E (Y 3999 rg) (E (Y 3999 s6) (E (Z (F (H (I lT))) Bi) (E (Z (F (H (I lT))) Bj) (E (Z (F (H (I lT))) Bk) (E (Z (F (H (I lT))) Bl) (E (Z (F (H (I lT))) Bm) (E (Z (F (H (I lT))) yp) (E (Z (F (H (I lT))) Bn) (E (Z (F (H (I lT))) Bo) (E (Z (F (H (I lT))) Bp) (E (Z (F (H (I lT))) Bq) (E Jk J)))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jm:T lM ai 11 k6:=N (F (G (I md))) (E Bg (E Bh (E wR (E (Y 4063 rg) (E (Y 4063 s6) (E Bi (E Bj (E Bk (E Bl (E Bm (E yp (E Bn (E Bo (E Bp (E Bq J))))))))))))))) (by decide +kernel)
lemma Jn:T lM ai 11 []:=B jP (H (F (G mb))) Jl Jm
lemma wS:X lM ai 11:=subRefuteFrom_of_rootFree Jn
lemma LZ:T ja a1 14 [63,pB,lG,kk,q9,jP,jq,jx,jp,jk]:=killP (I (G (I md))) (Z (I (F (I lT))) wS)
lemma JQ:T j2 ay 11 []:=N (G (H (I md))) (E Aa J) (by decide +kernel)
lemma JO:T j2 aT 11 jl:=N (H (H (I md))) (E xt J) (by decide +kernel)
lemma JM:T j2 aS 11 jC:=N (F (H (I md))) (E zy J) (by decide +kernel)
lemma Jo:X 45108169344 aU 7:=U _ (I (H (I md))) (Z (H (I (F lU))) tn)
lemma Jp:X kD aU 7:=U _ (G (F (I md))) (Z (H (F (I md))) ym)
lemma Jq:X nx aU 7:=U _ (F (F (I md))) (Z (H (I (F lU))) tn)
lemma Br:X jT aU 10:=O (I (F (I md))) (E Jo (E Jp (E Jq J))) (by decide +kernel)
abbrev yQ:List St:=(Rq j2 ov iG af kO i9 0x20820820820820820820820820820820820820820820820820820820820820 0x279e79e69a69a69a69a69a69a69659659659249249249249238e38a28a2861 11).flatMap (kidsL j2 i9 0x20820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jy:(Rq j2 ov iG af kO i9 0x20820820820820820820820820820820820820820820820820820820820820 0x279e79e69a69a69a69a69a69a69659659659249249249249238e38a28a2861 11).all (fun s=>!isGoalW ov s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jx:(yQ.take 11).all (Fn j2 ov nX i9 0x20820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jw:(yQ.drop 11).all (Fn j2 ov nX i9 0x20820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev yT:List St:=(Rq kG pp iJ ag jI i6 ke 2511021955427 10).flatMap (kidsL kG i6 ke 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J1:(Rq kG pp iJ ag jI i6 ke 2511021955427 10).all (fun s=>!isGoalW pp s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J0:(yT.take 26).all (Fn kG pp o1 i6 ke 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JZ:(yT.drop 26).all (Fn kG pp o1 i6 ke 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma me:((((((((((chkTr (unpackSw 0x1e12242e32a226019f7cf8128d189084e78d4d55185d759605109014e10f0d200d35039045041065b69e75d71c) qT lH ai aQ)&&(chkTr (unpackSw 0x1dd2d929a19e25b21c7d78d38947988558164c55c15824865435040451410c335144d3cf) mh ks aC aL))&&(chkTr (unpackSw 0x8414200240b38a3c944830c3472c71888978168558d47987d359d51c55b5da49e4d969c) nF ny aC aL))&&(chkTr (unpackSw 0x2106009f0e212316419b1da21925c29d2de30f49f4e05215625a35e47a1) 7633661952 sg ai bX))&&((((chkTr (unpackSw mS) oZ r7 ai cj)&&(checkNodeS lK 3833745408 38706880512 je jk 38177220965 10 iF))&&(aC.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x1030840c214140f3903ce44d29b21c25a2d919e1dd8958168548d37987d759651471c69a) k8 lK a5 cI)))&&((((cI.all (fun a=>aC.contains a))&&(chkTr (unpackSw oJ) p0 kR af bg))&&(chkTr (unpackSw oY) qY kD af aK))&&(chkTr (unpackSw mO) qq oE af bR)))&&((((chkTr (unpackSw 0x1170980d31550160543923cd2a322425f2e11a21e08978158568d87937d469e6d9) nN ob af aP)&&(chkTr (unpackSw 0x1170980d31550160543923cd20c2478978158568d87937d451855369e6d9) 8788032 ob af aP))&&(chkTr (unpackSw oY) 13045760 mi af bv))&&(chkTr (unpackSw 0x5534953cd30f0c100325f1a12221e02a32e48617a16d961b) 25776193536 pu af bf)))&&(((((((chkTr (unpackSw mO) 42960161280 m1 af aW)&&(chkTr (unpackSw 0x1170950d31560180543cd44d2472c78978158588d37967d46d9759) 4527168 pW af a4))&&(checkNodeS j2 ov nX i9 0x20820820820820820820820820820820820820820820820820820820820820 0x279e79e69a69a69a69a69a69a69659659659249249249249238e38a28a2861 11 iG))&&(kO.all (fun r=>[jj,jP,jq,jp,jk].contains r)))&&((((af.all (fun a=>a==jP||aT.contains a))&&(chkTr (unpackSw pG) nd j2 ar cJ))&&(cJ.all (fun a=>af.contains a)))&&(chkKill nd 11 14 cW)))&&((((cW.all (fun a=>ar.contains a))&&(chkKill k8 10 14 a5))&&(chkKill oH 10 14 aA))&&(chkKill jQ 10 14 aV)))&&((((chkTr (unpackSw kX) y6 ly ad aM)&&(chkTr (unpackSw 0x3c531145740b39d3635444855c458a51c4e26c160b74570768b65f0c600a10c08c06484c7878ca88980b7cb189288) 1625 pO au bV))&&(checkNodeS uI 3221279318 30064846217 i6 lg 0x9a69a69248e2 11 iH))&&(aD.all (fun a=>ad.contains a)))))&&(((((((chkKill uI 11 14 aD)&&(chkTr (unpackSw 0x2d129d1e325718521d41e3643d830639e89a85478281a75871c6546d66046975554831040c3) uJ nC au ci))&&(chkKill uJ 11 14 au))&&(chkTr (unpackSw nV) o0 j2 al cJ))&&((((chkKill o0 11 14 bA)&&(bA.all (fun a=>al.contains a)))&&(chkKill nd 11 14 cX))&&(cX.all (fun a=>ar.contains a))))&&((((chkKill jT 10 14 aU)&&(chkKill kW 10 14 bi))&&(chkKill lE 10 14 aB))&&(chkKill o0 11 14 aJ)))&&((((chkKill o0 11 14 al)&&(chkKill lM 11 14 a6))&&(a6.all (fun a=>ai.contains a)))&&(chkKill nd 11 14 aZ))))&&(((((((chkTr (unpackSw 0xc51931d42152572962d831935a39b3dd41c45e863) kC jQ af ee)&&(ee.all (fun a=>ae.contains a)))&&(checkNodeS kG pp o1 i6 32 33 10 b8))&&(chkTr (unpackSw 0x2e42a31e025f1a22213cd6d95530c1) mE k5 ax bn))&&((((chkTr (unpackSw 0x51820c11d09e0dc01915b05a392824) 31138631709 pX aI bg)&&(checkNodeS kG pp o1 i6 32 33 10 iI))&&(checkNodeS kG pp o1 i6 ke 2511021955427 10 iJ))&&(checkNodeS ja mm lL i8 ke 2376820734242 14 iK)))&&((((chkTr (unpackSw uH) 10385895 lE ag ef)&&(ef.all (fun a=>ag.contains a)))&&(checkNodeS ja mm lL i8 i7 0x269a69a59659659659659659659659659659659659659659659659659249249249249248e38e38e38e38a28a28a28a1 14 iL))&&(chkKill ko 11 14 aE)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma JK:T j2 aU 11 jo:=N (G (H (I md))) (E Br J) (by decide +kernel)
lemma Jr:X qT ai 4:=U _ (G (G (G me))) (Z (F (H (H lV))) ro)
lemma Js:X mh aC 7:=U _ (H (G (G me))) (Z (I (F (G lV))) rC)
lemma Jt:X nF aC 7:=U _ (F (G (G me))) (Z (H (F (G lV))) uS)
lemma Ju:X 7633661952 ai 6:=U _ (I (G (G me))) (Z (H (F (I lY))) vY)
lemma Jv:X oZ ai 6:=U _ (G (H (G me))) (Z (H (F (I lW))) xm)
lemma yP:X lK aC 10:=O (H (H (G me))) (E (Z (F (H (G me))) Jr) (E (Z (G (F (F lZ))) zz) (E Js (E Jt (E (Z (F (H (G me))) Ju) (E (Z (F (H (G me))) Jv) J)))))) (by decide +kernel)
lemma Bs:X k8 a5 10:=U _ (I (H (G me))) (Z (G (F (G me))) yP)
lemma JI:T j2 a5 11 js:=N (F (H (I md))) (E Bs J) (by decide +kernel)
lemma Jz:X p0 af 6:=U _ (H (F (G me))) (Z (G (I (H lV))) tp)
lemma JA:X qY af 6:=U _ (F (F (G me))) (Z (H (H (I lW))) qC)
lemma JB:X qq af 6:=U _ (I (F (G me))) (Z (G (F (G lX))) uU)
lemma JC:X nN af 4:=U _ (G (I (G me))) (Z (G (F (G lY))) rr)
lemma JD:X 8788032 af 4:=U _ (H (I (G me))) (Z (G (F (G lY))) rr)
lemma JE:X 13045760 af 4:=U _ (F (I (G me))) (Z (I (H (H lY))) vU)
lemma JF:X 25776193536 af 4:=U _ (I (I (G me))) (Z (I (H (F lU))) sW)
lemma JG:X 42960161280 af 4:=U _ (G (G (H me))) (Z (I (G (F lU))) tm)
lemma JH:X 4527168 af 4:=U _ (H (G (H me))) (Z (F (G (H lW))) sn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JJ:T j2 af 11 kO:=N (F (G (H me))) (E wu (E wJ (E (Y 4087 qM) (E v3 (E v4 (E AQ (E rN (E (Y 4087 rX) (E AN (E (Y 4087 vf) (E (Y 4087 sC) (E qC (E Jz (E xr (E AM (E uU (E JA (E JB (E (Y 4087 rn) (E (Y 4087 te) (E (Y 4087 s4) (E (Y 4087 s5) (E (Y 4087 ps) (E (Y 4087 wl) (E (Y 4087 rK) (E (Y 4087 s3) (E (Y 4087 rY) (E tm (E JC (E vU (E AU (E yb (E JD (E JE (E JF (E JG (E JH (E (Y 4087 u3) (E (Y 4087 rL) (E (Y 4087 qx) (E (Y 4087 ri) J))))))))))))))))))))))))))))))))))))))))) (expandR j2 ov nX i9 0x20820820820820820820820820820820820820820820820820820820820820 8 (Rq j2 ov iG af kO i9 0x20820820820820820820820820820820820820820820820820820820820820 0x279e79e69a69a69a69a69a69a69659659659249249249249238e38a28a2861 11) Jy (all_first yQ (Fn j2 ov nX i9 0x20820820820820820820820820820820820820820820820820820820820820 10) 11 Jx Jw))
lemma JL:T j2 af 11 js:=B jj (G (F (H lT))) JI (rootFree_reqMono (I (G (H me))) JJ)
lemma JN:T j2 af 11 jo:=B jp (F (F (H lT))) JK (rootFree_reqMono (I (F (F lS))) JL)
lemma JP:T j2 af 11 jC:=B jk (I (F (H lT))) JM (rootFree_reqMono (G (I (F lS))) JN)
lemma JR:T j2 af 11 jl:=B jP (G (H (H me))) JO JP
lemma JS:T j2 af 11 []:=B jq (H (H (F lT))) JQ JR
lemma yR:X j2 af 11:=subRefuteFrom_of_rootFree JS
lemma vq:X nd ar 11:=U _ (H (H (H me))) (Z (F (H (H me))) yR)
lemma L0:T ja cW 14 j1:=killP (I (H (H me))) (Z (G (F (H me))) vq)
lemma L1:T ja a5 14 [63,pB,lG,q9,kf,jP,jq,jx,jp,jk]:=killP (H (F (H me))) Bs
lemma L2:T ja aA 14 [63,pB,kk,q9,kf,jP,jq,jx,jp,jk]:=killP (F (F (H me))) zC
lemma L3:T ja aV 14 [63,lG,kk,q9,kf,jP,jq,jx,jp,jk]:=killP (I (F (H me))) ze
lemma JT:X y6 ad 6:=U _ (G (I (H me))) (Z (I (G (I lW))) rq)
lemma JU:X 1625 au 4:=U _ (H (I (H me))) (Z (G (H (H lY))) vT)
lemma JV:X uI aD 11:=O (F (I (H me))) (E (Z (I (I (H me))) sD) (E rC (E (Z (I (I (H me))) rq) (E (Z (I (I (H me))) JT) (E (Z (I (I (H me))) qH) (E (Z (I (I (H me))) pI) (E (Z (I (I (H me))) u2) (E (Z (H (G (I ma))) JU) J)))))))) (by decide +kernel)
lemma L4:T ja aD 14 [pB,lG,kk,q9,kf,jP,jq,jx,jp,jk]:=killP (G (G (F me))) JV
lemma JW:X uJ au 11:=U _ (H (G (F me))) (Z (H (G (F lW))) vH)
lemma L5:T ja au 14 [63,pB,lG,kk,q9,kf,jP,jq,jx,jp,jk]:=killP (F (G (F me))) JW
lemma yS:X o0 al 11:=U _ (I (G (F me))) (Z (F (H (H me))) yR)
lemma L6:T ja bA 14 [63,pB,lG,kk,q9,jP,jq,jx,jj,jk]:=killP (G (H (F me))) (Z (H (H (F me))) yS)
lemma L7:T ja cX 14 [63,pB,lG,kk,kf,jP,jq,jx,jj,jk]:=killP (F (H (F me))) (Z (I (H (F me))) vq)
lemma L8:T ja aU 14 [63,pB,lG,q9,kf,jP,jq,jx,jj,jk]:=killP (G (F (F me))) Br
lemma L9:T ja bi 14 [63,pB,kk,q9,kf,jP,jq,jx,jj,jk]:=killP (H (F (F me))) zG
lemma Ma:T ja aB 14 [63,lG,kk,q9,kf,jP,jq,jx,jj,jk]:=killP (F (F (F me))) zF
lemma Mb:T ja aJ 14 [pB,lG,kk,q9,kf,jP,jq,jx,jj,jk]:=killP (I (F (F me))) (Z (H (H (I l6))) yS)
lemma Mc:T ja al 14 [63,pB,lG,kk,q9,kf,jP,jq,jx,jj,jk]:=killP (G (I (F me))) yS
lemma Md:T ja a6 14 [63,pB,lG,kk,q9,jP,jq,jp,jj,jk]:=killP (H (I (F me))) (Z (F (I (F me))) wS)
lemma Me:T ja aZ 14 jz:=killP (I (I (F me))) (Z (F (F (I mb))) vq)
lemma Kb:X kC af 9:=U _ (G (G (I me))) (Z (H (G (I me))) zw)
lemma J8:T kG a6 10 []:=N (F (G (I me))) (E Ak J) (by decide +kernel)
lemma JX:X mE ax 8:=U _ (I (G (I me))) (Z (G (G (I l7))) sL)
lemma J6:T kG ax 10 rz:=N (F (G (I me))) (E JX J) (by decide +kernel)
lemma J4:T kG ak 10 ow:=N (F (G (I me))) (E vX J) (by decide +kernel)
lemma JY:X 31138631709 aI 8:=U _ (G (H (I me))) (Z (G (G (H lT))) xo)
lemma J2:T kG aI 10 nf:=N (H (H (I me))) (E JY J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J3:T kG ag 10 jI:=N (F (H (I me))) (E (Y 3839 tE) (E v7 (E vc (E (Y 3839 qL) (E (Y 3839 rB) (E (Y 3839 rt) (E (Y 3839 tc) J))))))) (expandR kG pp o1 i6 ke 7 (Rq kG pp iJ ag jI i6 ke 2511021955427 10) J1 (all_first yT (Fn kG pp o1 i6 ke 9) 26 J0 JZ))
lemma J5:T kG ag 10 nf:=B 63 (F (F (I l7))) J2 J3
lemma J7:T kG ag 10 ow:=B lG (I (F (I l7))) J4 J5
lemma J9:T kG ag 10 rz:=B kk (G (G (G l8))) J6 J7
lemma Ka:T kG ag 10 []:=B kf (G (F (I l7))) J8 J9
lemma yU:X kG ag 10:=subRefuteFrom_of_rootFree Ka
lemma Mf:T ja ax 14 ln:=N (I (H (I me))) (E (Y 3831 tT) (E (Z (G (I (F l7))) Kb) (E (Z (H (I (F l7))) yU) (E (Y 3831 r4) (E (Z (G (I (F l7))) v3) (E (Z (H (I (F l7))) wH) (E (Y 3831 tU) J))))))) (by decide +kernel)
lemma Bt:X 10385895 ag 8:=U _ (G (F (I me))) (Z (H (F (I me))) Bc)
lemma Mg:T ja ak 14 lk:=N (F (F (I me))) (E (Z (H (F (F lY))) wP) (E (Y 3835 tN) (E (Y 3835 th) (E (Y 3835 tT) (E (Y 3835 tU) (E (Y 3835 tQ) (E (Y 3835 tR) (E (Y 3835 vl) (E (Z (H (F (F lY))) vk) (E (Y 3835 r4) (E (Z (H (F (F lY))) wt) (E (Z (F (F (F lY))) Am) (E (Z (F (F (F lY))) AC) (E (Z (F (F (F lY))) yU) (E (Z (F (F (F lY))) AK) (E (Z (H (F (F lY))) wQ) (E (Z (H (F (F lY))) wz) (E (Z (H (F (F lY))) rs) (E (Z (H (F (F lY))) vd) (E (Z (H (F (F lY))) sG) (E (Z (F (F (F lY))) wE) (E (Z (H (F (F lY))) rP) (E (Z (H (F (F lY))) rQ) (E (Z (H (F (F lY))) wD) (E (Z (F (F (F lY))) AJ) (E z8 (E (Y 3835 rV) (E (Y 3835 qQ) (E (Y 3835 rO) (E (Y 3835 pE) (E (Y 3835 rx) (E (Y 3835 tV) (E (Y 3835 sw) (E (Y 3835 qz) (E (Z (H (F (F lY))) wL) (E (Y 3835 vm) (E (Y 3835 tS) (E (Y 3835 rR) (E (Z (H (F (F lY))) wO) (E (Y 3835 tg) (E (Y 3835 tW) (E (Y 3835 rS) (E (Y 3835 qM) (E (Y 3835 tO) (E (Y 3835 sB) (E (Z (F (F (F lY))) Bt) (E (Y 3835 sH) (E (Y 3835 vn) (E (Y 3835 vo) (E (Z (F (F (F lY))) wx) (E (Z (F (F (F lY))) As) (E (Z (H (F (F lY))) re) (E xy (E sZ (E vX (E (Z (H (F (F lY))) sE) (E (Z (F (F (F lY))) wf) (E (Z (F (F (F lY))) wH) (E xE (E (Y 3835 tK) (E (Y 3835 tL) (E (Z (H (F (F lY))) sq) (E (Z (H (F (F lY))) rG) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Mh:T ja aE 14 [63,lG,kk,q9,kf,jP,jq,jp,jj,jk]:=killP (I (F (I me))) (Z (I (F (I lV))) zx)
abbrev rm:List St:=(Rq ja mm iQ ag kY i8 rb 0xa68a298e39659a29268e6967 14).flatMap (kidsL ja i8 rb 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KE:(Rq ja mm iQ ag kY i8 rb 0xa68a298e39659a29268e6967 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KD:(rm.take 6).all (Fn ja mm lL i8 rb 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KC:((rm.drop 6).take 1).all (Fn ja mm lL i8 rb 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KB:((rm.drop 7).take 2).all (Fn ja mm lL i8 rb 13)=true:=by decide +kernel
abbrev yV:List St:=((rm.drop 9).take 1).flatMap (kidsL ja i8 rb 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ku:((rm.drop 9).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:(yV.take 10).all (Fn ja mm lL i8 rb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:(yV.drop 10).all (Fn ja mm lL i8 rb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KA:((rm.drop 9).take 1).all (Fn ja mm lL i8 rb 13)=true:=(expandR ja mm lL i8 rb 10 ((rm.drop 9).take 1) Ku (all_first yV (Fn ja mm lL i8 rb 12) 10 Kt Kr))
abbrev yW:List St:=((rm.drop 10).take 1).flatMap (kidsL ja i8 rb 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:((rm.drop 10).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:(yW.take 10).all (Fn ja mm lL i8 rb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:(yW.drop 10).all (Fn ja mm lL i8 rb 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:((rm.drop 10).take 1).all (Fn ja mm lL i8 rb 13)=true:=(expandR ja mm lL i8 rb 10 ((rm.drop 10).take 1) Kx (all_first yW (Fn ja mm lL i8 rb 12) 10 Kw Kv))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ky:(rm.drop 11).all (Fn ja mm lL i8 rb 13)=true:=by decide +kernel
abbrev yX:List St:=(Rt qv 3032662016 iR ah i9 kJ 0x8628a69269268a2 11).flatMap (kidsL qv i9 kJ 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KI:(Rt qv 3032662016 iR ah i9 kJ 0x8628a69269268a2 11).all (fun s=>!isGoalW 3032662016 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KH:(yX.take 32).all (Fn qv 3032662016 64596025344 i9 kJ 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KG:(yX.drop 32).all (Fn qv 3032662016 64596025344 i9 kJ 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mf:((((((((((chkTr (unpackSw 0x51868682409e20c3926427056c4601) kL nD aI bQ)&&(chkKill kL 10 14 aI))&&(chkTr (unpackSw 0x58a50954b4875cc4c811008f0d100d15204e41c39b3dd31945e35a89c81b85d7998de7da) sk k5 aZ bz))&&(checkNodeS ku o8 o9 i9 32 33 10 iM))&&((((checkNodeS ku o8 o9 i9 32 33 10 bl)&&(checkNodeS ku o8 o9 i9 32 32 10 iN))&&(chkTr (unpackSw 0x5a15e0dc09b11d019) sk k5 INP_ALL iO))&&(chkTr (unpackSw 0x8090895098cc14c5cc78a61c02248419631089671c10a5a22844108440d654a7c80484c8) 201376512 pl ag b3)))&&((((checkNodeS ku o8 o9 i9 0x820820820820820820820820820820820820820820820 0x9a69a69659659659249249249249249248e38e38a2861 10 iP)&&(ag.all (fun a=>a==q9||aZ.contains a)))&&(checkNodeS ja mm lL i8 rb 0xa68a298e39659a29268e6967 14 iQ))&&(chkKill lK 10 14 aC)))&&((((chkTr (unpackSw 0x1d42142c228e26019a7d88028c689284679e4d55c358f54249b04f08e1451110d201d34f41031c65b75d71c) 40812150784 lH ah aQ)&&(chkTr (unpackSw 0x2da2881ce26019420245d40e3e33173858dc8a079680471a6186865c65824c5544495503003) 41439723520 o4 ah br))&&(chkTr (unpackSw 0x11209e0e400c05839d3e330b35729721a2602d81881d489781985f8d87947d351c5546d961a) 50176122880 pL ah cC))&&(cC.all (fun a=>ae.contains a))))&&(((((((checkNodeS qv 3032662016 64596025344 i9 kJ 0x8628a69269268a2 11 iR)&&(chkKill qv 11 14 cB))&&(cB.all (fun a=>ah.contains a)))&&(chkKill kC 10 14 ay))&&((((chkKill oT 10 14 an)&&(chkKill jQ 10 14 aR))&&(checkNodeS jc lz k9 je 32 32 9 iS))&&(checkNodeS ja mm lL i8 i7 0x269a69a69a69a69a59659659659659659659659659659659659659659659659649249249249249248e38a28a28a28a2 14 iT)))&&((((aw.all (fun a=>ah.contains a))&&(chkKill qv 11 14 ah))&&(chkKill lM 11 14 aH))&&(chkKill nd 11 14 cY)))&&((((cY.all (fun a=>ar.contains a))&&(chkKill jR 10 14 aT))&&(chkTr (unpackSw 0x59b5494a15c34cf29922124719f2c11cd11e0c102405241d39b3d932345e35d89a81b85a7a08de7dd71c61a) qu jH ao eg))&&(eg.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x54d4815194c15875df3ce30239a3414084600c109c10a16225a19c21b1d929b2e185979a81d7dc89b8db69e) 24702092759 jR ao cF)&&(chkTr (unpackSw 0x10708d0d915305f40c3923de45831336420c25d2d71e382485a8d459d51e55c5dc4994da69c) 46892321515 jG ao cG))&&(checkNodeS ja mm lL i8 i7 0x269a69a69a69a69659659659659659659659659659659659659659649249249249249249249248e38e38a28a28a28a1 14 iU))&&(chkTr (unpackSw 0x34c64b4c81c97c704a31261148c18f79201041e58b29b89e11c44675c5ca2c38d014438a50980309654a844) pC lK cK cI))&&((((chkKill pC 10 14 cK)&&(chkTr (unpackSw 0xe19430248861a7a00501d63444ca65c7e208f2150d12573c554b6dd8631522d8) y6 oo aG cH))&&(checkNodeS uK 3225440342 21476746625 i9 jk 38227810466 11 iV))&&(chkKill uK 11 14 aG)))&&((((chkTr (unpackSw 0x5415074d959f5cd3c638c35e42408a05c12226219f20b1dd2a32e48237db69d) 52613550129 kD ao aK)&&(checkNodeS ja mm lL i8 jk 39269058853 14 iW))&&(chkKill lM 11 14 ai))&&(chkKill nd 11 14 ar)))&&((((chkKill j2 11 14 af)&&(chkKill j8 12 14 ac))&&(chkKill nC 11 14 ae))&&(checkNodeS ja mm lL i8 le 0x25a67923925963 14 iX))))&&(((((((checkNodeS jc lz k9 je 32 32 9 iY)&&(chkTr (unpackSw 0x5a010271a28889440e5625e452149f) m7 m7 ah b5))&&(checkNodeS jc lz k9 je lg 0x8a1924924923 9 iZ))&&(ah.all (fun a=>a==lG||an.contains a)))&&((((jI.all (fun r=>[lG,63,kk,kf].contains r))&&(ah.all (fun a=>a==kf||aC.contains a)))&&(nr.all (fun r=>[kf,63,kk].contains r)))&&(ah.all (fun a=>a==kk||ay.contains a))))&&((((rA.all (fun r=>[kk,63].contains r))&&(ah.all (fun a=>a==63||aw.contains a)))&&(chkTr (unpackSw 0x18d4991ce4da08521138b51d6978230c524b3d15576dd86329159d2d25de) qF o7 ao bs))&&(checkNodeS jc lz k9 je lR 562178210 9 i0)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Kc:X kL aI 10:=U _ (G (G (G mf))) (Z (G (H (G lX))) vL)
lemma Mi:T ja aI 14 [pB,lG,kk,q9,kf,jP,jq,jp,jj,jk]:=killP (H (G (G mf))) Kc
lemma Kd:X sk aZ 8:=U _ (F (G (G mf))) (Z (F (I (F lY))) sZ)
lemma Ko:T ku aZ 10 []:=N (I (G (G mf))) (E Kd J) (by decide +kernel)
lemma Km:T ku ax 10 sS:=N (G (H (G mf))) (E sL J) (by decide +kernel)
lemma Kk:T ku ak 10 ti:=rootFree_of_subRefuteFrom _ (Z (H (F (F lY))) wQ)
lemma Ke:X ku ae 10:=O (H (H (G mf))) (E vG J) (by decide +kernel)
lemma Ki:T ku aE 10 qB:=rootFree_of_subRefuteFrom _ (Z (I (F (I lV))) Ke)
lemma Kg:T ku aI 10 mL:=N (G (H (G mf))) (E v0 J) (by decide +kernel)
lemma Bu:X sk INP_ALL 7:=U _ (F (H (G mf))) (Y 1807 pF)
lemma Kf:X 201376512 ag 4:=U _ (I (H (G mf))) (Z (G (H (G l5))) xU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:T ku ag 10 pa:=N (G (F (G mf))) (E (Y 3839 qz) (E (Y 3839 sB) (E (Y 3839 pF) (E (Y 3839 Bu) (E (Y 3839 rv) (E AV (E Bb (E AI (E x8 (E (Y 3839 rc) (E (Y 3839 uL) (E (Y 3839 yD) (E (Y 3839 qE) (E (Y 3839 tb) (E (Y 3839 pJ) (E (Y 3839 pb) (E (Y 3839 v2) (E (Y 3839 su) (E (Y 3839 sN) (E (Y 3839 s9) (E (Y 3839 qN) (E u9 (E (Y 3839 tG) (E wq (E vc (E Kf (E (Y 3839 rh) (E (Y 3839 qx) (E (Y 3839 rM) (E (Y 3839 rj) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma Kj:T ku ag 10 mL:=B 63 (F (F (I l7))) Kg Kh
lemma Kl:T ku ag 10 qB:=B pB (F (H (I l7))) Ki Kj
lemma Kn:T ku ag 10 ti:=B lG (I (F (I l7))) Kk Kl
lemma Kp:T ku ag 10 sS:=B kk (G (G (G l8))) Km Kn
lemma Kq:T ku ag 10 []:=B q9 (H (F (G mf))) Ko Kp
lemma KF:X ku ag 10:=subRefuteFrom_of_rootFree Kq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:T ja ag 14 kY:=N (F (F (G mf))) (E tC (E wH (E xY (E (Y 3839 r4) (E (Y 3839 rH) (E wE (E (Y 3839 th) (E xZ (E wf (E Bt (E KF (E yU (E wq (E (Y 3839 yD) (E (Y 3839 tr) (E u9 J)))))))))))))))) (expandR ja mm lL i8 rb 11 (Rq ja mm iQ ag kY i8 rb 0xa68a298e39659a29268e6967 14) KE (all_first rm (Fn ja mm lL i8 rb 13) 6 KD (all_next rm (Fn ja mm lL i8 rb 13) 6 1 KC (all_next rm (Fn ja mm lL i8 rb 13) 7 2 KB (all_next rm (Fn ja mm lL i8 rb 13) 9 1 KA (all_next rm (Fn ja mm lL i8 rb 13) 10 1 Kz Ky))))))
lemma Mk:T ja aC 14 [63,pB,lG,kk,q9,jP,jx,jp,jj,jk]:=killP (I (F (G mf))) yP
lemma KJ:X 40812150784 ah 4:=U _ (G (I (G mf))) (Z (F (H (H lV))) ro)
lemma KK:X 41439723520 ah 4:=U _ (H (I (G mf))) (Z (G (F (I lU))) vy)
lemma Bv:X 50176122880 ah 9:=U _ (F (I (G mf))) (Z (I (I (G mf))) vG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yY:X qv ah 11:=O (G (G (H mf))) (E ty (E xK (E vB (E vO (E KJ (E AW (E KK (E xI (E yE (E Bv J)))))))))) (expandR qv 3032662016 64596025344 i9 kJ 8 (Rt qv 3032662016 iR ah i9 kJ 0x8628a69269268a2 11) KI (all_first yX (Fn qv 3032662016 64596025344 i9 kJ 10) 32 KH KG))
lemma Ml:T ja cB 14 jy:=killP (H (G (H mf))) (Z (F (G (H mf))) yY)
lemma Mm:T ja ay 14 [63,pB,lG,q9,kf,jP,jx,jp,jj,jk]:=killP (I (G (H mf))) zr
lemma Mn:T ja an 14 [63,pB,kk,q9,kf,jP,jx,jp,jj,jk]:=killP (G (H (H mf))) Ab
lemma Mo:T ja aR 14 [63,lG,kk,q9,kf,jP,jx,jp,jj,jk]:=killP (H (H (H mf))) zt
lemma yZ:X jc ad 9:=O (F (H (H mf))) (E sD J) (by decide +kernel)
lemma Mp:T ja aw 14 k7:=N (I (H (H mf))) (E (Y 3966 tN) (E (Y 3966 th) (E (Y 3966 tT) (E (Y 3966 tU) (E (Y 3966 tQ) (E (Y 3966 tR) (E (Y 3966 vl) (E (Z (G (F (H mf))) yY) (E (Z (H (G (I lX))) wN) (E (Y 3966 r4) (E (Y 3966 yr) (E (Z (H (G (I lX))) Ao) (E (Z (H (G (I lX))) yG) (E (Z (H (G (I lX))) sK) (E (Z (H (G (I lX))) wy) (E (Z (H (G (I lX))) yZ) (E (Z (G (F (H mf))) yw) (E (Z (G (F (H mf))) AF) (E (Z (G (F (H mf))) AG) (E (Z (G (F (H mf))) Bv) (E (Z (H (G (I lX))) Aw) (E (Y 3966 rV) (E (Y 3966 rO) (E (Y 3966 pE) (E (Y 3966 rx) (E (Y 3966 tV) (E (Y 3966 sw) (E (Y 3966 qz) (E (Y 3966 ru) (E (Z (G (F (H mf))) yK) (E (Z (H (G (I lX))) A7) (E (Y 3966 vm) (E (Y 3966 tS) (E (Y 3966 rR) (E (Y 3966 tg) (E (Y 3966 tW) (E (Y 3966 rS) (E (Y 3966 qM) (E (Y 3966 tO) (E (Y 3966 sB) (E (Y 3966 sH) (E (Y 3966 vn) (E (Y 3966 vo) (E (Z (G (F (H mf))) Ar) (E A6 (E (Z (H (G (I lX))) sD) (E (Z (H (G (I lX))) ta) (E (Z (G (F (H mf))) ty) (E (Z (G (F (H mf))) xK) (E (Z (G (F (H mf))) xI) (E (Z (G (F (H mf))) ya) (E (Z (G (F (H mf))) yE) (E AP (E (Y 3966 tK) (E (Y 3966 tL) (E (Z (H (G (I lX))) xX) (E (Y 3966 rH) (E (Y 3966 pF) (E (Y 3966 qK) (E (Y 3966 rI) (E zD (E (Y 3966 rt) (E (Y 3966 rg) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Mq:T ja ah 14 [63,pB,lG,kk,q9,kf,jP,jx,jp,jj,jk]:=killP (H (F (H mf))) yY
lemma Mr:T ja aH 14 [63,pB,lG,kk,q9,jq,jx,jp,jj,jk]:=killP (F (F (H mf))) (Z (F (H (I lT))) wS)
lemma Mt:T ja cY 14 [63,pB,lG,kk,kf,jq,jx,jp,jj,jk]:=killP (I (F (H mf))) (Z (G (I (H mf))) vq)
lemma Mu:T ja aT 14 [63,pB,lG,q9,kf,jq,jx,jp,jj,jk]:=killP (H (I (H mf))) xt
lemma Bw:X qu ao 9:=U _ (F (I (H mf))) (Z (I (I (H mf))) yu)
lemma Bx:X 24702092759 ao 9:=U _ (G (G (F mf))) (Z (H (G (F ma))) wJ)
lemma By:X 46892321515 ao 9:=U _ (H (G (F mf))) (Z (H (F (I ma))) yG)
lemma Mv:T ja ap 14 ll:=N (F (G (F mf))) (E (Z (G (I (F l6))) wP) (E (Y 4027 tN) (E (Y 4027 th) (E (Y 4027 tT) (E (Y 4027 tU) (E (Y 4027 tQ) (E (Y 4027 tR) (E (Y 4027 vl) (E (Z (G (I (F l6))) vk) (E (Y 4027 r4) (E (Z (G (I (F l6))) wt) (E (Z (G (I (F l6))) wQ) (E (Z (G (I (F l6))) wz) (E (Z (G (I (F l6))) rs) (E (Z (G (I (F l6))) vd) (E (Z (G (I (F l6))) sG) (E (Z (H (I (F l6))) vb) (E (Z (H (I (F l6))) yj) (E (Z (H (I (F l6))) Bw) (E (Z (G (I (F l6))) rP) (E (Z (G (I (F l6))) rQ) (E (Z (H (I (F l6))) AA) (E (Z (H (I (F l6))) AH) (E xN (E (Z (H (I (F l6))) Bx) (E (Z (H (I (F l6))) By) (E (Z (H (I (F l6))) yx) (E (Y 4027 rV) (E (Y 4027 qQ) (E (Y 4027 rO) (E (Y 4027 pE) (E (Y 4027 rx) (E (Y 4027 tV) (E (Y 4027 sw) (E (Y 4027 qz) (E (Z (G (I (F l6))) wL) (E (Y 4027 vm) (E (Y 4027 tS) (E (Y 4027 rR) (E (Z (G (I (F l6))) wO) (E (Y 4027 tg) (E (Y 4027 tW) (E (Y 4027 rS) (E (Y 4027 qM) (E (Y 4027 tO) (E (Y 4027 sB) (E (Y 4027 sH) (E (Y 4027 vn) (E (Y 4027 vo) (E (Z (G (I (F l6))) re) (E (Z (H (I (F l6))) wk) (E (Z (G (I (F l6))) sE) (E xw (E xD (E (Y 4027 tK) (E (Y 4027 tL) (E (Z (G (I (F l6))) sq) (E (Y 4027 rH) (E (Y 4027 pF) (E (Z (G (I (F l6))) rG) (E (Z (G (I (F l6))) tv) (E (Z (G (I (F l6))) wr) (E (Y 4027 qK) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KL:X pC cK 10:=U _ (I (G (F mf))) (Z (G (F (G me))) yP)
lemma Mw:T ja cK 14 [63,lG,kk,q9,kf,jq,jx,jp,jj,jk]:=killP (G (H (F mf))) KL
lemma KM:X y6 aG 7:=U _ (H (H (F mf))) (Z (H (F (I md))) ym)
lemma KN:X uK aG 11:=O (F (H (F mf))) (E (Z (F (G (G l7))) sD) (E (Z (F (G (G l7))) ta) (E (Z (I (G (G l7))) Bx) (E (Y 4030 tf) (E (Z (F (G (G l7))) yi) (E KM J)))))) (by decide +kernel)
lemma Mx:T ja aG 14 [pB,lG,kk,q9,kf,jq,jx,jp,jj,jk]:=killP (I (H (F mf))) KN
lemma KO:X 52613550129 ao 6:=U _ (G (F (F mf))) (Z (H (H (I lW))) qC)
lemma My:T ja ao 14 kZ:=N (H (F (F mf))) (E wk (E vb (E yj (E KO (E Bw (E By J)))))) (by decide +kernel)
lemma Mz:T ja ai 14 [63,pB,lG,kk,q9,jP,jq,jx,jp,jj,jk]:=killP (F (F (F mf))) wS
lemma MA:T ja ar 14 [63,pB,lG,kk,kf,jP,jq,jx,jp,jj,jk]:=killP (I (F (F mf))) vq
lemma MB:T ja af 14 [63,pB,lG,q9,kf,jP,jq,jx,jp,jj,jk]:=killP (G (I (F mf))) yR
lemma MC:T ja ac 14 [63,pB,kk,q9,kf,jP,jq,jx,jp,jj,jk]:=killP (H (I (F mf))) wP
lemma MD:T ja ae 14 [63,lG,kk,q9,kf,jP,jq,jx,jp,jj,jk]:=killP (F (I (F mf))) vH
lemma ME:T ja ad 14 kP:=N (I (I (F mf))) (E (Y 4094 r4) (E sD (E ta (E sK (E wN (E AR (E yM (E u2 (E (Y 4094 sw) J))))))))) (by decide +kernel)
lemma KW:T jc aw 9 []:=rootFree_of_subRefuteFrom _ (Z (H (G (I lX))) yZ)
lemma Bz:X jc af 9:=O (G (G (I mf))) (E wC J) (by decide +kernel)
lemma KU:T jc ay 9 [63]:=rootFree_of_subRefuteFrom _ (Z (I (G (G lW))) Bz)
lemma KS:T jc aC 9 rA:=rootFree_of_subRefuteFrom _ (Z (F (H (G me))) wR)
lemma KQ:T jc an 9 nr:=rootFree_of_subRefuteFrom _ (Z (F (F (I lU))) rP)
lemma KP:X m7 ah 4:=U _ (H (G (I mf))) (Z (F (F (F l7))) wp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KR:T jc ah 9 jI:=N (F (G (I mf))) (E (Y 3967 ps) (E zO (E uV (E vB (E KP (E uW (E (Y 3967 sI) (E (Y 3967 qO) J)))))))) (by decide +kernel)
lemma KT:T jc ah 9 nr:=B lG (I (G (I mf))) KQ (rootFree_reqMono (G (H (I mf))) KR)
lemma KV:T jc ah 9 rA:=B kf (H (H (I mf))) KS (rootFree_reqMono (F (H (I mf))) KT)
lemma KX:T jc ah 9 [63]:=B kk (I (H (I mf))) KU (rootFree_reqMono (G (F (I mf))) KV)
lemma Lm:T jc ah 9 []:=B 63 (H (F (I mf))) KW KX
lemma KY:X qF ao 6:=U _ (F (F (I mf))) (Z (I (H (I lV))) vF)
lemma KZ:X jc ao 9:=O (I (F (I mf))) (E (Y 4031 qO) (E yd (E KY (E wk (E Ac J))))) (by decide +kernel)
abbrev y0:List St:=(Rq jc lz i3 INP_ALL km je oM 0x8a38648e49238e3863 9).flatMap (kidsL jc je oM 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K7:(Rq jc lz i3 INP_ALL km je oM 0x8a38648e49238e3863 9).all (fun s=>!isGoalW lz s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K6:(y0.take 29).all (Fn jc lz k9 je oM 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K5:(y0.drop 29).all (Fn jc lz k9 je oM 8)=true:=by decide +kernel
abbrev n5:List St:=(Rq ja mm i4 INP_ALL kN i8 i7 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14).flatMap (kidsL ja i8 i7 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LP:(Rq ja mm i4 INP_ALL kN i8 i7 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
abbrev vr:List St:=(n5.take 1).flatMap (kidsL ja i8 i7 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:(n5.take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:(vr.take 3).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:((vr.drop 3).take 5).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:(vr.drop 8).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LO:(n5.take 1).all (Fn ja mm lL i8 i7 13)=true:=(expandR ja mm lL i8 i7 10 (n5.take 1) Ls (all_first vr (Fn ja mm lL i8 i7 12) 3 Lr (all_next vr (Fn ja mm lL i8 i7 12) 3 5 Lq Lp)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LN:((n5.drop 1).take 5).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
abbrev y1:List St:=((n5.drop 6).take 1).flatMap (kidsL ja i8 i7 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:((n5.drop 6).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:(y1.take 10).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:(y1.drop 10).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LM:((n5.drop 6).take 1).all (Fn ja mm lL i8 i7 13)=true:=(expandR ja mm lL i8 i7 10 ((n5.drop 6).take 1) Lv (all_first y1 (Fn ja mm lL i8 i7 12) 10 Lu Lt))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LL:((n5.drop 7).take 1).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LK:((n5.drop 8).take 2).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LJ:((n5.drop 10).take 2).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
abbrev y2:List St:=((n5.drop 12).take 1).flatMap (kidsL ja i8 i7 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:((n5.drop 12).take 1).all (fun s=>!isGoalW mm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:(y2.take 12).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:(y2.drop 12).all (Fn ja mm lL i8 i7 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LI:((n5.drop 12).take 1).all (Fn ja mm lL i8 i7 13)=true:=(expandR ja mm lL i8 i7 10 ((n5.drop 12).take 1) Ly (all_first y2 (Fn ja mm lL i8 i7 12) 12 Lx Lw))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LH:((n5.drop 13).take 1).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LG:((n5.drop 14).take 4).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LF:((n5.drop 18).take 1).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LE:((n5.drop 19).take 1).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LD:((n5.drop 20).take 2).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LC:((n5.drop 22).take 2).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LB:((n5.drop 24).take 1).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LA:((n5.drop 25).take 9).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:(n5.drop 34).all (Fn ja mm lL i8 i7 13)=true:=by decide +kernel
abbrev MG:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qS:(((((((chkTr (unpackSw 0x8918508d24d504365b1c97cf36178d) qG m7 au b5)&&(chkTr (unpackSw 0x2cb7575dd4451518e31c76534d934104d7df6d63c4695383) 20406075411 oZ au eh))&&(eh.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x4dd5c555148b5237426ce6086a02c124d21f7c28c685278188580604e1440d000d1110923cf) y5 kD au aK))&&((((checkNodeS jc lz k9 je lR 545925412 9 i1)&&(chkTr (unpackSw 0x81b6830958d97411535df2c744d78161389a7021145a028840e8426d40e055a2483ce7d4654054) om oO ag bZ))&&(checkNodeS jc lz k9 je qA 0x249249248a38648e49238e3863 9 i2))&&(checkNodeS jc lz k9 je oM 0x8a38648e49238e3863 9 i3)))&&((((km.all (fun r=>[jx,63,lG,kk,kf,jP,jq,jj].contains r))&&(kV.all (fun r=>[kf,kk,jP,jq,jj].contains r)))&&(chkTr (unpackSw 0x4da5de55c49959d51b) 38168168675 mF INP_ALL bY))&&(checkNodeS ja mm lL i8 i7 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14 i4)))&&(((true&&true)&&true)&&true))=true:=by decide +kernel
lemma Lk:T jc ao 9 jl:=rootFree_of_subRefuteFrom _ KZ
lemma K0:X qG au 4:=U _ (G (G qS)) (Z (F (F (F l7))) wp)
lemma K1:X 20406075411 au 6:=U _ (H (G qS)) (Z (F (G qS)) A5)
lemma K2:X y5 au 6:=U _ (I (G qS)) (Z (H (H (I lW))) qC)
lemma K3:X jc au 9:=O (G (H qS)) (E wp (E K0 (E K1 (E K2 (E xB J))))) (by decide +kernel)
lemma Li:T jc au 9 jC:=rootFree_of_subRefuteFrom _ K3
lemma Lg:T jc af 9 jX:=rootFree_of_subRefuteFrom _ Bz
lemma Le:T jc ai 9 oi:=rootFree_of_subRefuteFrom _ wR
lemma Lc:T jc ac 9 kV:=rootFree_of_subRefuteFrom _ rP
lemma La:T jc ad 9 mM:=rootFree_of_subRefuteFrom _ yZ
lemma K4:X om ag 4:=U _ (H (H qS)) (Z (F (H (G l3))) xL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K8:T jc ag 9 kB:=N (F (H qS)) (E (Y 3839 qL) (E (Y 3839 rt) (E (Y 3839 sx) (E (Y 3839 qJ) (E (Y 3839 wK) (E (Y 3839 rk) (E (Y 3839 sF) (E (Y 3839 rB) (E (Y 3839 s7) (E (Y 3839 sI) (E (Y 3839 qD) (E (Y 3839 qO) (E vc (E v7 (E zI (E z9 (E K4 J))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K9:T jc INP_ALL 9 km:=N (I (H qS)) (E qL (E rt (E sx (E qJ (E wK (E rk (E sF (E rB (E s7 (E sI (E qD (E qO J)))))))))))) (expandR jc lz k9 je oM 6 (Rq jc lz i3 INP_ALL km je oM 0x8a38648e49238e3863 9) K7 (all_first y0 (Fn jc lz k9 je oM 8) 29 K6 K5))
lemma Lb:T jc INP_ALL 9 kB:=B jx (I (H (G l5))) K8 (rootFree_reqMono (G (F qS)) K9)
lemma Ld:T jc INP_ALL 9 mM:=B 63 (I (G (H l9))) La Lb
lemma Lf:T jc INP_ALL 9 kV:=B lG (G (H (H l9))) Lc Ld
lemma Lh:T jc INP_ALL 9 oi:=B kf (H (G (F l5))) Le (rootFree_reqMono (H (F qS)) Lf)
lemma Lj:T jc INP_ALL 9 jX:=B kk (I (G (F l5))) Lg Lh
lemma Ll:T jc INP_ALL 9 jC:=B jj (G (G (G l9))) Li (rootFree_reqMono (G (F (G mb))) Lj)
lemma Ln:T jc INP_ALL 9 jl:=B jP (G (F (H l9))) Lk Ll
lemma Lo:T jc INP_ALL 9 []:=B jq (G (H (F l5))) Lm Ln
lemma LQ:X jc INP_ALL 9:=subRefuteFrom_of_rootFree Lo
lemma LR:X 38168168675 INP_ALL 7:=U _ (F (F qS)) (Y 2283 qK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MF:T ja INP_ALL 14 kN:=N (I (F qS)) (E tQ (E tR (E th (E tT (E tU (E tN (E vl (E Bd (E r4 (E yr (E LQ (E qQ (E sB (E tV (E tS (E vm (E vn (E qM (E sH (E rx (E vo (E rV (E rO (E pE (E sw (E qz (E ru (E rR (E tg (E tW (E rS (E tO (E tK (E tL (E qK (E s6 (E uZ (E td (E rH (E LR (E tf (E rX (E rg (E rt (E pF (E Bu (E rI (E rZ (E va (E sT (E su (E w5 (E pb (E vh (E qE (E pJ (E xF (E pH (E s4 (E xG (E qD (E vu (E xj J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR ja mm lL i8 i7 11 (Rq ja mm i4 INP_ALL kN i8 i7 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14) LP (all_first n5 (Fn ja mm lL i8 i7 13) 1 LO (all_next n5 (Fn ja mm lL i8 i7 13) 1 5 LN (all_next n5 (Fn ja mm lL i8 i7 13) 6 1 LM (all_next n5 (Fn ja mm lL i8 i7 13) 7 1 LL (all_next n5 (Fn ja mm lL i8 i7 13) 8 2 LK (all_next n5 (Fn ja mm lL i8 i7 13) 10 2 LJ (all_next n5 (Fn ja mm lL i8 i7 13) 12 1 LI (all_next n5 (Fn ja mm lL i8 i7 13) 13 1 LH (all_next n5 (Fn ja mm lL i8 i7 13) 14 4 LG (all_next n5 (Fn ja mm lL i8 i7 13) 18 1 LF (all_next n5 (Fn ja mm lL i8 i7 13) 19 1 LE (all_next n5 (Fn ja mm lL i8 i7 13) 20 2 LD (all_next n5 (Fn ja mm lL i8 i7 13) 22 2 LC (all_next n5 (Fn ja mm lL i8 i7 13) 24 1 LB (all_next n5 (Fn ja mm lL i8 i7 13) 25 9 LA Lz))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MI:X 68719476735 INP_ALL 14:=coverTop (masks:=MG) (by decide +kernel) (E LS (E LT (E LU (E LV (E LW (E LX (E LY (E LZ (E L0 (E L1 (E L2 (E L3 (E L4 (E L5 (E L6 (E L7 (E L8 (E L9 (E Ma (E Mb (E Mc (E Md (E Me (E Mf (E Mg (E Mh (E Mi (E Mj (E Mk (E Ml (E Mm (E Mn (E Mo (E Mp (E Mq (E Mr (E Mt (E Mu (E Mv (E Mw (E Mx (E My (E Mz (E MA (E MB (E MC (E MD (E ME (E MF J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all MI

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4106408566 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (4106408566 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125295__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [15, 22]⟩, ⟨.and, [19, 22]⟩, ⟨.not, [23]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125295__k15_aux

open PEqualNP.Outside.V_meta_125295__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125295__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
