import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125476__k15_aux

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
def TARGET_FULL : ℕ := 17753865830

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
lemma hGOAL_eq : enc (allCells.map (fun p => (17753865830 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev f1:=715655808
abbrev f3:=64356335296
abbrev f4:=1056964608
abbrev f5:=732871360
abbrev f6:=0xfffffffffffffffffffffffff
abbrev f8:=62174760960
abbrev f9:=16515072
abbrev fL:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev fM:=0x7fffffffffffffff
abbrev fN:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fO:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fP:=66537902141
abbrev fQ:=68719476735
abbrev fR:=64440241980
abbrev fS:=0xffffffffffffffffffffffff
abbrev fT:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fU:=0x7ffffffffffffffffffffffff
abbrev fV:=63265312384
abbrev fW:=0xffffffffffffffff
abbrev fY:=34905131040
abbrev fZ:=0xfffffffffffffff
abbrev g0:=1090785345
abbrev g1:=45812812416
abbrev g2:=27924103194
abbrev g4:=511182750
abbrev g9:=0x6c65432428453c17641455e12e08e345f6604c97cb34772359b41961f48f6a1
abbrev gA:=443025024
abbrev gB:=0x6d80c655e25284c3e47531415d92cd8c745f6530414d91c77df34d71910159328d88741f61319f78d69520f80f
abbrev gC:=0x6d80cc55e2468643d27551495db2c38e144f6550494db1c37e134f71b1035952898a140f61500949b1837a130f
abbrev gD:=0x6d80c655e24c8643d26550434db1c97e134f71761b0034951897a130f695
abbrev gI:=4363141380
abbrev gK:=34359738367
abbrev gL:=65446874940
abbrev gM:=460175040
abbrev gN:=6125015
abbrev gR:=59978776000
abbrev gS:=65446874880
abbrev gT:=8726282760
abbrev gW:=66588250046
abbrev gX:=681576960
abbrev gY:=255652800
abbrev ga:=783813550
abbrev gc:=32723437470
abbrev gg:=17452565520
abbrev gi:=0x6d40d82558573d374e1525d32cf8d144d04e1db7dd35971910d59328388d4011a178d08f80f
abbrev gl:=28360312448
abbrev gn:=17720299556
abbrev gp:=48817602585
abbrev gq:=801045440
abbrev gu:=32220120990
abbrev gx:=511182720
abbrev gy:=67645734912
abbrev h5:=30072112896
abbrev h6:=0x6d00d08507521528d264e04e7ce71111189160d00d78d68f08f80f
abbrev h9:=0x6c4746642705601683
abbrev hC:=0x6c55432428463c17571435d52d48d545364b4c97c934759b89b41948f78f521
abbrev hH:=234881934
abbrev hI:=0x20820820820820820
abbrev hJ:=766958445
abbrev hO:=17183018532
abbrev hQ:=47257223448
abbrev hX:=392000983
abbrev hk:=25082033600
abbrev i1:=4032
abbrev i4:=766955565
abbrev i5:=0x20820820820820820820820820820820820820
abbrev i6:=0x279a69a69a69a59649249249248e38a28a28a1
abbrev i7:=0x6d40d82538573d574e1525d52cd8d144f04e1d97dd35b71b10f59528188f40300d78d30980f
abbrev i8:=0x6d10d054f25284e3cd74514d5c32cd8c244166304e4e11ce35f11159b29141948918d08f20f
abbrev i9:=0x6d40d85532558533d77425c12c38c14454d91db7d935d71910159f2a189341348d18f50f80f
abbrev iA:=0x6d10d054d25284e3cf75d1515d92dd8da45b66304e4df1e336170510f5812918a140360301b48718f7a130908950f
abbrev iB:=0x6c80c255a24e8543e07471415d92cd8d345f64b0454dd1d17d736372359129189160d48719f78d68950920f80f
abbrev iC:=17752800832
abbrev iD:=46603534464
abbrev iE:=0x6c80c255a24e8543e07471415d92cd8d345f64e4c81e07ce70d10158729f89941361f48d18d78d68950920f80f
abbrev iF:=0x820820820820820820820820820820820820820820820
abbrev iG:=0x6c55432428463c17635e12e045f64b4c934759b41948f
abbrev iH:=0x6de0d854624c8643d2054117013095
abbrev iI:=0xd955e25a85d3db1532d48d74550477cb34911f421303
abbrev iK:=0x6d80d42538573d575214e5d52cd8d144f64f04f4d51d97dd35b71b10f59528188f40360d00d78d30968380f
abbrev iL:=0x6d10d054d25284e3cf74514f5c12cf8c244366304e4df1ce36111159929141b61b00348718f7a130908950f
abbrev iP:=0x6d80c655e2528643cc7531415d92cd8df4476530414d91cd7df34771910159328789f40d61318d69520f
abbrev iR:=0x6e10db5432558493cf76015a5c22d48c844e66305d4c51d77cb35170912159b28389540f61f01f49f19f
abbrev iS:=0x6db0c95552438613cf14c65d04b4d71c57e3351007
abbrev iT:=0x6c454a74315b5c92d58e144f65b0434d51c97e134f70311b5892958a140f61b0034951897a130f683509
abbrev iV:=385971671
abbrev iW:=30072111132
abbrev iX:=17752395264
abbrev iY:=45512917120
abbrev iZ:=0x20820820820820820820
abbrev ik:=258048
abbrev im:=20719940800
abbrev io:=17753865830
abbrev ip:=50965610905
abbrev iq:=0x6d60d85552538573d47571645e12df8e34606550574db1d97dd35571311f58928788741961b01348f18d79b3156a109520f
abbrev it:=766958400
abbrev iw:=0x6d80de54625284c3e47531595c12cd8c745f6590414d31c77df34d71311958128d88741f60101319f78d69509520f80f
abbrev iz:=0x6c40c25412458433c67411545d32d78d54536424d91dd7db34170311b59f2a38a141561b0034871a178930950980f
abbrev j0:=55629843648
abbrev j1:=17719234560
abbrev j2:=0x820820820820820820820820820
abbrev j3:=54774205683
abbrev j4:=0x218628a49248a28a2
abbrev j7:=784001920
abbrev j8:=0x6e10c955524385b3cf76414c66304b4d71c57dd35161f007
abbrev j9:=15732540
abbrev jB:=2233928386592
abbrev jE:=44455526400
abbrev jF:=57811402805
abbrev jG:=573995584
abbrev jH:=227049856
abbrev jI:=55848209716
abbrev jK:=2080
abbrev jM:=8521760
abbrev jN:=0x6c474664305b4d51c97e134f71b1035952898a140f60301b4951897a130f
abbrev jP:=954204160
abbrev jQ:=545392672
abbrev jR:=572930624
abbrev jS:=159940736
abbrev jT:=9150170671482912
abbrev jU:=573573670
abbrev jV:=210239880
abbrev jX:=7866270
abbrev jY:=62292471424
abbrev jn:=0x6d90c155324785f3cd7591415d32c78df44d
abbrev jo:=0x6d90c155324785f3cd6590414d31c77df34d
abbrev jp:=0x6d40c255a24e8483e07531415d92cd8c745f1e07ce71910159329f88d40761369520f80f
abbrev jq:=0x6e40c655e2528583cc7585e46630454dd1d17d734b71f10159928d89340718d6a152120f
abbrev jr:=0x820820820820
abbrev js:=2181570690
abbrev jt:=17216570886
abbrev ju:=15506866584
abbrev jv:=0x6d80c655e24c8643d26550434db1c97e134f71b1035952898a140f61500349b1897a130f
abbrev jw:=24702186944
abbrev jz:=0x6c454a74315b5c92d58e144f6424c871b1035952898a140f60301b4891957a130f
abbrev k0:=15037104536
abbrev k3:=11537196
abbrev k4:=56922213696
abbrev k5:=17213453376
abbrev k6:=57797726261
abbrev k7:=57811619893
abbrev k8:=47256177452
abbrev k9:=17183018534
abbrev kA:=0x820820820820820820820
abbrev kB:=0x9659649248e38e38e28a1
abbrev kC:=749734700
abbrev kE:=0x20820820820820820820820820820820820820820
abbrev kF:=1048575
abbrev kP:=0x6d00d075215264e04e71111160d00d68f08f
abbrev kQ:=61083749888
abbrev kR:=35927616
abbrev kS:=62277029562
abbrev kT:=0x6d90c155324785f3cd
abbrev kU:=17215522304
abbrev kV:=11144790144
abbrev kW:=0x75a1425d42c88e044e
abbrev kX:=29451202560
abbrev kY:=25087968704
abbrev kZ:=17183016454
abbrev ka:=12061614
abbrev kc:=0x20820820820820820820820
abbrev kg:=45801802368
abbrev kh:=28353496704
abbrev kk:=53448478720
abbrev kl:=64440238140
abbrev km:=0x6c55432468423c174b5c98c84476634e135f59b41948f
abbrev kn:=0x6d80d72558543d315d2db8da4590631e135f28340118f
abbrev ko:=0x820820820820820
abbrev kp:=17750457408
abbrev kq:=42228318592
abbrev kr:=17719889444
abbrev ks:=47726985496
abbrev kv:=681574440
abbrev kw:=771754926
abbrev kx:=704645760
abbrev ky:=424247424
abbrev kz:=0x6c50dd56324b8573d17465e46424e060149f683521
abbrev l3:=540432960
abbrev l5:=226525440
abbrev l6:=251720655
abbrev l7:=357106065
abbrev l8:=528349120
abbrev lA:=133152
abbrev lB:=7868580224
abbrev lH:=0x6dd0c556324b8573d15e44e049f521
abbrev lJ:=11184768
abbrev lK:=7190208
abbrev lL:=10915881
abbrev lM:=36701702
abbrev lW:=721599168
abbrev lX:=698784320
abbrev la:=49405231512
abbrev lc:=16256958
abbrev ld:=59070221815
abbrev lf:=318846144
abbrev lg:=238551936
abbrev lh:=392000960
abbrev li:=3670926
abbrev lj:=1340486
abbrev lk:=4784529
abbrev ll:=187478016
abbrev lm:=7722845
abbrev ln:=474481048
abbrev lp:=238551950
abbrev lq:=783813504
abbrev lr:=749914880
abbrev lt:=630458725
abbrev lu:=540432996
abbrev lv:=226525449
abbrev mA:=56720621568
abbrev mB:=53448278016
abbrev mC:=56922210357
abbrev mD:=30072112924
abbrev mE:=23997186070
abbrev mF:=30064772892
abbrev mG:=23991508992
abbrev mH:=55834578228
abbrev mI:=17719889408
abbrev mJ:=47726985472
abbrev mK:=22548665685
abbrev mL:=23628177408
abbrev mM:=65514491965
abbrev mj:=54525955200
abbrev mk:=25776096768
abbrev ml:=55616683200
abbrev mm:=61083746304
abbrev mn:=20401173696
abbrev mo:=44722196480
abbrev mq:=53687299200
abbrev mr:=22554084672
abbrev ms:=65447116800
abbrev mt:=65446871100
abbrev mu:=56720834560
abbrev mv:=52626395185
abbrev mw:=56706990132
abbrev mx:=22548664341
abbrev my:=60144222264
abbrev mz:=56720621620
abbrev n0:=369100182
abbrev n1:=374867350
abbrev n2:=749734656
abbrev n3:=218661248
abbrev nR:=572525056
abbrev nS:=391906752
abbrev nT:=715653120
abbrev nU:=184595136
abbrev nV:=698781696
abbrev nW:=971476992
abbrev nX:=749731884
abbrev nY:=630607909
abbrev nZ:=540430372
abbrev nf:=1039650877
abbrev ng:=34894918
abbrev o0:=10488360
abbrev o1:=36991552
abbrev o2:=64440241920
abbrev o3:=0x820820820820820820
abbrev o5:=41449843072
abbrev o6:=25082033623
abbrev o7:=58902187392
abbrev oX:=52626395136
abbrev oY:=11534380
abbrev oZ:=49085337645
abbrev ol:=0x259649248e38e38a28a2
abbrev qk:=1039654781
abbrev ro:=1835463
abbrev rp:=6030807
abbrev rq:=6923904
abbrev rr:=3146508
abbrev rs:=6817434
abbrev rt:=7341852
abbrev ru:=5059795
abbrev rv:=0x9659248e38e38a1
abbrev rx:=3994575
abbrev sP:=474481024
abbrev sQ:=755161965
abbrev sR:=0x238e28a49218a2
abbrev sT:=647653760
abbrev sU:=0xffffffffffffff
abbrev sV:=391906775
abbrev a1:=inpA 4023
abbrev a2:=inpA 2714
abbrev a3:=inpA 1434
abbrev a4:=inpA 3823
abbrev a5:=inpA 3959
abbrev a6:=inpA 777
abbrev a7:=inpA 1667
abbrev a8:=inpA 3070
abbrev a9:=inpA 3837
abbrev aA:=inpA 3575
abbrev aB:=inpA 4027
abbrev aC:=inpA 2074
abbrev aD:=inpA 3831
abbrev aE:=inpA 3567
abbrev aF:=inpA 3935
abbrev aG:=inpA 3963
abbrev aH:=inpA 403
abbrev aI:=inpA 2031
abbrev aJ:=inpA 2015
abbrev aK:=inpA 3965
abbrev aL:=inpA 1690
abbrev aM:=inpA 3039
abbrev aN:=inpA 3951
abbrev aO:=inpA 1545
abbrev aP:=inpA 1818
abbrev aQ:=inpA 3063
abbrev aR:=inpA 4030
abbrev aS:=inpA 802
abbrev aT:=inpA 3551
abbrev aU:=inpA 2039
abbrev aV:=inpA 3579
abbrev aW:=inpA 3067
abbrev aX:=inpA 1594
abbrev aY:=inpA 4029
abbrev aZ:=inpA 3096
abbrev ac:=inpA 3583
abbrev ad:=inpA 2047
abbrev ae:=inpA 3967
abbrev af:=inpA 4093
abbrev ag:=inpA 3839
abbrev ah:=inpA 4091
abbrev ai:=inpA 3581
abbrev aj:=inpA 4094
abbrev ak:=inpA 2043
abbrev al:=inpA 4079
abbrev an:=inpA 2045
abbrev ao:=inpA 4087
abbrev ap:=inpA 3071
abbrev aq:=inpA 4031
abbrev ar:=inpA 2046
abbrev au:=inpA 2202
abbrev aw:=inpA 4063
abbrev ax:=inpA 3838
abbrev ay:=inpA 3582
abbrev az:=inpA 3835
abbrev b2:=inpA 3999
abbrev b3:=[(iV,11)]
abbrev b4:=[(rp,9)]
abbrev b5:=inpA 3640
abbrev b6:=inpA 855
abbrev b7:=[(lW,7),(lX,7),(f1,7),(lJ,7),(nU,6),(ll,6),(nV,6),(596379840,6),(nT,5),(gX,5),(kx,5),(184550080,4),(187432960,4)]
abbrev b8:=[(kQ,9)]
abbrev b9:=[(kh,7),(gA,7)]
abbrev bA:=inpA 3807
abbrev bB:=inpA 2585
abbrev bC:=inpA 1374
abbrev bD:=inpA 2738
abbrev bE:=inpA 3754
abbrev bF:=inpA 643
abbrev bG:=inpA 1423
abbrev bH:=inpA 2270
abbrev bI:=[(gA,6),(nU,6),(ll,6),(lf,6),(184550080,4),(436209280,4),(187432960,4),(rq,6),(323749056,6),(lK,7),(460173312,7)]
abbrev bJ:=[(mm,8)]
abbrev bK:=inpA 3258
abbrev bL:=inpA 1807
abbrev bM:=inpA 923
abbrev bN:=inpA 2715
abbrev bO:=inpA 2843
abbrev bP:=inpA 931
abbrev bQ:=inpA 1369
abbrev bR:=inpA 462
abbrev bS:=inpA 2774
abbrev bT:=[(kk,9)]
abbrev bU:=[(lX,8),(lW,7),(nV,7),(f1,6),(nU,6),(ll,6),(596379840,6),(lJ,6),(gX,5),(10652160,5),(562434048,5),(nT,4),(184550080,4),(187432960,4)]
abbrev bV:=inpA 3770
abbrev bW:=[(nf,11)]
abbrev bX:=[(kl,9)]
abbrev bY:=[(f5,10)]
abbrev bZ:=[(i4,10),(it,9),(sQ,9),(lr,9),(kC,9),(lt,9),(lX,8),(nY,8),(630610240,7),(755161920,7),(nV,7),(n2,7),(nX,7),(lL,7),(630458688,7),(749912064,6),(k3,6),(738200364,5),(218157888,5),(gX,5),(o0,5),(10652160,5),(562434048,5),(9439524,5),(kv,4)]
abbrev bd:=inpA 3966
abbrev bf:=inpA 915
abbrev bg:=inpA 2194
abbrev bh:=inpA 795
abbrev bi:=inpA 2746
abbrev bj:=inpA 4015
abbrev bk:=inpA 2234
abbrev bl:=inpA 3055
abbrev bn:=inpA 1270
abbrev bo:=inpA 1291
abbrev bp:=inpA 3242
abbrev bq:=inpA 3708
abbrev br:=inpA 3069
abbrev bs:=inpA 2691
abbrev bt:=inpA 1464
abbrev bu:=inpA 3337
abbrev bv:=inpA 3362
abbrev bw:=inpA 1359
abbrev bx:=inpA 2443
abbrev bz:=inpA 734
abbrev c0:=[(lX,7),(26850203200,7),(53435636800,7),(53448281152,8),(kQ,8),(971480640,9)]
abbrev c1:=[(ml,10),(62174764608,11)]
abbrev c2:=[(lJ,8)]
abbrev c3:=[(f1,8)]
abbrev c4:=[(f1,7),(nT,5),(nU,6),(ll,7),(nV,6),(lJ,7)]
abbrev c5:=[(rq,6)]
abbrev c6:=[(f1,7)]
abbrev c7:=[(f5,10),(gM,9),(nW,8),(lW,7),(lX,7),(lK,7),(460173312,7),(ll,7),(f1,6),(lf,6),(gA,6),(nU,6),(nV,6),(596379840,6),(lJ,6),(rq,6),(323749056,6),(nT,4),(184550080,4),(436209280,4),(187432960,4)]
abbrev c8:=[(1005567680,11)]
abbrev c9:=[(fV,10),(20724843712,9)]
abbrev cA:=inpA 3715
abbrev cB:=inpA 3499
abbrev cC:=inpA 1626
abbrev cD:=inpA 490
abbrev cE:=inpA 1630
abbrev cF:=inpA 1501
abbrev cG:=inpA 861
abbrev cH:=inpA 3421
abbrev cI:=[(gX,5)]
abbrev cJ:=[(102260736,5)]
abbrev cK:=[(234881920,5)]
abbrev cL:=[(gA,7),(369100160,5),(lg,8)]
abbrev cM:=[(gA,7),(369100160,5),(lg,7)]
abbrev cN:=[(102260736,5),(lf,7),(5858688,6),(119304640,8),(nS,9)]
abbrev cO:=[(f1,6),(kg,5)]
abbrev cP:=[(gl,9),(g1,7),(mj,7),(f1,6),(gA,6),(kh,6),(kg,5),(27924104832,5),(gX,5),(43631247360,5),(nT,4),(436209280,4),(54525952000,4)]
abbrev cQ:=[(nT,4),(54525952000,4),(43631247360,5),(mj,7),(gl,9),(f1,6)]
abbrev cR:=[(28998219456,10),(jY,10)]
abbrev cS:=[(738200364,5)]
abbrev cT:=[(6124992,7),(87381,7),(ro,7),(5858688,6),(1311045,5)]
abbrev cU:=[(5768576,5),(li,7)]
abbrev cV:=[(mk,5)]
abbrev cW:=[(ro,8)]
abbrev cX:=[(6124992,7),(1311045,5),(ro,7)]
abbrev cY:=[(nU,6)]
abbrev cZ:=[(738200364,5),(755161920,7)]
abbrev ca:=[(gA,7),(kh,7),(27924104832,5),(436209280,4)]
abbrev cb:=[(gl,9)]
abbrev cc:=inpA 606
abbrev cd:=[(i4,10)]
abbrev ce:=inpA 893
abbrev cf:=[(jX,9)]
abbrev cg:=inpA 1435
abbrev ch:=inpA 1451
abbrev ci:=[(lp,9)]
abbrev cj:=[(lq,9)]
abbrev ck:=inpA 2563
abbrev cl:=[(ru,9)]
abbrev cm:=inpA 862
abbrev cn:=inpA 3618
abbrev co:=[(lX,7),(630610240,7),(nV,6),(749912064,6),(n2,6),(218157888,5)]
abbrev cp:=inpA 851
abbrev cq:=inpA 3882
abbrev cr:=inpA 3371
abbrev cs:=inpA 3883
abbrev ct:=[(238609280,8),(234939264,7),(nU,6),(ll,6),(lg,6),(119275968,6),(218157888,5),(234881920,5),(184550080,4),(187432960,4)]
abbrev cu:=inpA 478
abbrev cv:=inpA 1758
abbrev cw:=inpA 2421
abbrev cx:=inpA 2571
abbrev cy:=inpA 1803
abbrev cz:=[(fR,11)]
abbrev d0:=[(gu,10),(g4,10)]
abbrev d1:=[(mE,9),(n1,9)]
abbrev d2:=[(gx,9),(238551054,7),(rs,7),(n0,6)]
abbrev d3:=[(gl,9),(g4,10)]
abbrev d4:=[(g4,10),(gu,10)]
abbrev d5:=[(mE,9)]
abbrev d6:=[(n1,9)]
abbrev d7:=[(27924104858,9)]
abbrev d8:=[(n0,6),(jX,8),(mD,8),(32723435550,9),(gA,6),(27917289114,6),(rt,6),(lg,6),(iW,6),(hH,6),(mF,6),(lp,8),(32723437440,9)]
abbrev d9:=[(n2,7),(nX,7),(k3,6),(738200364,5),(gX,5),(o0,5),(9439524,5),(kv,4)]
abbrev dA:=[(f8,10)]
abbrev dB:=[(nX,7),(nV,7),(lL,7),(nY,8),(749912064,6)]
abbrev dC:=[(60144451584,8)]
abbrev dD:=[(1311045,5),(87381,7)]
abbrev dE:=[(1311045,5)]
abbrev dF:=[(f8,9),(61218459705,9),(ms,9),(i4,9),(mt,9),(jF,9),(kk,8),(mu,8),(mv,8),(1022607360,7),(nW,7),(mo,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(nV,6),(749912064,6),(53435633664,6),(oX,6),(iW,6),(nX,6),(56707203072,6),(mw,6),(mx,6),(lL,6),(52613550129,6),(22554083349,6),(30072225792,6),(kv,4)]
abbrev dG:=[(52626194481,8)]
abbrev dH:=[(mt,10)]
abbrev dI:=[(my,8)]
abbrev dJ:=[(f8,9),(61218459705,9),(ms,9),(mt,9),(jF,9),(mz,8),(1022607360,7),(nW,7),(mo,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(nV,6),(749912064,6),(53435633664,6),(oX,6),(iW,6),(nX,6),(56707203072,6),(mw,6),(mx,6),(lL,6),(52613550129,6),(22554083349,6),(30072225792,6),(oY,5),(42960158760,5),(9699365,5),(kv,4)]
abbrev dK:=[(mA,8)]
abbrev dL:=[(mB,8)]
abbrev dM:=[(f8,9),(61218459705,9),(ms,9),(mt,9),(jF,9),(1022607360,7),(nW,7),(mo,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(nV,6),(749912064,6),(53435633664,6),(oX,6),(iW,6),(nX,6),(56707203072,6),(mw,6),(mx,6),(lL,6),(52613550129,6),(22554083349,6),(30072225792,6),(43631247360,5),(kv,4)]
abbrev dN:=[(i4,10),(mo,8),(nY,8),(40358903845,8),(47994372140,7),(nV,7),(nX,7),(lL,7),(749912064,6),(562434048,5),(kv,4)]
abbrev dO:=[(kl,9),(mv,9)]
abbrev dP:=[(f8,9),(61218459705,9),(ms,9),(i4,9),(mt,9),(jF,9),(kl,8),(mC,8),(1022607360,7),(nW,7),(mo,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(nV,6),(749912064,6),(53435633664,6),(oX,6),(iW,6),(nX,6),(56707203072,6),(mw,6),(mx,6),(lL,6),(52613550129,6),(22554083349,6),(30072225792,6),(613416996,5),(kv,4)]
abbrev dQ:=[(oZ,11)]
abbrev dR:=[(f8,9),(61218459705,9),(ms,9),(mt,9),(jF,9),(1022607360,7),(nW,7),(mo,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(nV,6),(749912064,6),(53435633664,6),(oX,6),(iW,6),(nX,6),(56707203072,6),(mw,6),(mx,6),(lL,6),(52613550129,6),(22554083349,6),(30072225792,6),(kv,4)]
abbrev dS:=[(li,8)]
abbrev dT:=[(gx,9)]
abbrev dU:=inpA 3180
abbrev dV:=[(hH,7),(gx,8),(234881920,5),(gA,6),(rr,5),(6815770,5),(li,7),(rs,6),(rt,7)]
abbrev dW:=[(jX,8),(gx,8),(lp,8),(li,7),(hH,7),(gA,6),(lg,6),(rs,6),(rt,6),(n0,6),(rr,5),(3670030,5),(234881920,5),(6815770,5),(436209280,4)]
abbrev dX:=[(mD,9)]
abbrev dY:=[(li,7),(rr,5),(6815770,5),(mk,5),(27924103168,5),(27917289114,6),(mD,8),(3670030,5),(rs,6),(27924104858,9)]
abbrev dZ:=[(li,7),(rr,5),(6815770,5),(mk,5),(27924103168,5),(27917289114,6),(mD,8),(3670030,5),(rs,6)]
abbrev da:=[(mk,5),(gX,5)]
abbrev db:=[(27917289114,6),(51539610672,5)]
abbrev dc:=[(988286592,9)]
abbrev dd:=[(g1,8),(f1,7),(gA,6),(kh,6),(mj,6),(kg,5),(27924104832,5),(nT,5),(gX,5),(kx,5),(jP,5),(mk,5),(27924103168,5),(436209280,4),(54525952000,4)]
abbrev de:=[(j0,10)]
abbrev df:=[(gA,7),(kh,8),(27924104832,5),(436209280,4)]
abbrev dg:=[(mn,6),(lf,6),(20719939584,6)]
abbrev dh:=[(gA,6),(436209280,4),(234881920,5),(lg,6)]
abbrev di:=[(kk,8)]
abbrev dj:=[(kk,9),(nW,7),(mo,7),(nV,6),(53435633664,6),(oX,6)]
abbrev dk:=[(nW,7),(43631247360,5),(53435633664,6)]
abbrev dl:=[(nW,8),(mo,7),(nV,6),(53435633664,6),(oX,6)]
abbrev dm:=[(53435633664,6),(nV,6),(nW,7),(oX,6)]
abbrev dn:=[(nV,7),(10652160,5),(gX,5)]
abbrev dp:=[(gA,6),(f1,6),(g1,8),(nT,4),(54525952000,4),(mj,6),(kh,6),(27924104832,5)]
abbrev dq:=[(gA,6),(f1,6),(g1,7),(nT,4),(54525952000,4),(mj,6),(kh,6),(27924104832,5),(gX,5)]
abbrev dr:=[(gA,6),(f1,6),(g1,7),(nT,4),(54525952000,4),(mj,6),(kh,6),(27924104832,5),(mk,5)]
abbrev ds:=[(gA,6),(f1,6),(g1,7),(nT,4),(54525952000,4),(mj,6),(kh,6),(27924104832,5)]
abbrev dt:=[(g1,7),(im,8),(f8,9),(gM,9),(f5,10),(fV,9),(lW,7),(53435633664,6),(596379840,6),(mq,6),(lJ,6),(f1,6),(lX,7),(mo,8),(11998638080,7),(kX,9),(j0,9),(jY,9)]
abbrev du:=[(lW,7),(lX,7),(f1,6),(nU,6),(ll,6),(nV,6),(596379840,6),(lJ,6),(nT,4),(184550080,4),(187432960,4)]
abbrev dv:=[(g1,7),(im,8),(f8,9),(gM,9),(f5,9),(fV,10),(lW,7),(53435633664,6),(596379840,6),(mq,6),(lJ,6),(f1,6),(lX,7),(mo,7),(11998638080,7),(kX,9),(j0,9),(jY,9)]
abbrev dw:=[(g1,7),(im,8),(f8,9),(gM,9),(f5,9),(fV,9),(lW,7),(53435633664,6),(596379840,6),(mq,6),(lJ,6),(f1,6),(lX,7),(mo,7),(11998638080,7),(kX,9),(j0,9),(jY,9),(kk,9)]
abbrev dx:=[(g1,7),(im,8),(f8,9),(gM,9),(f5,9),(fV,9),(lW,7),(53435633664,6),(596379840,6),(mq,6),(lJ,6),(f1,6),(lX,7),(mo,7),(11998638080,7),(kX,9),(j0,9),(jY,9)]
abbrev dy:=[(nS,8),(119275968,6),(323749056,6),(mr,7)]
abbrev dz:=[(ms,10)]
abbrev e0:=[(mw,6),(886050048,6),(n2,6),(fR,10),(mt,9),(gS,9),(43631247360,5)]
abbrev e1:=[(mw,6),(886050048,6),(n2,6),(fR,10),(mt,9),(gS,9)]
abbrev e2:=inpA 3899
abbrev e3:=[(886050048,6),(477218560,7),(1022607360,7),(nW,7),(it,9)]
abbrev e4:=[(lg,6),(187432960,4),(ll,7),(238608384,7)]
abbrev e5:=[(sT,9)]
abbrev e6:=inpA 2782
abbrev e7:=inpA 3449
abbrev e8:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(gc,11),(gq,11),(gR,11),(gL,11),(57811406197,11),(1039654720,10),(g4,10),(gY,10),(gu,10),(28998219456,10),(jY,10),(ga,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(56908537205,10),(ms,10),(rx,10),(o5,10),(f5,9),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(j0,9),(kX,9),(32723437440,9),(i4,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(j9,9),(920128896,9),(56707206400,9),(56720624896,9),(12249984,9),(sT,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(kk,8),(mD,8),(lp,8),(jI,8),(lq,8),(kl,8),(mu,8),(mv,8),(mC,8),(lW,7)]
abbrev e9:=[(lK,9)]
abbrev eA:=[(lf,7),(20719939584,6),(mG,6),(mn,6)]
abbrev eB:=[(lf,8)]
abbrev eC:=[(20719862976,8)]
abbrev eD:=[(im,8),(lf,7),(mn,6),(20719939584,6),(mG,6),(369100160,5)]
abbrev eE:=[(hk,10)]
abbrev eF:=[(22548665664,8)]
abbrev eG:=[(117469639,7),(nU,7),(hH,6),(218157888,5),(184550080,4)]
abbrev eH:=[(58888252800,10)]
abbrev eI:=inpA 1742
abbrev eJ:=[(im,8),(906194304,7),(mq,7),(mn,6),(lf,6),(20719939584,6),(53435633664,6),(mj,6),(mG,6),(56707203072,6),(54525952000,4)]
abbrev eK:=[(j9,9),(mD,8),(jI,8),(kl,8),(k3,6),(iW,6),(rt,6),(mF,6),(55848209664,6),(47256177408,5),(47244643116,5),(rr,5)]
abbrev eL:=[(fR,10),(56720624896,9)]
abbrev eM:=[(kl,9),(mD,8),(jI,8),(k3,6),(iW,6),(rt,6),(mF,6),(55848209664,6),(47256177408,5),(47244643116,5),(mk,5)]
abbrev eN:=[(fR,10),(mz,9)]
abbrev eO:=[(j9,9)]
abbrev eP:=[(mH,8)]
abbrev eQ:=[(64424513340,9)]
abbrev eR:=[(iW,6),(3380,5),(oY,5),(42960158760,5),(mH,7),(mF,7),(my,8),(rr,5),(o0,5),(2860,5)]
abbrev eS:=[(iW,6),(3380,5),(oY,5),(42960158760,5),(mH,7),(mF,7),(j9,9),(rr,5)]
abbrev eT:=[(iW,6),(3380,5),(oY,5),(42960158760,5),(mH,7),(mF,7)]
abbrev eU:=[(rr,5),(oY,5),(mk,5),(o0,5),(iW,6),(mD,8)]
abbrev eV:=[(fR,10),(kC,9)]
abbrev eW:=[(mk,5),(jP,5),(gX,5),(47256177408,5)]
abbrev eX:=[(fR,10),(gS,10)]
abbrev eY:=[(iW,6),(mD,8),(k3,6),(rt,6),(mF,6),(47256177408,5),(47244643116,5),(55848209664,6),(jI,8),(rr,5),(mk,5),(oY,5),(o0,5)]
abbrev eZ:=[(iW,6),(mD,8),(k3,6),(rt,6),(mF,6),(47256177408,5),(47244643116,5),(55848209664,6),(jI,8)]
abbrev ea:=[(kC,9)]
abbrev eb:=[(gY,10),(j7,10)]
abbrev ec:=[(51539610672,5),(55848209664,6)]
abbrev ed:=[(rr,5)]
abbrev ee:=[(rr,5),(2860,5),(o0,5),(rt,7),(k3,8)]
abbrev ef:=[(lp,8),(n2,6),(lg,6),(613416996,5),(rr,5),(647498112,7),(ka,9)]
abbrev eg:=[(lp,8),(n2,6),(lg,6),(613416996,5),(rr,5),(647498112,7)]
abbrev eh:=[(5506368,5)]
abbrev ei:=[(lg,7),(119304640,8),(238609280,8),(ll,7),(nU,7),(184550080,4)]
abbrev ej:=[(55848209664,6),(47256177408,5)]
abbrev ek:=[(5858688,6),(4981971,7),(79059,7)]
abbrev el:=[(j7,10),(gY,10)]
abbrev em:=[(li,7),(rr,5),(3670030,5),(2860,5),(oY,5),(o0,5),(11012778,7)]
abbrev en:=[(f5,10),(lr,9)]
abbrev eo:=[(lg,8)]
abbrev ep:=[(ka,8),(lp,8),(lq,8),(lg,7),(238551054,7),(f1,6),(n2,6),(k3,6),(hH,6),(nX,6),(kv,4),(nT,4)]
abbrev er:=[(j7,10),(f5,10)]
abbrev es:=[(j7,10)]
abbrev et:=[(gY,10)]
abbrev eu:=[(nV,6),(lX,7),(749912064,6),(n2,6),(630610240,7),(218157888,5),(lr,9)]
abbrev ev:=[(nV,6),(lX,7),(749912064,6),(n2,6),(630610240,7),(218157888,5)]
abbrev ew:=[(f5,9),(it,9),(238609280,8),(664537536,8),(lq,8),(lW,7),(lX,7),(630610240,7),(f1,6),(nU,6),(ll,6),(nV,6),(596379840,6),(lJ,6),(749912064,6),(n2,6),(lg,6),(119275968,6),(218157888,5),(nT,4),(184550080,4),(187432960,4)]
abbrev ex:=[(56707206400,9)]
abbrev ey:=[(im,9)]
abbrev ez:=[(im,8),(lf,7),(mG,7),(mn,6),(20719939584,6),(369100160,5)]
abbrev f0:=[f9,i1,gy]
abbrev f2:=[f9,i1,ik]
abbrev f7:=[gg,g0,gI]
abbrev fA:=[(n1,9),(gN,10),(lh,10),(12483,5),(87381,7),(n0,7),(79059,7),(iV,10)]
abbrev fB:=[(qk,13),(f3,12),(63366479611,12),(fP,12),(33814343711,12),(hX,12),(hJ,12),(62174764608,11),(gc,11),(gq,11),(nf,11),(oZ,11),(gL,11),(57811406197,11),(1039654720,10),(f5,10),(gN,10),(gY,10),(lh,10),(ml,10),(ga,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(i4,10),(iV,10),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(jY,9),(sQ,9),(971480640,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(lr,9),(n1,9),(kC,9),(j9,9),(lt,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(lX,8),(mD,8),(kQ,8),(53448281152,8),(mo,8),(lp,8)]
abbrev fC:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(hX,12),(gW,12),(62174764608,11),(gc,11),(gq,11),(gL,11),(57811406197,11),(fR,11),(1039654720,10),(f5,10),(fV,10),(g4,10),(gN,10),(gY,10),(lh,10),(gu,10),(ml,10),(j7,10),(64440487680,10),(56922213749,10),(iV,10),(62292233914,10),(gS,10),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(jY,9),(971480640,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(ka,9),(mD,9),(kQ,9),(n1,9),(j9,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(g1,8),(gx,8),(53448281152,8),(lp,8),(jI,8),(lq,8),(k3,8),(lW,7),(lX,7)]
abbrev fD:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(gq,11),(1005567680,11),(gc,11),(nf,11),(gL,11),(57811406197,11),(1039654720,10),(fR,10),(rx,10),(i4,10),(f5,10),(64440487680,10),(56922213749,10),(gS,10),(fV,9),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(jY,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(lt,9),(lr,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(nW,8),(mD,8),(lp,8),(jI,8),(lq,8),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7),(1022607360,7),(630610240,7),(mo,7),(11998638080,7),(906194304,7),(nY,7),(47994372140,7),(119275527,7),(238608384,7),(nX,6)]
abbrev fE:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(gc,11),(gq,11),(gL,11),(57811406197,11),(1039654720,10),(g4,10),(gu,10),(ga,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(56908537205,10),(mt,10),(rx,10),(54761045235,10),(f5,9),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(jY,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(i4,9),(jF,9),(25087967255,9),(gS,9),(ka,9),(27924104858,9),(j9,9),(920128896,9),(56720624896,9),(10226151,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(mD,8),(lp,8),(jI,8),(lq,8),(kl,8),(mz,8),(mC,8),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7)]
abbrev fF:=[(qk,13),(f3,12),(63366479611,12),(fP,12),(33814343711,12),(hJ,12),(gc,11),(gq,11),(nf,11),(oZ,11),(gL,11),(57811406197,11),(1039654720,10),(f5,10),(ga,10),(fR,10),(64440487680,10),(56922213749,10),(i4,10),(54761045235,10),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(jY,9),(sQ,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(lr,9),(27924104858,9),(kC,9),(64424513340,9),(lt,9),(10226151,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(lX,8),(mD,8),(mo,8),(lp,8),(jI,8),(lq,8),(nY,8),(mz,8),(40358903845,8),(lW,7),(lK,7),(g1,7),(460173312,7)]
abbrev fG:=[(33814343711,12),(l6,9),(27924104858,9),(fR,10),(ga,10),(10226151,9),(54761045235,10)]
abbrev fH:=inpA 3661
abbrev fI:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(gc,11),(gq,11),(gL,11),(57811406197,11),(1039654720,10),(f5,10),(fV,10),(ml,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(664537575,10),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(jY,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(gx,9),(gl,9),(20724843712,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(mD,8),(lp,8),(jI,8),(lq,8),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7),(1022607360,7),(nW,7),(630610240,7),(mo,7),(11998638080,7),(906194304,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(352408917,7)]
abbrev fJ:=[(f3,12),(63366479611,12),(fP,12),(33814343711,12),(gc,11),(gq,11),(gL,11),(57811406197,11),(1039654720,10),(g4,10),(gu,10),(ga,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(56908537205,10),(rx,10),(f5,9),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(jY,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(i4,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(j9,9),(920128896,9),(56720624896,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(mD,8),(lp,8),(jI,8),(lq,8),(kl,8),(mC,8),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7),(1022607360,7),(nW,7),(630610240,7),(mo,7),(11998638080,7)]
abbrev fK:=[(63366479611,12),(fP,12),(33814343711,12),(f3,12),(gc,11),(gq,11),(gL,11),(57811406197,11),(1039654720,10),(64440487680,10),(56922213749,10),(fR,10),(11451115,9),(58888031670,9),(l6,9),(61218459705,9),(32723435550,9),(25087967255,9),(fV,9),(mt,9),(f5,9),(gM,9),(it,9),(f8,9),(jY,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(jF,9),(gS,9),(238609280,8),(mK,8),(jX,8),(664537536,8),(im,8),(lq,8),(mD,8),(lp,8),(jI,8),(nW,7),(906194304,7),(352408917,7),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7),(1022607360,7),(630610240,7),(mo,7),(11998638080,7),(nY,7),(47994372140,7),(903086133,7),(15175737,7),(20719939584,6),(k3,6),(hH,6),(f1,6),(mn,6),(lf,6)]
abbrev fX:=[f4,f9,i1,ik]
abbrev fa:=[(20719939584,6),(im,9),(mx,6),(mK,9),(7633662407,10),(iV,10)]
abbrev fb:=[(22548665664,8),(mn,8),(mL,7),(5858688,6)]
abbrev fc:=[(nU,7),(ll,7),(rq,8),(323826880,9)]
abbrev fd:=[(nY,8),(lL,8),(630456357,8),(nV,7),(nX,7),(749912064,6),(562434048,5),(kv,4)]
abbrev fe:=[(i4,11)]
abbrev ff:=[(i4,10),(it,9),(sQ,9),(lr,9),(kC,9),(lt,9),(lX,8),(nY,8),(630610240,7),(755161920,7),(nV,7),(n2,7),(nX,7),(lL,7),(630458688,7),(749912064,6),(k3,6),(738200364,5),(218157888,5),(gX,5),(oY,5),(o0,5),(10652160,5),(562434048,5),(9439524,5),(9699365,5),(kv,4)]
abbrev fg:=[(n2,7),(nV,7),(755161920,7),(562434048,5),(gX,5),(630458688,7),(lr,9),(749912064,6)]
abbrev fh:=[(it,11)]
abbrev fj:=[(hJ,12)]
abbrev fk:=[(qk,13),(f3,12),(63366479611,12),(fP,12),(33814343711,12),(hJ,12),(gc,11),(gq,11),(gR,11),(nf,11),(oZ,11),(gL,11),(57811406197,11),(1039654720,10),(f5,10),(gY,10),(28998219456,10),(jY,10),(ga,10),(j7,10),(fR,10),(64440487680,10),(56922213749,10),(58888252800,10),(i4,10),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(sQ,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(lr,9),(kC,9),(lt,9),(12249984,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(lX,8),(kk,8),(mD,8),(mo,8),(lp,8),(jI,8),(lq,8),(nY,8),(mu,8),(mv,8),(40358903845,8)]
abbrev fl:=[(52626194481,8),(20406075411,8),(9177315,8)]
abbrev fm:=[(33814343711,12),(f3,12),(63366479611,12),(fP,12),(gR,11),(gc,11),(gq,11),(gL,11),(57811406197,11),(1039654720,10),(64440487680,10),(28998219456,10),(gY,10),(jY,10),(j7,10),(fR,10),(56922213749,10),(f5,9),(11451115,9),(gM,9),(58888031670,9),(l6,9),(it,9),(f8,9),(61218459705,9),(32723435550,9),(fV,9),(j0,9),(kX,9),(32723437440,9),(ms,9),(i4,9),(mt,9),(jF,9),(25087967255,9),(gS,9),(12249984,9),(im,8),(238609280,8),(mK,8),(jX,8),(664537536,8),(kk,8),(mD,8),(lp,8),(jI,8),(lq,8),(mu,8),(mv,8),(117469639,7),(lW,7),(lX,7),(lK,7),(g1,7),(460173312,7),(477218560,7),(1022607360,7),(nW,7),(630610240,7),(mo,7),(11998638080,7),(906194304,7),(mq,7)]
abbrev fn:=[(mw,7),(mx,7),(56707203072,6),(52613550129,6),(53435633664,6)]
abbrev fo:=[(mv,9),(55848419328,7),(mC,9),(kk,9),(mu,9),(k6,10),(mx,6)]
abbrev fp:=[(jI,9),(51539610672,5),(55848209664,6),(my,8),(k8,8),(47244643116,5)]
abbrev fq:=[(mD,9),(j9,9),(jI,8),(k3,8),(rt,7),(iW,6),(mF,6),(55848209664,6),(47256177408,5),(47244643116,5),(rr,5),(2860,5),(oY,5),(o0,5),(mk,5)]
abbrev fr:=[(k3,8),(5768576,5),(jX,9),(14159286,9)]
abbrev fs:=[(lc,11)]
abbrev ft:=[(h5,8),(g2,8),(jX,8)]
abbrev fu:=[(gu,11)]
abbrev fv:=[(rt,6),(gu,10),(fR,10),(ka,9),(li,7),(11012778,7),(2860,5),(3670030,5),(oY,5),(27924103168,5),(6815770,5),(o0,5),(27917289114,6),(iW,6),(62292233914,10),(rs,6)]
abbrev fw:=[(mL,8),(20406153216,8),(mr,7),(mn,6),(5858688,6)]
abbrev fx:=[(mC,9),(40358903845,8),(mA,8),(mB,8),(903086133,7),(mw,6),(22554083349,6)]
abbrev fy:=[(sV,11)]
abbrev fz:=[(lf,7),(nU,7),(ll,7),(gA,7),(323749056,6),(rq,6)]
abbrev g3:=[f4,63,f9,i1]
abbrev g5:=[js,gg,g0,f4,f9,i1,ik]
abbrev g6:=[fY,g0,gI,f4,f9,i1,ik]
abbrev g7:=[fY,gI,f4,63,f9,gy,ik]
abbrev g8:=[gT,fY,gg,g0,gI,ik]
abbrev gE:=[gT,fY,js,gg,g0,f4,f9,i1,ik]
abbrev gF:=[gT,fY,gg]
abbrev gG:=[gI]
abbrev gH:=[gT,fY,gg,g0,gI]
abbrev gJ:=[gT,js,gg,gI,gy]
abbrev gO:=[gy]
abbrev gP:=[fY,js,gg,g0,f4,f9,i1,ik]
abbrev gQ:=[gT,fY,g0,gI,ik]
abbrev gU:=[fY,gg,gI,f4,63,f9,gy,ik]
abbrev gV:=[gT,js,gg,gI,f4,63,i1,gy]
abbrev gZ:=[63,f9,i1,gy]
abbrev gb:=[i1,ik]
abbrev ge:=[g0,gI]
abbrev gf:=[fY,js,g0,gI,f4,f9,i1,ik]
abbrev gh:=[fY,gg,g0,gI]
abbrev gj:=[gT,fY,gg,gI]
abbrev gk:=[js,gg,g0,gI]
abbrev gm:=[f4,f9,i1,gy]
abbrev gr:=[gT,fY,js,gg,g0,f4,f9,i1,gy,ik]
abbrev gt:=[ik]
abbrev gv:=[i1,gy]
abbrev gw:=[gT,js,gg,gI,63,i1,gy]
abbrev gz:=[gT,js,gg,gI,i1,gy]
abbrev h7:=[gg,g0,f4,f9,i1,ik]
abbrev h8:=[gy,ik]
abbrev hB:=[fY,gg,gI,63,f9,i1,gy]
abbrev hE:=[f4,63,f9,gy,ik]
abbrev hG:=[gg,g0,f4,f9,gy,ik]
abbrev hU:=[63,f9,i1,ik]
abbrev hV:=[63,i1,ik,f9,f4,gy,g0,js,gI,gT,gg,fY]
abbrev hW:=[gT,fY,gg,gI,f4]
abbrev hY:=[i1,ik,f9,f4,gy,g0,js,gI,gT,gg,fY]
abbrev hZ:=[gg,gI]
abbrev i0:=[g0,f4,gy,ik]
abbrev i2:=[gT,g0,gI,ik]
abbrev i3:=[f9,i1]
abbrev iJ:=[gT,js,gg,gI]
abbrev iM:=[f4,63,f9,ik]
abbrev iN:=[gT,fY,js,g0,gI,f4,f9,i1,ik]
abbrev iO:=[g0,f4,f9,i1,ik]
abbrev iQ:=[g0,gI,ik]
abbrev iU:=[gI,f4,f9,i1,ik]
abbrev ia:=[63,i1,f9,f4,gy,g0,js,gI,gT,gg,fY]
abbrev ib:=[g0,gI,f4,f9,i1,ik]
abbrev ic:=[63,i1,ik,f4,gy,g0,js,gI,gT,gg,fY]
abbrev ie:=[gg,g0,f4,gy,ik]
abbrev ig:=[gI,f4,63,f9,gy,ik]
abbrev ii:=[63,i1,ik,f9,gy,g0,js,gI,gT,gg,fY]
abbrev ij:=[63,i1,ik,f9,f4,gy,g0,js,gT,gg,fY]
abbrev il:=[i1,ik,f9,f4,gy,g0,js,gT,gg,fY]
abbrev ir:=[i1,ik,f9,f4,gy,g0,js,gI,gT,gg]
abbrev iu:=[63,ik,f9,f4,gy,g0,js,gI,gg,fY]
abbrev iv:=[63,ik,f9,f4,gy,g0,js,gI,gT,gg]
abbrev ix:=[63,i1,f9,f4,gy,g0,js,gT,gg,fY]
abbrev iy:=[63,i1,f9,f4,gy,g0,js,gI,gT,gg]
abbrev j5:=[gg,gI,63,f9,i1,gy]
abbrev jA:=[js,gg,gI]
abbrev jC:=[f9]
abbrev jD:=[js,g0,gI]
abbrev jL:=[g0,f4,f9]
abbrev jO:=[f4,gy,ik]
abbrev jW:=[fY,js,gg,g0,gI]
abbrev jZ:=[f4,i1,gy]
abbrev ja:=[gT,fY,gg,gI,63,f9,i1,gy]
abbrev jx:=[fY,gg,gI]
abbrev jy:=[gT,fY]
abbrev kG:=[f4,63,ik]
abbrev kH:=[f9,gy]
abbrev kK:=[gI,63,f9,i1,gy]
abbrev kM:=[g0,f9]
abbrev kb:=[f4,f9,i1]
abbrev kd:=[i1,gy,ik]
abbrev ke:=[fY,gg]
abbrev kt:=[f4,i1,ik]
abbrev ku:=[f4,63,f9]
abbrev lI:=[f9,ik]
abbrev lY:=[i1]
abbrev lZ:=[63,i1,ik]
abbrev lw:=[g0,ik]
abbrev lx:=[f4,i1,gy,ik]
abbrev ly:=[f4,63,f9,i1,ik]
abbrev nH:=[63,f9]
abbrev nI:=[gg]
abbrev o4:=[f4,63,i1]
abbrev oW:=[63,f9,ik]
abbrev om:=[gT]
abbrev qj:=[63,f9,i1]
abbrev sS:=[63,i1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jb:((((((((((checkNodeS gX 538970624 142606336 255 0 0 4 [])&&(chkTr (unpackSw 0x6d40c255a24e8483e07551435db2cf8c94611e07ce71b1035952a188f40961500349b1897a130f20f80f) 102260736 gX ae aC))&&(aC.all (fun a=>ac.contains a)))&&(checkNodeS f1 nR 143130752 kF 32 33 6 cI))&&((((chkTr (unpackSw iB) lf f1 ae au)&&(au.all (fun a=>ac.contains a)))&&(checkNodeS gA 35653120 407371904 kF 0 0 5 []))&&(chkTr (unpackSw 0x6c90db55524f8433e174f1495d52e18db44364b05d4d71d17c536371110b2a389162100f49518378931b6830a122180f) 5858688 gA INP_ALL aL)))&&((((checkNodeS 119304640 34893888 84410752 gK 32 34 7 cJ)&&(checkNodeS jP 538968064 415236096 255 0 0 4 []))&&(chkTr (unpackSw 0x54a75a1425c82d48e044e71b1035892958a140f61b0034951897a130f509) 234881920 jP ac aZ))&&(aZ.all (fun a=>ac.contains a))))&&((((checkNodeS hH 33554950 201326984 kF 32 33 6 cK)&&(chkTr (unpackSw 0x6d40c854225a8603ce75814c5cc6424c871310758129989f40d61500948319b7a130f689095509) gA hH ae aH))&&(aH.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x6c80c255a2548603ce74b1455dd2d78e34516544c870910359b2958a140f61b0034951897a130f689509) 369100160 jP ae aZ)))&&(((((((checkNodeS iW 17183014916 12889096216 kF 0 0 7 [])&&(chkTr (unpackSw 0x6c30c955526185b3cf74614c2e464504b4d71e37dd35170b12360100719f6890a1) lg iW aN a6))&&(a6.all (fun a=>aM.contains a)))&&(checkNodeS gx 36701696 sP gK lA 133345 8 cL))&&((((aN.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x6c80d454225a8603ce74c15870b117607013689095) lg hH ae aH))&&(checkNodeS gx 36701696 sP gK lA 137441 8 cM))&&(ae.all (fun a=>a==f4||aN.contains a))))&&((((chkTr (unpackSw jn) nS gx ae aP)&&(aP.all (fun a=>ae.contains a)))&&(checkNodeS lh 34894912 357106048 fW jQ 545667236 9 cN))&&(chkTr (unpackSw 0x6da0de55a25d85b3d97425c22c58c344164e0414d91d17cf34d70f10359b2a38a141f61f00348f1a1789321689521) 28998219456 lh ah bC)))&&((((bC.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x6c80cc54b8473c97425c58c14434dd7d935b89341561b00349518978d30f80f) gl gx al aP))&&(checkNodeS f1 nR 143130752 kF 0 0 5 []))&&(checkNodeS kg 570427904 45231374464 kF 0 0 4 []))))&&(((((((checkNodeS g1 nR 45240287360 gK jK 2144 6 cO)&&(chkTr (unpackSw 0x6dd0dd55a25e8593db74b14b5c88c74496630594e01c77df36170559988140349f315683521) mj f1 al au))&&(chkTr (unpackSw lH) kh gA INP_ALL aL))&&(chkTr (unpackSw 0x6d70d85532538543d574b14c5c72d38c84496630484df1df36110b59929941b013303089509) 27924104832 kg INP_ALL bD))&&((((chkTr (unpackSw 0x6d80c655e24c8643d2654717613695) gX gX ad aC)&&(chkTr (unpackSw 0xda55e25d8593db1542d78d34551c57c13437191015932a389f42119f309221) 43631247360 jP al aZ))&&(checkNodeS kv 538968096 142606344 511 0 0 3 []))&&(chkTr (unpackSw 0x6d80d42578533d515a2dd8d945b1c57c1343887409321) nT kv INP_ALL bB)))&&((((chkTr (unpackSw 0xdd55a25e8593db14b5c88c744965d0454c51cb7c1343117893415013321095) 436209280 kv INP_ALL bB)&&(chkTr (unpackSw 0x6e40e056326285f3e115a5dd2e48d945b4c51e07c13432a389341519f309221) 54525952000 kv INP_ALL bB))&&(checkNodeS fV iX iY fM iZ 0x259659249248e38e28a0 9 cP))&&(aI.all (fun a=>al.contains a))))&&((((aI.all (fun a=>ad.contains a))&&(checkNodeS fV iX iY fM fY 38126897509 9 cQ))&&(al.all (fun a=>a==fY||aI.contains a)))&&(chkTr (unpackSw kP) jY fV ah bE))))&&(((((((bE.all (fun a=>al.contains a))&&(checkNodeS f3 iC iD fT jK 2145 11 cR))&&(checkNodeS 738200364 536873508 201326856 kF 0 0 4 []))&&(checkNodeS kw 570427942 201326984 gK 32 33 6 cS))&&((((chkTr (unpackSw 0x6d70d155d24b8453e375314d5d92c78c145f65504f4db1c97c336112389101f78d0a180f) 6124992 kw aq bf)&&(bf.all (fun a=>ad.contains a)))&&(checkNodeS li 3146246 524680 kF 0 0 6 []))&&(chkTr (unpackSw 0x6db0c954f2438553e175b1435e12c98cf45565d04b4d11c57d736371b1095952838a140f61b0094a118378f315) 87381 li aB bF)))&&((((bF.all (fun a=>aD.contains a))&&(chkTr (unpackSw 0x6c10d954725385f3cd74315b5c92d58e144f6424c871910159328789f40d61b0034951897a130f683509) ro f1 aq au))&&(chkTr (unpackSw 0x6c10d954725385f3cd74315b5c92d58e144f6590414d31c77df34d71b1035952898a140f601487683509) 1311045 gX aq aC))&&(checkNodeS gN lj lk fM jQ 613296290 9 cT)))&&((((aB.all (fun a=>aq.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma le:X gX ac 4:=O (G (G (G jb))) J (by decide +kernel)
lemma ry:X 102260736 ae 4:=U _ (H (G (G jb))) (Z (F (G (G jb))) le)
lemma kD:X f1 ac 6:=O (I (G (G jb))) (E le J) (by decide +kernel)
lemma o8:X lf ae 6:=U _ (G (H (G jb))) (Z (H (H (G jb))) kD)
lemma j6:X gA INP_ALL 5:=O (F (H (G jb))) J (by decide +kernel)
lemma o9:X 5858688 INP_ALL 5:=U _ (I (H (G jb))) (Y 1690 j6)
lemma rA:X 119304640 ae 7:=O (G (F (G jb))) (E ry J) (by decide +kernel)
lemma nJ:X jP ac 4:=O (H (F (G jb))) J (by decide +kernel)
lemma oH:X 234881920 ac 4:=U _ (F (F (G jb))) (Z (I (F (G jb))) nJ)
lemma lQ:X hH ac 6:=O (G (I (G jb))) (E oH J) (by decide +kernel)
lemma n4:X gA ae 6:=U _ (H (I (G jb))) (Z (F (I (G jb))) lQ)
lemma pL:X 369100160 ae 4:=U _ (I (I (G jb))) (Z (I (F (G jb))) nJ)
lemma oI:X iW aM 7:=O (G (G (H jb))) J (by decide +kernel)
lemma rz:X lg aN 7:=U _ (H (G (H jb))) (Z (F (G (H jb))) oI)
lemma sW:T gx aN 8 []:=N (I (G (H jb))) (E (Z (G (H (H jb))) n4) (E (Z (G (H (H jb))) pL) (E rz J))) (by decide +kernel)
lemma ql:X lg ae 6:=U _ (H (H (H jb))) (Z (F (I (G jb))) lQ)
lemma sX:T gx ae 8 [f4]:=N (F (H (H jb))) (E n4 (E pL (E ql J))) (by decide +kernel)
lemma sY:T gx ae 8 []:=B f4 (I (H (H jb))) sW sX
lemma mT:X gx ae 8:=subRefuteFrom_of_rootFree sY
lemma sZ:X nS ae 8:=U _ (G (F (H jb))) (Z (H (F (H jb))) mT)
lemma rB:X lh ae 9:=O (F (F (H jb))) (E ry (E o8 (E (Y 3967 o9) (E rA (E sZ J))))) (by decide +kernel)
lemma pN:X 28998219456 ah 9:=U _ (I (F (H jb))) (Z (G (I (H jb))) rB)
lemma pM:X gl al 8:=U _ (H (I (H jb))) (Z (H (F (H jb))) mT)
lemma kf:X f1 INP_ALL 5:=O (F (I (H jb))) J (by decide +kernel)
lemma on:X kg INP_ALL 4:=O (I (I (H jb))) J (by decide +kernel)
lemma kN:X g1 INP_ALL 6:=O (G (G (F jb))) (E kf (E on J)) (by decide +kernel)
lemma rC:X mj al 6:=U _ (H (G (F jb))) (Z (H (H (G jb))) kD)
lemma oJ:X kh INP_ALL 5:=U _ (F (G (F jb))) (Y 1690 j6)
lemma nK:X 27924104832 INP_ALL 4:=U _ (I (G (F jb))) (Y 2738 on)
lemma mU:X gX ad 4:=U _ (G (H (F jb))) (Z (F (G (G jb))) le)
lemma pa:X 43631247360 al 4:=U _ (H (H (F jb))) (Z (I (F (G jb))) nJ)
lemma lC:X kv INP_ALL 3:=O (F (H (F jb))) J (by decide +kernel)
lemma mQ:X nT INP_ALL 3:=U _ (I (H (F jb))) (Y 2585 lC)
lemma mV:X 436209280 INP_ALL 3:=U _ (G (F (F jb))) (Y 2585 lC)
lemma n5:X 54525952000 INP_ALL 3:=U _ (H (F (F jb))) (Y 2585 lC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3:T fV aI 9 []:=N (F (F (F jb))) (E (Z (I (F (F jb))) pM) (E (Y 2031 kN) (E (Z (I (F (F jb))) rC) (E (Y 2031 kf) (E (Y 2031 j6) (E (Y 2031 oJ) (E (Y 2031 on) (E (Y 2031 nK) (E (Z (G (I (F jb))) mU) (E (Z (I (F (F jb))) pa) (E (Y 2031 mQ) (E (Y 2031 mV) (E (Y 2031 n5) J))))))))))))) (by decide +kernel)
lemma s4:T fV al 9 [fY]:=N (H (I (F jb))) (E (Y 4079 mQ) (E (Y 4079 n5) (E pa (E rC (E pM (E (Y 4079 kf) J)))))) (by decide +kernel)
lemma s5:T fV al 9 []:=B fY (F (I (F jb))) s3 s4
lemma pb:X fV al 9:=subRefuteFrom_of_rootFree s5
lemma pO:X jY ah 9:=U _ (I (I (F jb))) (Z (G (G (I jb))) pb)
lemma uR:T f3 ah 11 []:=N (H (G (I jb))) (E pN (E pO J)) (by decide +kernel)
lemma oo:X 738200364 ad 4:=O (F (G (I jb))) J (by decide +kernel)
lemma pc:X kw ad 6:=O (I (G (I jb))) (E oo J) (by decide +kernel)
lemma rD:X 6124992 aq 6:=U _ (G (H (I jb))) (Z (H (H (I jb))) pc)
lemma qm:X li aD 6:=O (F (H (I jb))) J (by decide +kernel)
lemma rE:X 87381 aB 6:=U _ (I (H (I jb))) (Z (G (F (I jb))) qm)
lemma rF:X ro aq 6:=U _ (H (F (I jb))) (Z (H (H (G jb))) kD)
lemma pP:X 1311045 aq 4:=U _ (F (F (I jb))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tc:T gN aB 9 []:=N (I (F (I jb))) (E (Z (G (I (I jb))) rD) (E rE (E (Z (G (I (I jb))) rF) (E (Y 4027 o9) (E (Z (G (I (I jb))) pP) J))))) (by decide +kernel)
abbrev pd:List St:=(Rt 62174764608 17719238208 c0 af f6 fY 36012964067 10).flatMap (kidsL 62174764608 f6 fY 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ti:(Rt 62174764608 17719238208 c0 af f6 fY 36012964067 10).all (fun s=>!isGoalW 17719238208 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma th:(pd.take 63).all (Fn 62174764608 17719238208 jE f6 fY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg:((pd.drop 63).take 27).all (Fn 62174764608 17719238208 jE f6 fY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tf:(pd.drop 90).all (Fn 62174764608 17719238208 jE f6 fY 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jf:((((((((((chkTr (unpackSw 0x6c90db5552438613cf74b15d5d72c58e34516430494d51db7e134f71b1035952898a140f60300949519b7a130f) 5768576 jP ag aZ)&&(checkNodeS jX 3147270 4719000 fQ jK 2147 8 cU))&&(aD.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x6db0c95552438613cf75b1435d52c98e144f65d04b4d71c57e335161b0094951837a130f) rp jX a1 a7))&&((((a7.all (fun a=>aD.contains a))&&(checkNodeS gN lj lk fM 32 32 9 b4))&&(chkTr (unpackSw 0x6d70dd56324b8453d17631575c52cb8dd4516450634dd1cb7d735161301349f695095521) mk gX ap aC))&&(checkNodeS h5 17183016448 12889096448 kF 32 34 7 cV)))&&((((aQ.all (fun a=>ap.contains a))&&(chkTr (unpackSw 0x6db0e15432558493cf75b1495e12c38d544f65b0554c91e17c334f71911f58129388740d00749f) ro h5 aR aS))&&(aS.all (fun a=>aQ.contains a)))&&(checkNodeS gN lj lk fM 32 33 9 cW)))&&((((checkNodeS gN lj lk fM lA 141602 9 cX)&&(aq.all (fun a=>a==63||aR.contains a)))&&(aq.all (fun a=>a==f9||a1.contains a)))&&(aq.all (fun a=>a==ik||aB.contains a))))&&(((((((chkTr (unpackSw iz) ml gN af bG)&&(bG.all (fun a=>aq.contains a)))&&(chkTr (unpackSw iE) nU f1 INP_ALL a2))&&(checkNodeS lW 570571328 151027840 4294967295 32 32 6 cY))&&((((chkTr (unpackSw 0xda55d25e85b3d91485cb8c944765d0544d71cb7d535311788340101378f095) lX lW INP_ALL bS)&&(chkTr (unpackSw 0x6e20df5642638603e17631475cc2cb8c84496480534cb1d77cb35570b1195a341b61f48719f3036a1509221) 26850203200 kw af bf))&&(chkTr (unpackSw 0x6df0e45622638603e174714c5e32cb8c844964d0494e11d17ce34f70110b59188940361300948f1837a131568f521) 53435636800 kw af bf))&&(checkNodeS kQ 17718840832 43364909056 fQ 0 0 7 [])))&&((((chkTr (unpackSw jo) 53448281152 kQ af b5)&&(b5.all (fun a=>af.contains a)))&&(checkNodeS 755161920 537025088 218136832 gK 0 0 6 []))&&(checkNodeS sQ 537025124 218136841 fM jK 2147 8 cZ)))&&((((chkTr (unpackSw 0x6dd0dd55a25e85b3d974b14b5c88c944764505d4dd1cb7c334172311b5832898a141f61f01f49f78f683521) 971480640 sQ af b6)&&(b6.all (fun a=>ad.contains a)))&&(checkNodeS 62174764608 17719238208 jE f6 fY 36012964067 10 c0))&&(checkNodeS f3 iC iD fT jK 2081 11 c1))))&&(((((((chkTr (unpackSw 0x6de0c655224c8583e475d1455d12cb8d74636590414cd1c77d335f61b00348f189795321) lJ h5 aV aS)&&(checkNodeS f5 jR jS fZ 32 33 9 c2))&&(chkTr (unpackSw h6) lJ f1 ac au))&&(chkTr (unpackSw jp) ll f1 INP_ALL a2))&&((((chkTr (unpackSw gB) nV f1 INP_ALL a2)&&(chkTr (unpackSw 0x6d90c155324785f3cd71910159328789f40d) 596379840 f1 INP_ALL a2))&&(checkNodeS nT 572522496 143130624 511 0 0 4 []))&&(checkNodeS kx 570427904 134217856 255 0 0 4 [])))&&((((chkTr (unpackSw 0xd955a25e85d3db1475c88cb4496590414c11c77c534371911358128788141501f3210a1521) 184550080 kv INP_ALL bB)&&(chkTr (unpackSw 0xd955a25e85d3db75a1535d42d48d74556590414c11d37c534371910759328188140901f4873210a1521221) 187432960 kv INP_ALL bB))&&(checkNodeS f5 jR jS fZ iZ ol 9 b7))&&(ai.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x6c60e455e24c8583d27451635dd2cb8d745164105f4d91c77d334d7171175a360302149b18979530f695095521) f1 h5 aE aS)&&(checkNodeS f5 jR jS fZ 32 33 9 c3))&&(chkTr (unpackSw i7) ll f1 ao au))&&(checkNodeS f5 jR jS fZ fY 37103483170 9 c4))))&&(((((((aA.all (fun a=>ac.contains a))&&(aA.all (fun a=>ao.contains a)))&&(ac.all (fun a=>a==f9||aA.contains a)))&&(fX.all (fun r=>[f9,f4,i1,ik].contains r)))&&((((ac.all (fun a=>a==f4||aE.contains a))&&(ac.all (fun a=>a==i1||ai.contains a)))&&(ac.all (fun a=>a==ik||aV.contains a)))&&(chkTr (unpackSw 0x6d40d72538553d874e1512cd8cf05d1d97db281883789) f5 f5 ao bH)))&&((((bH.all (fun a=>ac.contains a))&&(chkTr (unpackSw iB) lf f1 INP_ALL a2))&&(chkTr (unpackSw h6) rq gA INP_ALL aL))&&(chkTr (unpackSw jn) 323749056 gA INP_ALL aL)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rG:X 5768576 ag 4:=U _ (G (G (G jf))) (Z (I (F (G jb))) nJ)
lemma oq:X jX aD 8:=O (H (G (G jf))) (E (Z (F (G (G jf))) rG) (E qm J)) (by decide +kernel)
lemma s6:X rp a1 8:=U _ (I (G (G jf))) (Z (G (H (G jf))) oq)
lemma ta:T gN a1 9 gt:=N (H (H (G jf))) (E s6 J) (by decide +kernel)
lemma qn:X mk ap 4:=U _ (F (H (G jf))) (Z (F (G (G jb))) le)
lemma mW:X h5 aQ 7:=O (I (H (G jf))) (E (Z (G (F (G jf))) qn) J) (by decide +kernel)
lemma s7:X ro aR 7:=U _ (H (F (G jf))) (Z (F (F (G jf))) mW)
lemma s8:T gN aR 9 lI:=N (I (F (G jf))) (E s7 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s9:T gN aq 9 oW:=N (G (I (G jf))) (E rD (E pP (E rF J))) (by decide +kernel)
lemma tb:T gN aq 9 lI:=B 63 (H (I (G jf))) s8 s9
lemma td:T gN aq 9 gt:=B f9 (F (I (G jf))) ta tb
lemma te:T gN aq 9 []:=B ik (I (I (G jf))) tc td
lemma rH:X gN aq 9:=subRefuteFrom_of_rootFree te
lemma qr:X ml af 9:=U _ (G (G (H jf))) (Z (H (G (H jf))) rH)
lemma lR:X nU INP_ALL 5:=U _ (F (G (H jf))) (Y 2714 kf)
lemma kO:X lW INP_ALL 6:=O (I (G (H jf))) (E lR J) (by decide +kernel)
lemma lz:X lX INP_ALL 6:=U _ (G (H (H jf))) (Y 2774 kO)
lemma tj:X 26850203200 af 6:=U _ (H (H (H jf))) (Z (H (H (I jb))) pc)
lemma tk:X 53435636800 af 6:=U _ (F (H (H jf))) (Z (H (H (I jb))) pc)
lemma qo:X kQ af 7:=O (I (H (H jf))) J (by decide +kernel)
lemma qp:X 53448281152 af 7:=U _ (G (F (H jf))) (Z (H (F (H jf))) qo)
lemma oK:X 755161920 ad 6:=O (F (F (H jf))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:X sQ ad 8:=O (I (F (H jf))) (E oo (E oK J)) (by decide +kernel)
lemma qq:X 971480640 af 8:=U _ (G (I (H jf))) (Z (H (I (H jf))) n6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qs:X 62174764608 af 10:=O (F (I (H jf))) (E (Y 4093 lz) (E tj (E tk (E qp (E qo (E qq J)))))) (expandR 62174764608 17719238208 jE f6 fY 7 (Rt 62174764608 17719238208 c0 af f6 fY 36012964067 10) ti (all_first pd (Fn 62174764608 17719238208 jE f6 fY 9) 63 th (all_next pd (Fn 62174764608 17719238208 jE f6 fY 9) 63 27 tg tf)))
lemma uO:T f3 af 11 gt:=N (I (I (H jf))) (E qr (E qs J)) (by decide +kernel)
lemma tm:X lJ aV 7:=U _ (G (G (F jf))) (Z (F (F (G jf))) mW)
lemma tw:T f5 aV 9 []:=N (H (G (F jf))) (E tm J) (by decide +kernel)
lemma qt:X lJ ac 6:=U _ (F (G (F jf))) (Z (H (H (G jb))) kD)
lemma mR:X ll INP_ALL 5:=U _ (I (G (F jf))) (Y 2714 kf)
lemma lD:X nV INP_ALL 5:=U _ (G (H (F jf))) (Y 2714 kf)
lemma mX:X 596379840 INP_ALL 5:=U _ (H (H (F jf))) (Y 2714 kf)
lemma pQ:X nT ac 4:=O (F (H (F jf))) J (by decide +kernel)
lemma n7:X kx ac 4:=O (I (H (F jf))) J (by decide +kernel)
lemma lS:X 184550080 INP_ALL 3:=U _ (G (F (F jf))) (Y 2585 lC)
lemma l9:X 187432960 INP_ALL 3:=U _ (H (F (F jf))) (Y 2585 lC)
lemma tu:T f5 ai 9 gt:=N (F (F (F jf))) (E (Y 3581 kO) (E (Y 3581 lz) (E (Z (I (F (F jf))) kD) (E (Z (I (F (F jf))) qt) (E (Y 3581 lR) (E (Y 3581 mR) (E (Y 3581 lD) (E (Y 3581 mX) (E (Z (I (F (F jf))) pQ) (E (Z (I (F (F jf))) le) (E (Z (I (F (F jf))) n7) (E (Y 3581 lS) (E (Y 3581 l9) J))))))))))))) (by decide +kernel)
lemma tn:X f1 aE 7:=U _ (G (I (F jf))) (Z (F (F (G jf))) mW)
lemma tr:T f5 aE 9 gb:=N (H (I (F jf))) (E tn J) (by decide +kernel)
lemma qu:X ll ao 6:=U _ (F (I (F jf))) (Z (H (H (G jb))) kD)
lemma tp:T f5 aA 9 kt:=N (I (I (F jf))) (E (Z (G (G (I jf))) kD) (E (Z (G (G (I jf))) pQ) (E (Y 3575 lR) (E (Z (H (G (I jf))) qu) (E (Y 3575 lD) (E (Z (G (G (I jf))) qt) J)))))) (by decide +kernel)
lemma tq:T f5 ac 9 fX:=N (F (F (F jf))) (E (Y 3583 kO) (E (Y 3583 lz) (E kD (E qt (E (Y 3583 lR) (E (Y 3583 mR) (E (Y 3583 lD) (E (Y 3583 mX) (E pQ (E le (E n7 (E (Y 3583 lS) (E (Y 3583 l9) J))))))))))))) (by decide +kernel)
lemma ts:T f5 ac 9 kt:=B f9 (F (G (I jf))) tp (rootFree_reqMono (I (G (I jf))) tq)
lemma tv:T f5 ac 9 gb:=B f4 (G (H (I jf))) tr ts
lemma tx:T f5 ac 9 gt:=B i1 (H (H (I jf))) tu tv
lemma ty:T f5 ac 9 []:=B ik (F (H (I jf))) tw tx
lemma pR:X f5 ac 9:=subRefuteFrom_of_rootFree ty
lemma pS:X f5 ao 9:=U _ (I (H (I jf))) (Z (G (F (I jf))) pR)
lemma n8:X lf INP_ALL 5:=U _ (H (F (I jf))) (Y 2714 kf)
lemma os:X rq INP_ALL 5:=U _ (F (F (I jf))) (Y 1690 j6)
lemma ot:X 323749056 INP_ALL 5:=U _ (I (F (I jf))) (Y 1690 j6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jg:((((((((((checkNodeS lK 2373184 4817024 gK 32 32 6 c5)&&(chkTr (unpackSw i7) 460173312 g1 INP_ALL bi))&&(checkNodeS gM kR ky fW hI j4 8 bI))&&(chkTr (unpackSw 0x6d40c855a24e8423e07531475d92cd8c145f04e1e071910d59329f88740161500949b18f783321) lK kw aq bf))&&((((INP_ALL.all (fun a=>a==f4||al.contains a))&&(jL.all (fun r=>[f4,g0,f9].contains r)))&&(INP_ALL.all (fun a=>a==g0||aq.contains a)))&&(INP_ALL.all (fun a=>a==f9||ao.contains a))))&&((((checkNodeS g1 nR 45240287360 gK 32 32 7 c6)&&(chkTr (unpackSw iK) nW g1 ao bk))&&(bk.all (fun a=>ac.contains a)))&&(chkTr (unpackSw h6) lJ f1 INP_ALL a2)))&&((((checkNodeS 1005567680 572931648 432636032 fU 0x20820820820820820820820820820820 0x269a69a49249249249248e38e38e2860 10 c7)&&(checkNodeS f3 iC iD fT 32 32 11 c8))&&(chkTr (unpackSw 0x6c80ca54b24784c3c97421475c52c18c74430484dd1d97d935b10b29389341561b00949518d78330f08980f) 20724843712 gx al aP))&&(checkNodeS f3 iC iD fT jK 2209 11 c9)))&&(((((((checkNodeS g2 17181966338 10742136856 262143 0 0 7 [])&&(chkTr (unpackSw 0x6c60d855e24c8643d27421545da2c88e044e705117601013683095) mm g2 aT aO))&&(aO.all (fun a=>aF.contains a)))&&(checkNodeS fV iX iY fM 32 33 9 bJ))&&((((chkTr (unpackSw 0x6e20e276315d5d72cb8c54516450634d71cb7dd35161f01f6a10a1) mk gX ac aC)&&(checkNodeS kQ 17718840832 43364909056 fQ jK 2275 8 da))&&(checkNodeS fV iX iY fM 32 32 9 b8))&&(aE.all (fun a=>al.contains a))))&&((((chkTr (unpackSw kz) 27917289114 gA INP_ALL aL)&&(chkTr (unpackSw 0x6e40e256026385f3e174c1635c82cb8c744966305f4df1c57c134370b1075a389941b60749f3156890a1521) 51539610672 kx aw bg))&&(bg.all (fun a=>ac.contains a)))&&(checkNodeS kS 17179872802 45097156760 fQ jK 2274 8 db)))&&((((aM.all (fun a=>aw.contains a))&&(chkTr (unpackSw kz) 988286592 kS aA bs))&&(bs.all (fun a=>aM.contains a)))&&(checkNodeS fV iX iY fM 32 32 9 dc))))&&(((((((chkTr (unpackSw lH) mj f1 INP_ALL a2)&&(chkTr (unpackSw 0x6e20e226276315d5d72c58cb45164b0634d71dd7c535170510b2a361f01f19f6a10a1221) 27924103168 jP ac aZ))&&(checkNodeS fV iX iY fM kc 0x259649249249249238e38a1 9 dd))&&(gm.all (fun r=>[f9,f4,i1,gy].contains r)))&&((((ac.all (fun a=>a==gy||aT.contains a))&&(chkTr (unpackSw kT) j0 fV aq bK))&&(bK.all (fun a=>ac.contains a)))&&(checkNodeS f3 iC iD fT 32 33 11 de)))&&((((chkTr (unpackSw 0x6e00c854225a8543ce76414c5cc2e466304b4c51dd7d735171f10758129989340d62100948319b79530f) kh hH ae aH)&&(checkNodeS gl kU kV gK jK 2145 8 b9))&&(aK.all (fun a=>ae.contains a)))&&(checkNodeS gl kU kV gK jM 9582689 8 ca)))&&((((aF.all (fun a=>ae.contains a))&&(a5.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6c40e254a7461645cc64105f4c71d37d934d71f11959328788140d60302148919579b30f6830a1) kh iW aN a6))&&(checkNodeS gl kU kV gK jM 9582625 8 df))))&&(((((((ae.all (fun a=>a==f9||a5.contains a))&&(ae.all (fun a=>a==gy||aF.contains a)))&&(gv.all (fun r=>[gy,i1].contains r)))&&(ae.all (fun a=>a==i1||aK.contains a)))&&((((chkTr (unpackSw jq) kk gl ap aX)&&(aX.all (fun a=>ae.contains a)))&&(checkNodeS f3 iC iD fT 32 34 11 bT))&&(checkNodeS f3 iC iD fT 32 34 11 cb)))&&((((chkTr (unpackSw 0x6d10dd56324b8453d774d1595df2c78c145364e04e4e07ce71711159189161300d48d78d68f08f52180f) mn f1 INP_ALL a2)&&(chkTr (unpackSw 0x6e00c255a24e8543c87541425e02c88da44e6630454dd1d17d734b71f10159928d89340761349f18d6a152120f) 20719939584 gA INP_ALL aL))&&(checkNodeS im 17213436992 3506503808 fQ lA 137313 7 dg))&&(chkTr (unpackSw 0x54a5cc4c871b1035892958a140f61b0034951897a130f509) lg gA INP_ALL aL)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma mY:X lK INP_ALL 6:=O (G (G (G jg))) (E os J) (by decide +kernel)
lemma mZ:X 460173312 INP_ALL 6:=U _ (H (G (G jg))) (Y 2746 kN)
lemma tE:T gM ao 8 []:=N (F (G (G jg))) (E (Y 4087 j6) (E (Y 4087 lR) (E (Y 4087 mR) (E (Y 4087 n8) (E (Y 4087 lS) (E (Y 4087 mV) (E (Y 4087 l9) (E (Y 4087 os) (E (Y 4087 ot) (E (Y 4087 mY) (E (Y 4087 mZ) J))))))))))) (by decide +kernel)
lemma tz:X lK aq 6:=U _ (I (G (G jg))) (Z (H (H (I jb))) pc)
lemma tC:T gM aq 8 jC:=N (F (G (G jg))) (E (Y 4031 j6) (E (Y 4031 lR) (E (Y 4031 mR) (E (Y 4031 n8) (E (Y 4031 lS) (E (Y 4031 mV) (E (Y 4031 l9) (E (Y 4031 os) (E (Y 4031 ot) (E tz (E (Y 4031 mZ) J))))))))))) (by decide +kernel)
lemma tA:T gM al 8 kM:=N (F (G (G jg))) (E (Y 4079 j6) (E (Y 4079 lR) (E (Y 4079 mR) (E (Y 4079 n8) (E (Y 4079 lS) (E (Y 4079 mV) (E (Y 4079 l9) (E (Y 4079 os) (E (Y 4079 ot) (E (Y 4079 mY) (E (Y 4079 mZ) J))))))))))) (by decide +kernel)
lemma tB:T gM INP_ALL 8 jL:=N (F (G (G jg))) (E j6 (E lR (E mR (E n8 (E lS (E mV (E l9 (E os (E ot (E mY (E mZ J))))))))))) (by decide +kernel)
lemma tD:T gM INP_ALL 8 kM:=B f4 (G (H (G jg))) tA (rootFree_reqMono (H (H (G jg))) tB)
lemma tF:T gM INP_ALL 8 jC:=B g0 (F (H (G jg))) tC tD
lemma tG:T gM INP_ALL 8 []:=B f9 (I (H (G jg))) tE tF
lemma lE:X gM INP_ALL 8:=subRefuteFrom_of_rootFree tG
lemma oL:X g1 ac 7:=O (G (F (G jg))) (E kD J) (by decide +kernel)
lemma qv:X nW ao 7:=U _ (H (F (G jg))) (Z (F (F (G jg))) oL)
lemma nA:X lJ INP_ALL 5:=U _ (I (F (G jg))) (Y 2714 kf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rI:X 1005567680 ao 10:=O (G (I (G jg))) (E pS (E (Y 4087 lE) (E qv (E (Y 4087 kO) (E (Y 4087 lz) (E (Y 4087 mY) (E (Y 4087 mZ) (E qu (E (Y 4087 kf) (E (Y 4087 n8) (E (Y 4087 j6) (E (Y 4087 lR) (E (Y 4087 lD) (E (Y 4087 mX) (E (Y 4087 nA) (E (Y 4087 os) (E (Y 4087 ot) (E (Y 4087 mQ) (E (Y 4087 lS) (E (Y 4087 mV) (E (Y 4087 l9) J))))))))))))))))))))) (by decide +kernel)
lemma uM:T f3 ao 11 gb:=N (H (I (G jg))) (E rI J) (by decide +kernel)
lemma rJ:X 20724843712 al 8:=U _ (F (I (G jg))) (Z (H (F (H jb))) mT)
lemma uK:T f3 al 11 f2:=N (I (I (G jg))) (E pb (E rJ J)) (by decide +kernel)
lemma m0:X g2 aF 7:=O (G (G (H jg))) J (by decide +kernel)
lemma rK:X mm aT 7:=U _ (H (G (H jg))) (Z (F (G (H jg))) m0)
lemma tO:T fV aT 9 []:=N (I (G (H jg))) (E rK J) (by decide +kernel)
lemma n9:X mk ac 4:=U _ (G (H (H jg))) (Z (F (G (G jb))) le)
lemma qw:X kQ ai 8:=O (H (H (H jg))) (E (Z (I (F (F jf))) n9) (E (Z (I (F (F jf))) le) J)) (by decide +kernel)
lemma tM:T fV ai 9 gO:=N (F (H (H jg))) (E qw J) (by decide +kernel)
lemma tK:T fV aE 9 gv:=rootFree_of_subRefuteFrom _ (Z (I (H (H jg))) pb)
lemma pe:X 27917289114 INP_ALL 5:=U _ (G (F (H jg))) (Y 1690 j6)
lemma qx:X 51539610672 aw 4:=U _ (H (F (H jg))) (Z (F (F (H jg))) n7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qy:X kS aM 8:=O (I (F (H jg))) (E (Y 3039 pe) (E (Z (G (I (H jg))) qx) J)) (by decide +kernel)
lemma tH:X 988286592 aA 8:=U _ (H (I (H jg))) (Z (F (I (H jg))) qy)
lemma tI:T fV aA 9 jZ:=N (I (I (H jg))) (E tH J) (by decide +kernel)
lemma oM:X mj INP_ALL 5:=U _ (G (G (F jg))) (Y 2714 kf)
lemma pT:X 27924103168 ac 4:=U _ (H (G (F jg))) (Z (I (F (G jb))) nJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tJ:T fV ac 9 gm:=N (F (G (F jg))) (E oL (E kD (E (Y 3583 j6) (E (Y 3583 oJ) (E (Y 3583 oM) (E (Y 3583 on) (E (Y 3583 nK) (E pQ (E le (E n7 (E nJ (E n9 (E pT (E (Y 3583 mV) (E (Y 3583 n5) J))))))))))))))) (by decide +kernel)
lemma tL:T fV ac 9 jZ:=B f9 (F (G (I jf))) tI (rootFree_reqMono (I (G (F jg))) tJ)
lemma tN:T fV ac 9 gv:=B f4 (G (H (I jf))) tK tL
lemma tP:T fV ac 9 gO:=B i1 (H (H (I jf))) tM tN
lemma tQ:T fV ac 9 []:=B gy (G (H (F jg))) tO tP
lemma pU:X fV ac 9:=subRefuteFrom_of_rootFree tQ
lemma tR:X j0 aq 9:=U _ (H (H (F jg))) (Z (F (H (F jg))) pU)
lemma uI:T f3 aq 11 fX:=N (I (H (F jg))) (E tR J) (by decide +kernel)
lemma pV:X kh ae 6:=U _ (G (F (F jg))) (Z (F (I (G jb))) lQ)
lemma tZ:T gl aK 8 []:=N (H (F (F jg))) (E (Z (F (F (F jg))) pV) (E (Z (F (F (F jg))) n4) J)) (by decide +kernel)
lemma tX:T gl aF 8 lY:=N (I (F (F jg))) (E (Z (G (I (F jg))) n4) (E (Z (G (I (F jg))) pV) (E (Y 3935 nK) (E (Y 3935 mV) J)))) (by decide +kernel)
lemma tV:T gl a5 8 gv:=N (I (F (F jg))) (E (Z (H (I (F jg))) n4) (E (Z (H (I (F jg))) pV) (E (Y 3959 nK) (E (Y 3959 mV) J)))) (by decide +kernel)
lemma tS:X kh aN 7:=U _ (F (I (F jg))) (Z (F (G (H jb))) oI)
lemma tT:T gl aN 8 f0:=N (I (I (F jg))) (E (Z (G (H (H jb))) n4) (E tS (E (Y 3951 nK) (E (Y 3951 mV) J)))) (by decide +kernel)
lemma tU:T gl ae 8 gm:=N (H (F (F jg))) (E pV (E n4 J)) (by decide +kernel)
lemma tW:T gl ae 8 f0:=B f4 (I (H (H jb))) tT tU
lemma tY:T gl ae 8 gv:=B f9 (G (G (I jg))) tV tW
lemma t0:T gl ae 8 lY:=B gy (H (G (I jg))) tX (rootFree_reqMono (F (G (I jg))) tY)
lemma t1:T gl ae 8 []:=B i1 (I (G (I jg))) tZ t0
lemma nB:X gl ae 8:=subRefuteFrom_of_rootFree t1
lemma qz:X kk ap 8:=U _ (G (H (I jg))) (Z (H (H (I jg))) nB)
lemma uG:T f3 ap 11 iO:=N (F (H (I jg))) (E qz J) (by decide +kernel)
lemma uE:T f3 ae 11 h7:=N (I (H (I jg))) (E nB J) (by decide +kernel)
lemma ou:X mn INP_ALL 5:=U _ (G (F (I jg))) (Y 2714 kf)
lemma ov:X 20719939584 INP_ALL 5:=U _ (H (F (I jg))) (Y 1690 j6)
lemma kL:X im INP_ALL 7:=O (F (F (I jg))) (E ou (E n8 (E ov J))) (by decide +kernel)
lemma nL:X lg INP_ALL 5:=U _ (I (F (I jg))) (Y 1690 j6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jc:((((((((((checkNodeS gx 36701696 sP gK jM 8792289 7 dh)&&(chkTr (unpackSw iL) kk gx ah a3))&&(a3.all (fun a=>ac.contains a)))&&(checkNodeS f8 j1 jE fZ 32 32 8 di))&&((((chkTr (unpackSw iL) kk gx aw aP)&&(chkTr (unpackSw iK) nW g1 INP_ALL bi))&&(chkTr (unpackSw iP) mo g1 INP_ALL bi))&&(chkTr (unpackSw jq) 53435633664 gA INP_ALL aL)))&&((((chkTr (unpackSw 0x6df0d955324d8413c774115f5d32c78d944d66305d4d71d17c534b71910159328d89f40760101f18d6a10a120f) oX gA INP_ALL aL)&&(checkNodeS f8 j1 jE fZ fY 37086697567 8 dj))&&(checkNodeS f8 j1 jE fZ lA 141537 8 dk))&&(checkNodeS f8 j1 jE fZ 0 0 8 [])))&&((((checkNodeS f8 j1 jE fZ jQ 579479648 8 dl)&&(checkNodeS f8 j1 jE fZ jM 9050274 8 dm))&&(hG.all (fun r=>[f9,gg,g0,f4,gy,ik].contains r)))&&(INP_ALL.all (fun a=>a==gg||ap.contains a))))&&(((((((INP_ALL.all (fun a=>a==gy||aw.contains a))&&(INP_ALL.all (fun a=>a==ik||ah.contains a)))&&(chkTr (unpackSw gB) nV f1 ad au))&&(chkTr (unpackSw 0x6d80de55224c8463e47521585e48d26540544ce7ce71711759189161301348d78d69509550f80f) 10652160 gX ad aC))&&((((checkNodeS lX 539368000 159416320 4294967295 lA 141472 7 dn)&&(chkTr (unpackSw gB) 562434048 gX ad aC))&&(checkNodeS f5 jR jS fZ kA kB 9 bU))&&(ak.all (fun a=>ad.contains a))))&&((((an.all (fun a=>ad.contains a))&&(aU.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0xdd55a25e85b3d914b5c88c94470577d535388340178f) f5 f5 al bH))&&(ad.all (fun a=>a==f4||aI.contains a))))&&((((ad.all (fun a=>a==f9||aU.contains a))&&(ad.all (fun a=>a==i1||an.contains a)))&&(ad.all (fun a=>a==ik||ak.contains a)))&&(checkNodeS fV iX iY fM jr 0x8e28a49208a2 8 dp))))&&(((((((checkNodeS fV iX iY fM jT sR 8 dq)&&(checkNodeS fV iX iY fM jT sR 8 dr))&&(checkNodeS fV iX iY fM jr 0x8e28a49218a2 8 ds))&&(gF.all (fun r=>[gg,gT,fY].contains r)))&&((((INP_ALL.all (fun a=>a==fY||ad.contains a))&&(jy.all (fun r=>[fY,gT].contains r)))&&(INP_ALL.all (fun a=>a==gT||ac.contains a)))&&(chkTr (unpackSw 0x6d10dd56324b8453d77521525e48d264e04e4e07ce71711159189160d00d49f78d68f08f52180f) mq f1 INP_ALL a2)))&&((((chkTr (unpackSw iP) mo g1 ad bk)&&(chkTr (unpackSw 0x6d40c255a24e8603c87531415d92cd8df44771910159328789f40d61318d69520f) 11998638080 g1 INP_ALL bi))&&(chkTr (unpackSw kW) kX f8 INP_ALL bq))&&(chkTr (unpackSw kT) j0 fV INP_ALL bV)))&&((((chkTr (unpackSw kP) jY fV INP_ALL bV)&&(checkNodeS f3 iC iD fT j2 0x8a28a48e49659659648a18a28e4 11 dt))&&(checkNodeS f5 jR jS fZ hI 0x249248a28a28a2861 8 du))&&(checkNodeS f3 iC iD fT j2 0x8a28a49249659659648628a28e4 11 dv))))&&(((((((checkNodeS f3 iC iD fT 0x20820820820820820820820820820 0x228a28a49249659659648a28a28e4 11 dw)&&(checkNodeS f3 iC iD fT j2 0x8a28a49249659659648a28a28e4 11 dx))&&(gr.all (fun r=>[gy,gT,fY,js,gg,g0,f4,f9,i1,ik].contains r)))&&(INP_ALL.all (fun a=>a==js||ae.contains a)))&&((((INP_ALL.all (fun a=>a==i1||af.contains a))&&(chkTr (unpackSw h9) 63366479611 f3 INP_ALL ax))&&(chkTr (unpackSw jn) nS gx aq a3))&&(chkTr (unpackSw 0x6d90c154725385f3cd7591415d32c78df44d4c871b1035892958a140f487) 119275968 gA INP_ALL aL)))&&((((chkTr (unpackSw 0x6dd0d754b2638453d175d14b5e32c58d745165b0554c91e17c334f1235a32a361b0094a118379530f0a1521221) mr li aY bF)&&(checkNodeS kY 17214735424 7873233280 fZ jM 9058529 9 dy))&&(aY.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x6e00c255424e85a3c875f1415d32cd8d94476630454d71d17dd34b71910159328789f40d62100349518f79b309) ms kY az bt)))&&((((bt.all (fun a=>aY.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma nC:X gx ac 7:=O (G (G (G jc))) (E (Y 3583 j6) (E (Y 3583 mV) (E oH (E (Y 3583 nL) J)))) (by decide +kernel)
lemma pf:X kk ah 7:=U _ (H (G (G jc))) (Z (F (G (G jc))) nC)
lemma ue:T f8 ah 8 []:=N (I (G (G jc))) (E pf J) (by decide +kernel)
lemma qA:X kk aw 8:=U _ (G (H (G jc))) (Z (H (F (H jb))) mT)
lemma mS:X nW INP_ALL 6:=U _ (H (H (G jc))) (Y 2746 kN)
lemma ma:X mo INP_ALL 6:=U _ (F (H (G jc))) (Y 2746 kN)
lemma mb:X 53435633664 INP_ALL 5:=U _ (I (H (G jc))) (Y 1690 j6)
lemma nM:X oX INP_ALL 5:=U _ (G (F (G jc))) (Y 1690 j6)
lemma uc:T f8 aw 8 gt:=N (H (F (G jc))) (E qA (E (Y 4063 mS) (E (Y 4063 ma) (E (Y 4063 lD) (E (Y 4063 mb) (E (Y 4063 nM) J)))))) (by decide +kernel)
lemma ua:T f8 al 8 h8:=N (F (F (G jc))) (E (Y 4079 mS) (E pa (E (Y 4079 mb) J))) (by decide +kernel)
lemma t8:T f8 aq 8 jO:=N (I (F (G jc))) J (by decide +kernel)
lemma t6:T f8 ap 8 i0:=N (I (F (G jc))) J (by decide +kernel)
lemma t4:T f8 ao 8 ie:=N (G (I (G jc))) (E qv (E (Y 4087 ma) (E (Y 4087 lD) (E (Y 4087 mb) (E (Y 4087 nM) J))))) (by decide +kernel)
lemma t5:T f8 INP_ALL 8 hG:=N (H (I (G jc))) (E mb (E lD (E mS (E nM J)))) (by decide +kernel)
lemma t7:T f8 INP_ALL 8 ie:=B f9 (I (H (G jg))) t4 (rootFree_reqMono (F (I (G jc))) t5)
lemma t9:T f8 INP_ALL 8 i0:=B gg (I (I (G jc))) t6 t7
lemma ub:T f8 INP_ALL 8 jO:=B g0 (F (H (G jg))) t8 t9
lemma ud:T f8 INP_ALL 8 h8:=B f4 (G (H (G jg))) ua ub
lemma uf:T f8 INP_ALL 8 gt:=B gy (G (G (H jc))) uc ud
lemma ug:T f8 INP_ALL 8 []:=B ik (H (G (H jc))) ue uf
lemma kI:X f8 INP_ALL 8:=subRefuteFrom_of_rootFree ug
lemma m1:X nV ad 6:=U _ (F (G (H jc))) (Z (H (H (G jb))) kD)
lemma oa:X 10652160 ad 4:=U _ (I (G (H jc))) (Z (F (G (G jb))) le)
lemma nh:X lX ad 7:=O (G (H (H jc))) (E m1 (E oa (E mU J))) (by decide +kernel)
lemma nD:X 562434048 ad 4:=U _ (H (H (H jc))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un:T f5 ak 9 []:=N (F (H (H jc))) (E (Z (I (H (H jc))) nh) (E (Y 2043 kO) (E (Z (I (H (H jc))) m1) (E (Y 2043 kf) (E (Y 2043 lR) (E (Y 2043 mR) (E (Y 2043 mX) (E (Y 2043 nA) (E (Z (I (H (H jc))) mU) (E (Z (I (H (H jc))) oa) (E (Z (I (H (H jc))) nD) (E (Y 2043 mQ) (E (Y 2043 lS) (E (Y 2043 l9) J)))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ul:T f5 an 9 gt:=N (F (H (H jc))) (E (Z (G (F (H jc))) nh) (E (Y 2045 kO) (E (Z (G (F (H jc))) m1) (E (Y 2045 kf) (E (Y 2045 lR) (E (Y 2045 mR) (E (Y 2045 mX) (E (Y 2045 nA) (E (Z (G (F (H jc))) mU) (E (Z (G (F (H jc))) oa) (E (Z (G (F (H jc))) nD) (E (Y 2045 mQ) (E (Y 2045 lS) (E (Y 2045 l9) J)))))))))))))) (by decide +kernel)
lemma uj:T f5 aU 9 gb:=rootFree_of_subRefuteFrom _ (Z (H (F (H jc))) pS)
lemma qB:X f5 al 9:=U _ (F (F (H jc))) (Z (G (F (I jf))) pR)
lemma uh:T f5 aI 9 f2:=rootFree_of_subRefuteFrom _ (Z (I (F (F jb))) qB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ui:T f5 ad 9 fX:=N (F (H (H jc))) (E nh (E (Y 2047 kO) (E m1 (E (Y 2047 kf) (E (Y 2047 lR) (E (Y 2047 mR) (E (Y 2047 mX) (E (Y 2047 nA) (E mU (E oa (E nD (E (Y 2047 mQ) (E (Y 2047 lS) (E (Y 2047 l9) J)))))))))))))) (by decide +kernel)
lemma uk:T f5 ad 9 f2:=B f4 (I (F (H jc))) uh ui
lemma um:T f5 ad 9 gb:=B f9 (G (I (H jc))) uj uk
lemma uo:T f5 ad 9 gt:=B i1 (H (I (H jc))) ul um
lemma up:T f5 ad 9 []:=B ik (F (I (H jc))) un uo
lemma ob:X f5 ad 9:=subRefuteFrom_of_rootFree up
lemma uv:T fV ac 8 []:=N (I (I (H jc))) (E (Y 3583 j6) (E (Y 3583 kf) (E oL (E (Y 3583 mQ) (E (Y 3583 n5) (E (Y 3583 oM) (E (Y 3583 oJ) (E (Y 3583 nK) J)))))))) (by decide +kernel)
lemma ut:T fV ad 8 om:=N (G (G (F jc))) (E (Y 2047 j6) (E (Y 2047 kf) (E (Y 2047 kN) (E (Y 2047 mQ) (E (Y 2047 n5) (E (Y 2047 oM) (E (Y 2047 oJ) (E (Y 2047 nK) (E mU J))))))))) (by decide +kernel)
lemma uq:T fV ap 8 jy:=N (H (G (F jc))) (E (Y 3071 j6) (E (Y 3071 kf) (E (Y 3071 kN) (E (Y 3071 mQ) (E (Y 3071 n5) (E (Y 3071 oM) (E (Y 3071 oJ) (E (Y 3071 nK) (E qn J))))))))) (by decide +kernel)
lemma ur:T fV INP_ALL 8 gF:=N (F (G (F jc))) (E j6 (E kf (E kN (E mQ (E n5 (E oM (E oJ (E nK J)))))))) (by decide +kernel)
lemma uu:T fV INP_ALL 8 jy:=B gg (I (I (G jc))) uq (rootFree_reqMono (I (G (F jc))) ur)
lemma uw:T fV INP_ALL 8 om:=B fY (G (H (F jc))) ut (rootFree_reqMono (H (H (F jc))) uu)
lemma ux:T fV INP_ALL 8 []:=B gT (F (H (F jc))) uv uw
lemma md:X fV INP_ALL 8:=subRefuteFrom_of_rootFree ux
lemma pW:X mq INP_ALL 5:=U _ (I (H (F jc))) (Y 2714 kf)
lemma pg:X mo ad 7:=U _ (G (F (F jc))) (Z (F (F (G jg))) oL)
lemma nN:X 11998638080 INP_ALL 6:=U _ (H (F (F jc))) (Y 2746 kN)
lemma me:X kX INP_ALL 8:=U _ (F (F (F jc))) (Y 3708 kI)
lemma mf:X j0 INP_ALL 8:=U _ (I (F (F jc))) (Y 3770 md)
lemma m2:X jY INP_ALL 8:=U _ (G (I (F jc))) (Y 3770 md)
lemma uC:T f3 ad 11 g5:=N (H (I (F jc))) (E (Y 2047 kN) (E (Y 2047 kL) (E (Y 2047 kI) (E (Y 2047 lE) (E ob (E (Y 2047 md) (E (Y 2047 kO) (E (Y 2047 mb) (E (Y 2047 mX) (E (Y 2047 pW) (E (Y 2047 nA) (E (Y 2047 kf) (E (Y 2047 lz) (E pg (E (Y 2047 nN) (E (Y 2047 me) (E (Y 2047 mf) (E (Y 2047 m2) J)))))))))))))))))) (by decide +kernel)
lemma nE:X f5 INP_ALL 8:=O (F (I (F jc))) (E kO (E lz (E kf (E lR (E mR (E lD (E mX (E nA (E mQ (E lS (E l9 J))))))))))) (by decide +kernel)
lemma uA:T f3 ac 11 gP:=N (I (I (F jc))) (E (Y 3583 kN) (E (Y 3583 kL) (E (Y 3583 kI) (E (Y 3583 lE) (E (Y 3583 nE) (E pU (E (Y 3583 kO) (E (Y 3583 mb) (E (Y 3583 mX) (E (Y 3583 pW) (E (Y 3583 nA) (E (Y 3583 kf) (E (Y 3583 lz) (E (Y 3583 ma) (E (Y 3583 nN) (E (Y 3583 me) (E (Y 3583 mf) (E (Y 3583 m2) J)))))))))))))))))) (by decide +kernel)
lemma uy:T f3 aw 11 gE:=N (G (G (I jc))) (E (Y 4063 kN) (E (Y 4063 kL) (E (Y 4063 kI) (E (Y 4063 lE) (E (Y 4063 nE) (E (Y 4063 md) (E (Y 4063 kO) (E (Y 4063 mb) (E (Y 4063 mX) (E (Y 4063 pW) (E (Y 4063 nA) (E (Y 4063 kf) (E (Y 4063 lz) (E (Y 4063 ma) (E (Y 4063 nN) (E (Y 4063 me) (E (Y 4063 mf) (E (Y 4063 m2) (E qA J))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uz:T f3 INP_ALL 11 gr:=N (H (G (I jc))) (E kN (E kL (E kI (E lE (E nE (E md (E kO (E mb (E mX (E pW (E nA (E kf (E lz (E ma (E nN (E me (E mf (E m2 J)))))))))))))))))) (by decide +kernel)
lemma uB:T f3 INP_ALL 11 gE:=B gy (G (G (H jc))) uy (rootFree_reqMono (F (G (I jc))) uz)
lemma uD:T f3 INP_ALL 11 gP:=B gT (F (H (F jc))) uA uB
lemma uF:T f3 INP_ALL 11 g5:=B fY (G (H (F jc))) uC uD
lemma uH:T f3 INP_ALL 11 h7:=B js (I (G (I jc))) uE uF
lemma uJ:T f3 INP_ALL 11 iO:=B gg (I (I (G jc))) uG uH
lemma uL:T f3 INP_ALL 11 fX:=B g0 (F (H (G jg))) uI uJ
lemma uN:T f3 INP_ALL 11 f2:=B f4 (G (H (G jg))) uK uL
lemma uQ:T f3 INP_ALL 11 gb:=B f9 (I (H (G jg))) uM uN
lemma uS:T f3 INP_ALL 11 gt:=B i1 (G (H (I jc))) uO uQ
lemma uT:T f3 INP_ALL 11 []:=B ik (H (G (H jc))) uR uS
lemma m3:X f3 INP_ALL 11:=subRefuteFrom_of_rootFree uT
lemma nn:X 63366479611 INP_ALL 11:=U _ (H (H (I jc))) (Y 3838 m3)
lemma uU:X nS aq 7:=U _ (F (H (I jc))) (Z (F (G (G jc))) nC)
lemma pX:X 119275968 INP_ALL 5:=U _ (I (H (I jc))) (Y 1690 j6)
lemma uV:X mr aY 6:=U _ (G (F (I jc))) (Z (G (F (I jb))) qm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qC:X kY aY 9:=O (H (F (I jc))) (E (Z (F (F (I jc))) uU) (E (Y 4029 pX) (E (Y 4029 ot) (E uV J)))) (by decide +kernel)
lemma rL:X ms az 9:=U _ (I (F (I jc))) (Z (G (I (I jc))) qC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jh:((((((((((checkNodeS fP gn gp fO 32 33 11 dz)&&(chkTr (unpackSw 0x6e00c255424e85a3c87611435d52cf8db4496630454d71d17dd34b71b1035952898a140f61f18d6a120f) f8 kY aB bt))&&(checkNodeS fP gn gp fO 32 33 11 dA))&&(checkNodeS fP gn gp fO 32 34 11 bT))&&((((aW.all (fun a=>ap.contains a))&&(chkTr (unpackSw gC) nX f1 ad au))&&(chkTr (unpackSw iw) lL f1 ad au))&&(chkTr (unpackSw 0x6d90c755324d85f3c114c2d265904d4d31c17df34771910159328789f40d61b00949518f7a130308f20f) nY lX ad cc)))&&((((cc.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6d80c655e25284c3e47551435db2cf8c94616550434db1c97e134f71b10359528f88942161500349b1a178f309) 749912064 f1 INP_ALL a2))&&(checkNodeS i4 nZ 226525193 fM jQ 595994786 9 dB))&&(checkNodeS nf nZ 499220505 fU 32 32 10 cd)))&&((((checkNodeS fP gn gp fO 32 32 11 bW)&&(chkTr (unpackSw 0x6dd0d75632458513cb75a1545e02c28ce44865d0634d11d77cb34510b58b29189101349f19f78d09552122180f) 60144451584 g2 aV aO))&&(checkNodeS fP gn gp fO 32 35 11 dC))&&(chkTr (unpackSw h9) 61218459705 f8 INP_ALL bq)))&&(((((((chkTr (unpackSw 0x61b0034951897a130f) ms f8 INP_ALL bq)&&(checkNodeS lm 3429956 4292889 fM jK 2147 8 dD))&&(checkNodeS lm 3429956 4292889 fM 32 35 8 dE))&&(chkTr (unpackSw 0x6c25432468453c17485c98cb4476600454e11cb7e335f72359b41961f48f6a1) i4 lm ah bL))&&((((bL.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0xca25014c2d20481ce10b29161b00949518f7a130308f20f) mt f8 INP_ALL bq))&&(chkTr (unpackSw 0x6d90c755324d85f3c114c2d265904d4d31c17df34710b29161b00949518f7a130308920f) jF f8 INP_ALL bq))&&(chkTr (unpackSw i8) mu gx ah a3)))&&((((chkTr (unpackSw iA) mv gx ah a3)&&(chkTr (unpackSw 0x6d80d42558573d375214e5d32cf8d144d64d04d4d31db7dd35971910d59328388d40160f01b49518978330908f221) 1022607360 g1 INP_ALL bi))&&(chkTr (unpackSw 0x6d90d955a25e85d3db74d15b5ce2d28d144f6530531ce7d735570710d59528f88f40960119b78d30368380f) nY lW INP_ALL bS))&&(chkTr (unpackSw gC) 47994372140 g1 INP_ALL bi)))&&((((chkTr (unpackSw 0x6d80d65532558573d47461535c12c38c54426530414d91db7dd35370311558728988941b61500749f1a17893036a109520f) 903086133 g1 INP_ALL bi)&&(chkTr (unpackSw 0x6d80d42538573d575214e5d52cd8d144f64e1c17c534370f10359529988f41b60d78d30980f) 15175737 g1 INP_ALL bi))&&(chkTr (unpackSw 0x6e10db5432558493cf7641645e42e466305d4c51d77cb35170912159b28389540f6030154891a179b30f) iW gA INP_ALL aL))&&(chkTr (unpackSw gC) nX f1 INP_ALL a2))))&&(((((((chkTr (unpackSw 0x6e40c655e2528583cc7585e46630454dd1d17d734b72110359b28f89540961b00349518f7a13096a1521) 56707203072 gA INP_ALL aL)&&(chkTr (unpackSw 0x6e40d855e24684c3d274c14c5e42e46630574dd1c57cb35172111559b28388940f60302148919b79530f695089509221) mw gA INP_ALL aL))&&(chkTr (unpackSw 0x6e10db54324f8553c97551615db2c98c344f66305d4c51d17d734b71f11958128d8934076030154a118f79b3096950a1) mx gA INP_ALL aL))&&(chkTr (unpackSw iw) lL f1 INP_ALL a2))&&((((chkTr (unpackSw 0x6e40de5462528583cc75816466305d4c51d17d734b71f11958128d89340760101349f18d6a10a152120f) 52613550129 gA INP_ALL aL)&&(chkTr (unpackSw 0x6e10db5432558493cf7491615db2c38d544f66305d4c51d77cb35171f11958129388740d6150094a119b78330f6a10a1521221) 22554083349 gA INP_ALL aL))&&(chkTr (unpackSw 0x6e10db54f2558433c97641645d22d266305d4d11d77c534b70312158928f89b41562101b48f1957833096830a150920f) 30072225792 gA INP_ALL aL))&&(checkNodeS fP gn gp fO iF 0x9e59659659659659659659249249249238e38a28a28a2 11 dF)))&&((((ah.all (fun a=>a==gT||aV.contains a))&&(ah.all (fun a=>a==fY||ak.contains a)))&&(ah.all (fun a=>a==gg||aW.contains a)))&&(ah.all (fun a=>a==g0||aB.contains a))))&&((((ah.all (fun a=>a==gI||az.contains a))&&(chkTr (unpackSw 0x6dd0d756324b8453d175d1635c52cb8d74516590534df1c77c134d01f49f095521) 52626194481 g2 aR aO))&&(checkNodeS fP gn gp fO 32 35 11 dG))&&(chkTr (unpackSw 0x6e00c855424285a3ce75f1475d32c18d944d66304b4d71c57dd35171910159328789f40d62100949518379b30f) mt kY ax bt))))&&(((((((checkNodeS fP gn gp fO 32 33 11 dH)&&(chkTr (unpackSw 0x6dd0d756324b8453d175a1545e02c88c244e65d0634c51cb7d73511175a301349f095521) my g2 ay aO))&&(checkNodeS fP gn gp fO 32 35 11 dI))&&(checkNodeS fP gn gp fO 32 33 11 cd))&&((((ar.all (fun a=>ad.contains a))&&(chkTr (unpackSw iR) kl gx ap aP))&&(checkNodeS fP gn gp fO 32 34 11 bX))&&(a8.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw km) mz gx aj a3)&&(chkTr (unpackSw 0x6c40c25462438453c17461542d58d74536421db7dd35970311b59528988940761b0034951a178930968320f) oY gX aj aC))&&(chkTr (unpackSw 0x6c40c25462458413c37461542d78d34556421dd7d935b7011195932a389f42119f309683221) 42960158760 jP aj aZ))&&(chkTr (unpackSw 0x6c15462438423c57532d58d44576590414d31db7d935d70710359528989b40961f1a131b20f) 9699365 gX aj aC)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma va:T fP az 11 []:=N (G (G (G jh))) (E rL J) (by decide +kernel)
lemma uW:X f8 aB 9:=U _ (H (G (G jh))) (Z (G (I (I jc))) qC)
lemma u8:T fP aB 11 gG:=N (F (G (G jh))) (E uW J) (by decide +kernel)
lemma u6:T fP aW 11 ge:=N (I (G (G jh))) (E (Z (G (H (G jh))) qz) J) (by decide +kernel)
lemma oc:X nX ad 6:=U _ (H (H (G jh))) (Z (H (H (G jb))) kD)
lemma oN:X lL ad 6:=U _ (F (H (G jh))) (Z (H (H (G jb))) kD)
lemma nO:X nY ad 7:=U _ (I (H (G jh))) (Z (G (F (G jh))) nh)
lemma lF:X 749912064 INP_ALL 5:=U _ (H (F (G jh))) (Y 2714 kf)
lemma ni:X i4 ad 9:=O (F (F (G jh))) (E oc (E m1 (E oN (E nO (E (Y 2047 lF) J))))) (by decide +kernel)
lemma ph:X nf ad 10:=O (I (F (G jh))) (E ni J) (by decide +kernel)
lemma u4:T fP ak 11 f7:=N (G (I (G jh))) (E (Z (I (H (H jc))) ph) J) (by decide +kernel)
lemma uX:X 60144451584 aV 7:=U _ (H (I (G jh))) (Z (F (G (H jg))) m0)
lemma u2:T fP aV 11 gh:=N (F (I (G jh))) (E uX J) (by decide +kernel)
lemma lT:X 61218459705 INP_ALL 8:=U _ (I (I (G jh))) (Y 3708 kI)
lemma mg:X ms INP_ALL 8:=U _ (G (G (H jh))) (Y 3708 kI)
lemma uY:T lm aB 8 []:=N (H (G (H jh))) (E (Z (G (I (I jb))) pP) (E rE J)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uZ:T lm aq 8 gt:=N (F (G (H jh))) (E pP J) (by decide +kernel)
lemma u0:T lm aq 8 []:=B ik (I (I (G jf))) uY uZ
lemma rM:X lm aq 8:=subRefuteFrom_of_rootFree u0
lemma qD:X i4 ah 8:=U _ (I (G (H jh))) (Z (G (H (H jh))) rM)
lemma lN:X mt INP_ALL 8:=U _ (H (H (H jh))) (Y 3708 kI)
lemma lO:X jF INP_ALL 8:=U _ (F (H (H jh))) (Y 3708 kI)
lemma pY:X mu ah 7:=U _ (I (H (H jh))) (Z (F (G (G jc))) nC)
lemma pZ:X mv ah 7:=U _ (G (F (H jh))) (Z (F (G (G jc))) nC)
lemma nj:X 1022607360 INP_ALL 6:=U _ (H (F (H jh))) (Y 2746 kN)
lemma od:X nY INP_ALL 6:=U _ (F (F (H jh))) (Y 2774 kO)
lemma nP:X 47994372140 INP_ALL 6:=U _ (I (F (H jh))) (Y 2746 kN)
lemma oe:X 903086133 INP_ALL 6:=U _ (G (I (H jh))) (Y 2746 kN)
lemma og:X 15175737 INP_ALL 6:=U _ (H (I (H jh))) (Y 2746 kN)
lemma lU:X iW INP_ALL 5:=U _ (F (I (H jh))) (Y 1690 j6)
lemma ow:X nX INP_ALL 5:=U _ (I (I (H jh))) (Y 2714 kf)
lemma ox:X 56707203072 INP_ALL 5:=U _ (G (G (F jh))) (Y 1690 j6)
lemma oh:X mw INP_ALL 5:=U _ (H (G (F jh))) (Y 1690 j6)
lemma oy:X mx INP_ALL 5:=U _ (F (G (F jh))) (Y 1690 j6)
lemma pj:X lL INP_ALL 5:=U _ (I (G (F jh))) (Y 2714 kf)
lemma oO:X 52613550129 INP_ALL 5:=U _ (G (H (F jh))) (Y 1690 j6)
lemma oP:X 22554083349 INP_ALL 5:=U _ (H (H (F jh))) (Y 1690 j6)
lemma pk:X 30072225792 INP_ALL 5:=U _ (F (H (F jh))) (Y 1690 j6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u3:T fP ah 11 gH:=N (I (H (F jh))) (E (Y 4091 kI) (E (Y 4091 lT) (E (Y 4091 mg) (E qD (E (Y 4091 lN) (E (Y 4091 lO) (E pf (E pY (E pZ (E (Y 4091 nj) (E (Y 4091 mS) (E (Y 4091 ma) (E (Y 4091 od) (E (Y 4091 nP) (E (Y 4091 oe) (E (Y 4091 og) (E (Y 4091 lD) (E (Y 4091 lF) (E (Y 4091 mb) (E (Y 4091 nM) (E (Y 4091 lU) (E (Y 4091 ow) (E (Y 4091 ox) (E (Y 4091 oh) (E (Y 4091 oy) (E (Y 4091 pj) (E (Y 4091 oO) (E (Y 4091 oP) (E (Y 4091 pk) (E (Y 4091 lC) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma u5:T fP ah 11 gh:=B gT (G (F (F jh))) u2 u3
lemma u7:T fP ah 11 f7:=B fY (H (F (F jh))) u4 u5
lemma u9:T fP ah 11 ge:=B gg (F (F (F jh))) u6 u7
lemma vb:T fP ah 11 gG:=B g0 (I (F (F jh))) u8 u9
lemma rN:T fP ah 11 []:=B gI (G (I (F jh))) va vb
lemma q3:X fP ah 11:=subRefuteFrom_of_rootFree rN
lemma rO:X 52626194481 aR 7:=U _ (H (I (F jh))) (Z (F (G (H jg))) m0)
lemma vk:T fP aR 11 gt:=N (F (I (F jh))) (E rO J) (by decide +kernel)
lemma rP:X mt ax 9:=U _ (I (I (F jh))) (Z (G (I (I jc))) qC)
lemma vi:T fP ax 11 lw:=N (G (G (I jh))) (E rP J) (by decide +kernel)
lemma rQ:X my ay 7:=U _ (H (G (I jh))) (Z (F (G (H jg))) m0)
lemma vg:T fP ay 11 iQ:=N (F (G (I jh))) (E rQ J) (by decide +kernel)
lemma ve:T fP ar 11 i2:=N (I (G (I jh))) (E (Z (G (H (I jh))) ni) J) (by decide +kernel)
lemma qE:X kl ap 8:=U _ (H (H (I jh))) (Z (H (F (H jb))) mT)
lemma vc:T fP a8 11 gQ:=N (F (H (I jh))) (E (Z (I (H (I jh))) qE) J) (by decide +kernel)
lemma qF:X mz aj 7:=U _ (G (F (I jh))) (Z (F (G (G jc))) nC)
lemma pl:X oY aj 4:=U _ (H (F (I jh))) (Z (F (G (G jb))) le)
lemma p0:X 42960158760 aj 4:=U _ (F (F (I jh))) (Z (I (F (G jb))) nJ)
lemma rR:X 9699365 aj 4:=U _ (I (F (I jh))) (Z (F (G (G jb))) le)
abbrev oz:List St:=(Rq fP gn dR INP_ALL gU fO 0x820820820820820820820820820820820820820 0x9e59659659659659659659249249249228a28a2 11).flatMap (kidsL fP fO 0x820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vD:(Rq fP gn dR INP_ALL gU fO 0x820820820820820820820820820820820820820 0x9e59659659659659659659249249249228a28a2 11).all (fun s=>!isGoalW gn s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vC:(oz.take 45).all (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vB:((oz.drop 45).take 47).all (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vA:((oz.drop 92).take 32).all (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vz:(oz.drop 124).all (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ji:((((((((((checkNodeS fP gn gp fO iF 0x9e69a69659659659659659659649249249248e28a28a2 11 dJ)&&(aj.all (fun a=>a==gg||a8.contains a)))&&(g8.all (fun r=>[gg,gT,fY,g0,gI,ik].contains r)))&&(aj.all (fun a=>a==fY||ar.contains a)))&&((((gQ.all (fun r=>[fY,gT,g0,gI,ik].contains r))&&(aj.all (fun a=>a==gT||ay.contains a)))&&(aj.all (fun a=>a==gI||ax.contains a)))&&(iQ.all (fun r=>[gI,g0,ik].contains r))))&&((((aj.all (fun a=>a==g0||aR.contains a))&&(chkTr (unpackSw 0x6c50d756324b85d3d17571635dd2cb8c54516430554e11c97db34f7231235a361502149b18978330f6a10a1521) mA g2 a4 aO))&&(checkNodeS fP gn gp fO 32 35 11 dK))&&(chkTr (unpackSw 0x6c50d756324b85d3d17571635dd2cb8c54516410534df1c77d934d7231235a361301f683095521) mB g2 bj aO)))&&((((checkNodeS fP gn gp fO 32 35 11 dL)&&(bl.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x6c50d756324b85d3d17421545e02c88da44e6570634dd1cb7c535160101349f683095521) mm g2 aE aO))&&(checkNodeS fP gn gp fO 32 35 11 bJ)))&&(((((((checkNodeS fP gn gp fO kE 0x279a59659659659659659659249249249228a28a2 11 dM)&&(al.all (fun a=>a==gT||aE.contains a)))&&(al.all (fun a=>a==gg||bl.contains a)))&&(al.all (fun a=>a==g0||bj.contains a)))&&((((al.all (fun a=>a==gI||a4.contains a))&&(chkTr (unpackSw 0x6d80cc55e2468643d27551495db2c38e144f6530474d91c17df34d71510959b2838a140f) 40358903845 g1 ad bk))&&(checkNodeS oZ nZ 48544907273 fU hI 0x269648e38e38a28a0 10 dN))&&(chkTr (unpackSw iI) nf oZ ao ce)))&&((((ce.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6c50c25462438423c175d15a5dd2db8c54596630604c51e135f71729541361502149b18978330920f) kl gl aw aX))&&(chkTr (unpackSw iA) mv gx aw aP))&&(checkNodeS fP gn gp fO jK 2210 11 dO)))&&((((chkTr (unpackSw 0x6c70d954d25385f3c174815a5ce2d48e044264b05d4d11d77e334571310758128d89f41960901b48f1957a130368908950f20f) i4 lm ag bL)&&(chkTr (unpackSw iR) kl gx ag a3))&&(chkTr (unpackSw 0x6e10db5432558493cf7491615db2c38d544f66305d4c51d77cb35171f11958129388740d61300749f19f695089521221) mC gx ag a3))&&(chkTr (unpackSw 0x6db0c95552438613cf14c65b0434d51c97e134f71b1095952838a140f61b0034951897a130f089) 613416996 gX ag aC))))&&(((((((checkNodeS fP gn gp fO iF 0x9e69659659659659659659649249249248e38a28a28a2 11 dP)&&(checkNodeS fP gn gp fO 32 32 11 dQ))&&(checkNodeS fP gn gp fO 0x820820820820820820820820820820820820820 0x9e59659659659659659659249249249228a28a2 11 dR))&&(gU.all (fun r=>[gg,fY,gI,f4,63,f9,gy,ik].contains r)))&&((((INP_ALL.all (fun a=>a==gI||ag.contains a))&&(hE.all (fun r=>[gy,f4,63,f9,ik].contains r)))&&(iM.all (fun r=>[f9,f4,63,ik].contains r)))&&(INP_ALL.all (fun a=>a==63||aj.contains a))))&&((((chkTr (unpackSw kW) 33814343711 fP INP_ALL aK)&&(chkTr (unpackSw iS) jX jX aA a7))&&(checkNodeS g4 lM ln fM 32 32 9 cf))&&(chkTr (unpackSw 0x6db0e15432558493cf1645e42e465d0634c51d77cb35171b1095a128389540f01f49f19f) li h5 ay aS)))&&((((checkNodeS g4 lM ln fM 32 33 9 dS)&&(chkTr (unpackSw 0x6d40d85552558573d37425c32c38c54414db1db7dd35971b10358929589540761b0034a118979531550f221) gx gl al aX))&&(checkNodeS g4 lM ln fM 32 32 9 dT))&&(chkTr (unpackSw iT) rr gX ac aC))))&&(((((((chkTr (unpackSw 0x6c474215a5d42c88e044e705601683) 6815770 jP ac aZ)&&(chkTr (unpackSw jz) li f1 ac au))&&(chkTr (unpackSw 0x49630a0107841a261c5163a208a81020469c5d744b1518c52e375d59440810e8822a071a3c40e284a3420607c8) rs oX INP_ALL dU))&&(chkTr (unpackSw 0x6c90cc54b8483c77551585d72cb8d44536430574c51cb7d734171b11559b28988341962101548318979b31b68f521) rt f1 af au))&&((((checkNodeS g4 lM ln fM jT 9726456566270050 9 dV)&&(ai.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x6da0de55925a85d3db7601645df2dd8e34616420634c11e07c53437055872a340960101f19f3156830a1221) jX im INP_ALL bn))&&(chkTr (unpackSw 0x6de0e455225884c3c675d1635d12d78cb4450604ce1ce7ce1175a32a389161b02148f19578930308950920f80f) lp im INP_ALL bn)))&&((((chkTr (unpackSw 0x6c90db5432558613cf7551495db2c38e144f64b05d4c51d77e335170311558929b8a140f60901b4831957a130f695089) rt f1 INP_ALL a2)&&(chkTr (unpackSw 0x6c80d455a2428603ce74215a5c82d48e044e64b0574dd1c57e335170911559b2838a140f60901549b1837a130f683509) n0 gA INP_ALL aL))&&(chkTr (unpackSw jz) 3670030 kx ac bg))&&(checkNodeS g4 lM ln fM kc 0x259249248e38e38e28a1861 9 dW)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd:T fP aj 11 g8:=N (G (G (G ji))) (E (Y 4094 kI) (E (Y 4094 lT) (E (Y 4094 mg) (E (Y 4094 lN) (E (Y 4094 lO) (E qF (E (Y 4094 nj) (E (Y 4094 mS) (E (Y 4094 ma) (E (Y 4094 od) (E (Y 4094 nP) (E (Y 4094 oe) (E (Y 4094 og) (E (Y 4094 lD) (E (Y 4094 lF) (E (Y 4094 mb) (E (Y 4094 nM) (E (Y 4094 lU) (E (Y 4094 ow) (E (Y 4094 ox) (E (Y 4094 oh) (E (Y 4094 oy) (E (Y 4094 pj) (E (Y 4094 oO) (E (Y 4094 oP) (E (Y 4094 pk) (E pl (E p0 (E rR (E (Y 4094 lC) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma vf:T fP aj 11 gQ:=B gg (H (G (G ji))) vc (rootFree_reqMono (F (G (G ji))) vd)
lemma vh:T fP aj 11 i2:=B fY (I (G (G ji))) ve (rootFree_reqMono (G (H (G ji))) vf)
lemma vj:T fP aj 11 iQ:=B gT (H (H (G ji))) vg vh
lemma vl:T fP aj 11 lw:=B gI (F (H (G ji))) vi (rootFree_reqMono (I (H (G ji))) vj)
lemma vR:T fP aj 11 gt:=B g0 (G (F (G ji))) vk vl
lemma vm:X mA a4 7:=U _ (H (F (G ji))) (Z (F (G (H jg))) m0)
lemma vw:T fP a4 11 []:=N (F (F (G ji))) (E vm J) (by decide +kernel)
lemma vn:X mB bj 7:=U _ (I (F (G ji))) (Z (F (G (H jg))) m0)
lemma vu:T fP bj 11 gG:=N (G (I (G ji))) (E vn J) (by decide +kernel)
lemma vs:T fP bl 11 ge:=N (I (G (G jh))) (E (Z (H (I (G ji))) qz) J) (by decide +kernel)
lemma vq:T fP aI 11 f7:=N (G (I (G jh))) (E (Z (G (I (F jb))) ph) J) (by decide +kernel)
lemma rS:X mm aE 7:=U _ (F (I (G ji))) (Z (F (G (H jg))) m0)
lemma vo:T fP aE 11 gh:=N (I (I (G ji))) (E rS J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vp:T fP al 11 gH:=N (G (G (H ji))) (E (Y 4079 kI) (E (Y 4079 lT) (E (Y 4079 mg) (E (Y 4079 lN) (E (Y 4079 lO) (E (Y 4079 nj) (E (Y 4079 mS) (E (Y 4079 ma) (E (Y 4079 od) (E (Y 4079 nP) (E (Y 4079 oe) (E (Y 4079 og) (E (Y 4079 lD) (E (Y 4079 lF) (E (Y 4079 mb) (E (Y 4079 nM) (E (Y 4079 lU) (E (Y 4079 ow) (E (Y 4079 ox) (E (Y 4079 oh) (E (Y 4079 oy) (E (Y 4079 pj) (E (Y 4079 oO) (E (Y 4079 oP) (E (Y 4079 pk) (E pa (E (Y 4079 lC) J))))))))))))))))))))))))))) (by decide +kernel)
lemma vr:T fP al 11 gh:=B gT (H (G (H ji))) vo vp
lemma vt:T fP al 11 f7:=B fY (F (I (F jb))) vq vr
lemma vv:T fP al 11 ge:=B gg (F (G (H ji))) vs vt
lemma vx:T fP al 11 gG:=B g0 (I (G (H ji))) vu vv
lemma vy:T fP al 11 []:=B gI (G (H (H ji))) vw vx
lemma rT:X fP al 11:=subRefuteFrom_of_rootFree vy
lemma vO:T fP al 11 [63,ik]:=rootFree_of_subRefuteFrom _ rT
lemma p3:X 40358903845 ad 7:=U _ (H (H (H ji))) (Z (F (F (G jg))) oL)
lemma pm:X oZ ad 10:=O (F (H (H ji))) (E ni (E pg (E nO (E p3 (E (Y 2047 nP) (E m1 (E oc (E oN (E (Y 2047 lF) (E nD (E (Y 2047 lC) J))))))))))) (by decide +kernel)
lemma rU:X nf ao 10:=U _ (I (H (H ji))) (Z (G (F (H ji))) pm)
lemma vM:T fP ao 11 kG:=N (G (I (G jh))) (E rU J) (by decide +kernel)
lemma rV:X kl aw 8:=U _ (H (F (H ji))) (Z (H (H (I jg))) nB)
lemma rW:X mv aw 8:=U _ (F (F (H ji))) (Z (H (F (H jb))) mT)
lemma vK:T fP aw 11 iM:=N (I (F (H ji))) (E rV (E rW J)) (by decide +kernel)
lemma qG:X i4 ag 8:=U _ (G (I (H ji))) (Z (G (H (H jh))) rM)
lemma pn:X kl ag 7:=U _ (H (I (H ji))) (Z (F (G (G jc))) nC)
lemma p4:X mC ag 7:=U _ (F (I (H ji))) (Z (F (G (G jc))) nC)
lemma qH:X 613416996 ag 4:=U _ (I (I (H ji))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vI:T fP ag 11 hE:=N (G (G (F ji))) (E (Y 3839 kI) (E (Y 3839 lT) (E (Y 3839 mg) (E qG (E (Y 3839 lN) (E (Y 3839 lO) (E pn (E p4 (E (Y 3839 nj) (E (Y 3839 mS) (E (Y 3839 ma) (E (Y 3839 od) (E (Y 3839 nP) (E (Y 3839 oe) (E (Y 3839 og) (E (Y 3839 lD) (E (Y 3839 lF) (E (Y 3839 mb) (E (Y 3839 nM) (E (Y 3839 lU) (E (Y 3839 ow) (E (Y 3839 ox) (E (Y 3839 oh) (E (Y 3839 oy) (E (Y 3839 pj) (E (Y 3839 oO) (E (Y 3839 oP) (E (Y 3839 pk) (E qH (E (Y 3839 lC) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma vG:T fP ad 11 ig:=N (H (G (F ji))) (E pm J) (by decide +kernel)
lemma vE:T fP ap 11 g7:=N (F (H (I jh))) (E qE J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vF:T fP INP_ALL 11 gU:=N (F (G (F ji))) (E kI (E lT (E mg (E lN (E lO (E nj (E mS (E ma (E od (E nP (E oe (E og (E lD (E lF (E mb (E nM (E lU (E ow (E ox (E oh (E oy (E pj (E oO (E oP (E pk (E lC J)))))))))))))))))))))))))) (expandR fP gn gp fO 0x820820820820820820820820820820820820820 8 (Rq fP gn dR INP_ALL gU fO 0x820820820820820820820820820820820820820 0x9e59659659659659659659249249249228a28a2 11) vD (all_first oz (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10) 45 vC (all_next oz (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10) 45 47 vB (all_next oz (Fn fP gn gp fO 0x820820820820820820820820820820820820820 10) 92 32 vA vz))))
lemma vH:T fP INP_ALL 11 g7:=B gg (I (I (G jc))) vE (rootFree_reqMono (I (G (F ji))) vF)
lemma vJ:T fP INP_ALL 11 ig:=B fY (G (H (F jc))) vG vH
lemma vL:T fP INP_ALL 11 hE:=B gI (G (H (F ji))) vI vJ
lemma vN:T fP INP_ALL 11 iM:=B gy (G (G (H jc))) vK (rootFree_reqMono (H (H (F ji))) vL)
lemma vQ:T fP INP_ALL 11 kG:=B f9 (I (H (G jg))) vM (rootFree_reqMono (F (H (F ji))) vN)
lemma vS:T fP INP_ALL 11 [63,ik]:=B f4 (G (H (G jg))) vO vQ
lemma vT:T fP INP_ALL 11 gt:=B 63 (I (H (F ji))) vR vS
lemma vU:T fP INP_ALL 11 []:=B ik (H (G (H jc))) rN vT
lemma oi:X fP INP_ALL 11:=subRefuteFrom_of_rootFree vU
lemma nc:X 33814343711 INP_ALL 11:=U _ (G (F (F ji))) (Y 3965 oi)
lemma rX:X jX aA 8:=U _ (H (F (F ji))) (Z (G (H (G jf))) oq)
lemma v3:T g4 aA 9 []:=N (F (F (F ji))) (E rX J) (by decide +kernel)
lemma vV:X li ay 7:=U _ (I (F (F ji))) (Z (F (F (G jf))) mW)
lemma v0:T g4 ay 9 jC:=N (G (I (F ji))) (E vV J) (by decide +kernel)
lemma rY:X gx al 8:=U _ (H (I (F ji))) (Z (H (H (I jg))) nB)
lemma vY:T g4 aE 9 nH:=N (F (I (F ji))) (E (Z (I (H (H jg))) rY) J) (by decide +kernel)
lemma nF:X rr ac 4:=U _ (I (I (F ji))) (Z (F (G (G jb))) le)
lemma po:X 6815770 ac 4:=U _ (G (G (I ji))) (Z (I (F (G jb))) nJ)
lemma oQ:X li ac 6:=U _ (H (G (I ji))) (Z (H (H (G jb))) kD)
lemma pp:X rs INP_ALL 5:=U _ (F (G (I ji))) (Y 3180 nM)
lemma qI:X rt af 6:=U _ (I (G (I ji))) (Z (H (H (G jb))) kD)
lemma vW:T g4 ai 9 ku:=N (G (H (I ji))) (E (Z (I (F (F jf))) lQ) (E (Z (I (F (F jf))) nC) (E (Z (I (F (F jf))) oH) (E (Y 3581 j6) (E (Z (I (F (F jf))) nF) (E (Z (I (F (F jf))) po) (E (Z (I (F (F jf))) oQ) (E (Y 3581 pp) (E (Z (H (H (I ji))) qI) J))))))))) (by decide +kernel)
lemma mN:X jX INP_ALL 7:=U _ (F (H (I ji))) (Y 1270 kL)
lemma lV:X lp INP_ALL 7:=U _ (I (H (I ji))) (Y 1270 kL)
lemma oA:X rt INP_ALL 5:=U _ (G (F (I ji))) (Y 2714 kf)
lemma qJ:X n0 INP_ALL 5:=U _ (H (F (I ji))) (Y 1690 j6)
lemma ps:X 3670030 ac 4:=U _ (F (F (I ji))) (Z (F (F (H jg))) n7)
lemma vX:T g4 ac 9 g3:=N (I (F (I ji))) (E (Y 3583 mN) (E nC (E (Y 3583 lV) (E oQ (E lQ (E (Y 3583 j6) (E (Y 3583 nL) (E (Y 3583 pp) (E (Y 3583 oA) (E (Y 3583 qJ) (E nF (E ps (E oH (E po (E (Y 3583 mV) J))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jj:((((((((((g3.all (fun r=>[i1,f4,63,f9].contains r))&&(ac.all (fun a=>a==63||ay.contains a)))&&(chkTr (unpackSw j8) gu g4 ag cg))&&(cg.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw kn) mD jX ai a7)&&(checkNodeS gu kZ k0 fM 32 32 9 dX))&&(checkNodeS gu kZ k0 fM 32 32 9 cf))&&(chkTr (unpackSw 0x6c60de55224c8643d874215a5ce2c88e045464305b4cf1c97e135570559161b0034951897a130f68350f) mD im INP_ALL bn)))&&((((chkTr (unpackSw 0x6c80cc54b8473c975a15a5dd2c88d945b6424c57c134370589341560301b49518978d30f80f) 27924104858 gx aj aP)&&(checkNodeS gu kZ k0 fM ko 0x8239218e4924922 9 dY))&&(ay.all (fun a=>ac.contains a)))&&(ay.all (fun a=>aj.contains a))))&&((((checkNodeS gu kZ k0 fM jT 0x239218e4924922 9 dZ)&&(chkTr (unpackSw j8) g4 gu ag ch))&&(ch.all (fun a=>ac.contains a)))&&(checkNodeS gc jt ju fS jK jK 10 d0)))&&(((((((chkTr (unpackSw 0x6e00c855a2428543ce7541425e02c88da44e66304b4dd1c57d735172110959b28389540f6150094a118379b30f) mE gl ap aX)&&(chkTr (unpackSw 0x6c80e055a2428543ce7421545c82e08da44e64b0634dd1c57d735170912159b28389540f61b0034951897a130f6890a1509221) n1 gl ap aX))&&(checkNodeS gc jt ju fS jK 2145 10 d1))&&(chkTr (unpackSw 0x6d40c855a2428603ce7551495db2c38e144f71b1035952898a140f61500949b1837a130f) 238551054 f1 ae au))&&((((chkTr (unpackSw 0x6d40c855a2428603ce75814c71310759928189f40d61500949b1837a130f695089) rs hH ae aH)&&(checkNodeS g4 lM ln fM jM 9316512 9 d2))&&(checkNodeS gc jt ju fS jK 2081 10 d3))&&(checkNodeS gc jt ju fS jK jK 10 d4)))&&((((chkTr (unpackSw 0x6c55432428463c174b1425c92c88c84476634e11e035f59b2a341948f19f221) mE gx aw aP)&&(checkNodeS gc jt ju fS 32 33 10 d5))&&(chkTr (unpackSw iG) n1 gx af aP))&&(checkNodeS gc jt ju fS 32 33 10 d6)))&&((((checkNodeS gc jt ju fS 32 33 10 d7)&&(checkNodeS gc jt ju fS 32 33 10 cb))&&(chkTr (unpackSw 0xca25075a1485d42ce8e044204e1ce10b29161b00949518f7a130308f20f) 32723435550 f8 INP_ALL bq))&&(chkTr (unpackSw 0x6c80d455a2428603ce74c1585cc6424c870911559b2838a140f60301b4891957a130f695089509) hH gA INP_ALL aL))))&&(((((((chkTr (unpackSw 0x6c50dd56324b8573d17465e464305b4e11c97d534f61b0034951897a130f683521) mF gA INP_ALL aL)&&(chkTr (unpackSw 0x6e10c355524f85b3c97631455d72d18dd44b65d0454d71cb7e335172329161b0034951897a130f6a120f) 32723437440 f8 INP_ALL bq))&&(checkNodeS gc jt ju fS iZ 0x218a49249249248628a4 10 d8))&&(gV.all (fun r=>[f4,gT,js,gg,gI,63,i1,gy].contains r)))&&((((gw.all (fun r=>[63,gT,js,gg,gI,i1,gy].contains r))&&(gz.all (fun r=>[i1,gT,js,gg,gI,gy].contains r)))&&(gJ.all (fun r=>[gy,gT,js,gg,gI].contains r)))&&(chkTr (unpackSw g9) gY gN ah bG)))&&((((chkTr (unpackSw jv) n2 f1 ad au)&&(checkNodeS k3 3148324 8388872 262143 0 0 5 []))&&(chkTr (unpackSw 0x6d80de54624c8643d2746158654054717117613013695095) o0 gX ad aC))&&(chkTr (unpackSw 0x6d80de54c2468643d275515b5c92c38e144f6430494db1d57e134f71b1035952898a140f61501b4891837a130f689095) 9439524 gX ad aC)))&&((((checkNodeS kC 540019236 209715464 gK jr 0x9238e38e2861 8 d9)&&(checkNodeS ga jU jV fM 32 32 9 ea))&&(chkTr (unpackSw gi) j7 ga ah bM))&&(bM.all (fun a=>ad.contains a)))))&&(((((((checkNodeS gq jG jH fS jK jK 10 eb)&&(chkTr (unpackSw g9) lp jX aD a7))&&(checkNodeS ga jU jV fM 32 32 9 ci))&&(chkTr (unpackSw 0x6d70dd56324b8453d17631575c52cb8dd45165505b4e11c97c334f7051235a362101548318979b30f6830a1521) 55848209664 gA INP_ALL aL))&&((((checkNodeS jI 17180920868 38667288848 fQ jK 2211 8 ec)&&(aJ.all (fun a=>aw.contains a)))&&(chkTr (unpackSw 0x6c50c65422468433c174b14c5c88c94476630494e01c37e135f7171035a128989541361300749f78f6a1089) lq jI a9 bo))&&(bo.all (fun a=>aJ.contains a))))&&((((checkNodeS ga jU jV fM 32 32 9 cj)&&(chkTr (unpackSw 0x6e40d854c24685e3d27611555c92c38db44f6630574cb1c57dd35110b58b61f0134876a1) lp jI a4 bo))&&(chkTr (unpackSw jv) n2 f1 INP_ALL a2))&&(chkTr (unpackSw 0x6c90db5432558613cf7551495db2c38e144f6430554c91db7e134f71b1035952898a140f60901b4831957a130f695089) rr gX ag aC)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma vZ:T g4 ac 9 ku:=B i1 (H (H (I jf))) vW (rootFree_reqMono (G (G (G jj))) vX)
lemma v2:T g4 ac 9 nH:=B f4 (G (H (I jf))) vY vZ
lemma v4:T g4 ac 9 jC:=B 63 (H (G (G jj))) v0 v2
lemma v5:T g4 ac 9 []:=B f9 (F (G (I jf))) v3 v4
lemma qK:X g4 ac 9:=subRefuteFrom_of_rootFree v5
lemma p6:X gu ag 9:=U _ (F (G (G jj))) (Z (I (G (G jj))) qK)
lemma qL:X mD ai 8:=U _ (G (H (G jj))) (Z (G (H (G jf))) oq)
lemma wc:T gu ai 9 []:=N (H (H (G jj))) (E qL J) (by decide +kernel)
lemma v8:T gu aA 9 lY:=N (F (H (G jj))) (E rX J) (by decide +kernel)
lemma lG:X mD INP_ALL 7:=U _ (I (H (G jj))) (Y 1270 kL)
lemma pt:X 27924104858 aj 8:=U _ (G (F (G jj))) (Z (H (F (H jb))) mT)
lemma v6:T gu ay 9 i3:=N (H (F (G jj))) (E (Z (F (F (G jj))) oQ) (E (Z (F (F (G jj))) nF) (E (Z (F (F (G jj))) po) (E (Z (F (F (G jj))) n9) (E (Z (F (F (G jj))) pT) (E (Y 3582 pe) (E (Y 3582 lG) (E (Z (F (F (G jj))) ps) (E (Y 3582 pp) (E (Z (I (F (G jj))) pt) J)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v7:T gu ac 9 qj:=N (G (I (G jj))) (E oQ (E nF (E po (E n9 (E pT (E (Y 3583 pe) (E (Y 3583 lG) (E ps (E (Y 3583 pp) J))))))))) (by decide +kernel)
lemma v9:T gu ac 9 i3:=B 63 (H (G (G jj))) v6 v7
lemma wd:T gu ac 9 lY:=B f9 (F (G (I jf))) v8 v9
lemma we:T gu ac 9 []:=B i1 (H (H (I jf))) wc wd
lemma p5:X gu ac 9:=subRefuteFrom_of_rootFree we
lemma p7:X g4 ag 9:=U _ (H (I (G jj))) (Z (F (I (G jj))) p5)
lemma wz:T gc ag 10 []:=N (I (I (G jj))) (E p6 (E p7 J)) (by decide +kernel)
lemma wf:X mE ap 8:=U _ (G (G (H jj))) (Z (H (H (I jg))) nB)
lemma wg:X n1 ap 8:=U _ (H (G (H jj))) (Z (H (H (I jg))) nB)
lemma wx:T gc ap 10 gG:=N (F (G (H jj))) (E wf (E wg J)) (by decide +kernel)
lemma rZ:X 238551054 ae 6:=U _ (I (G (H jj))) (Z (H (H (G jb))) kD)
lemma wh:X rs ae 6:=U _ (G (H (H jj))) (Z (F (I (G jb))) lQ)
lemma wi:X g4 ae 9:=O (H (H (H jj))) (E mT (E rZ (E wh (E (Y 3967 qJ) J)))) (by decide +kernel)
lemma wv:T gc ae 10 hZ:=N (F (H (H jj))) (E nB (E wi J)) (by decide +kernel)
lemma wt:T gc ac 10 jA:=N (I (H (H jj))) (E qK (E p5 J)) (by decide +kernel)
lemma wj:X mE aw 8:=U _ (G (F (H jj))) (Z (H (F (H jb))) mT)
lemma wq:T gc aw 10 iJ:=N (H (F (H jj))) (E wj J) (by decide +kernel)
lemma p8:X n1 af 8:=U _ (F (F (H jj))) (Z (H (F (H jb))) mT)
lemma wo:T gc af 10 gJ:=N (I (F (H jj))) (E p8 J) (by decide +kernel)
lemma wm:T gc aj 10 gz:=N (G (I (H jj))) (E pt J) (by decide +kernel)
lemma wk:T gc al 10 gw:=N (H (I (H jj))) (E pM J) (by decide +kernel)
lemma m4:X 32723435550 INP_ALL 8:=U _ (F (I (H jj))) (Y 3708 kI)
lemma p9:X hH INP_ALL 5:=U _ (I (I (H jj))) (Y 1690 j6)
lemma oR:X mF INP_ALL 5:=U _ (G (G (F jj))) (Y 1690 j6)
lemma m5:X 32723437440 INP_ALL 8:=U _ (H (G (F jj))) (Y 3708 kI)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wl:T gc INP_ALL 10 gV:=N (F (G (F jj))) (E qJ (E mN (E lG (E m4 (E j6 (E pe (E oA (E nL (E lU (E p9 (E oR (E lV (E m5 J))))))))))))) (by decide +kernel)
lemma wn:T gc INP_ALL 10 gw:=B f4 (G (H (G jg))) wk (rootFree_reqMono (I (G (F jj))) wl)
lemma wp:T gc INP_ALL 10 gz:=B 63 (I (H (F ji))) wm (rootFree_reqMono (G (H (F jj))) wn)
lemma wr:T gc INP_ALL 10 gJ:=B i1 (G (H (I jc))) wo (rootFree_reqMono (H (H (F jj))) wp)
lemma wu:T gc INP_ALL 10 iJ:=B gy (G (G (H jc))) wq (rootFree_reqMono (F (H (F jj))) wr)
lemma ww:T gc INP_ALL 10 jA:=B gT (F (H (F jc))) wt wu
lemma wy:T gc INP_ALL 10 hZ:=B js (I (G (I jc))) wv ww
lemma wB:T gc INP_ALL 10 gG:=B gg (I (I (G jc))) wx wy
lemma wC:T gc INP_ALL 10 []:=B gI (G (H (F ji))) wz wB
lemma np:X gc INP_ALL 10:=subRefuteFrom_of_rootFree wC
lemma px:X gY ah 9:=U _ (I (H (F jj))) (Z (H (G (H jf))) rH)
lemma oS:X n2 ad 6:=U _ (G (F (F jj))) (Z (H (H (G jb))) kD)
lemma nl:X k3 INP_ALL 5:=O (H (F (F jj))) J (by decide +kernel)
lemma pu:X o0 ad 4:=U _ (F (F (F jj))) (Z (F (G (G jb))) le)
lemma pv:X 9439524 ad 4:=U _ (I (F (F jj))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mO:X kC ad 8:=O (G (I (F jj))) (E oS (E oc (E (Y 2047 nl) (E oo (E mU (E pu (E pv (E (Y 2047 lC) J)))))))) (by decide +kernel)
lemma pw:X ga ad 9:=O (H (I (F jj))) (E mO J) (by decide +kernel)
lemma qa:X j7 ah 9:=U _ (F (I (F jj))) (Z (I (I (F jj))) pw)
lemma xG:T gq ah 10 []:=N (G (G (I jj))) (E px (E qa J)) (by decide +kernel)
lemma wD:X lp aD 8:=U _ (H (G (I jj))) (Z (G (H (G jf))) oq)
lemma wM:T ga aD 9 []:=N (F (G (I jj))) (E wD J) (by decide +kernel)
lemma oj:X 55848209664 INP_ALL 5:=U _ (I (G (I jj))) (Y 1690 j6)
lemma py:X jI aJ 8:=O (G (H (I jj))) (E (Z (H (H (I jj))) qx) (E (Y 2015 oj) J)) (by decide +kernel)
lemma wE:X lq a9 8:=U _ (F (H (I jj))) (Z (I (H (I jj))) py)
lemma wK:T ga a9 9 jC:=N (G (F (I jj))) (E wE J) (by decide +kernel)
lemma wF:X lp a4 8:=U _ (H (F (I jj))) (Z (I (H (I jj))) py)
lemma wI:T ga a4 9 i3:=N (F (G (I jj))) (E wF J) (by decide +kernel)
lemma nG:X n2 INP_ALL 5:=U _ (F (F (I jj))) (Y 2714 kf)
lemma pA:X rr ag 4:=U _ (I (F (I jj))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jk:((((((((((chkTr (unpackSw 0x6c90db5432558613cf7551495db2c38e144f6430554c91db7e134f70b10b58b607007487) 647498112 hH ag aH)&&(chkTr (unpackSw jN) 2860 kx ac bg))&&(chkTr (unpackSw h9) o0 gX ac aC))&&(checkNodeS k3 3148324 8388872 262143 32 34 7 ed))&&((((chkTr (unpackSw 0x6de0d854c2468643d275b1555c92c38e144f0544c811758b013487) k3 k3 ai ck)&&(ck.all (fun a=>aD.contains a)))&&(checkNodeS j9 3149348 12583192 gK jQ 545667299 8 ee))&&(chkTr (unpackSw iS) ka j9 ax bu)))&&((((bu.all (fun a=>ai.contains a))&&(checkNodeS ga jU jV fM jB 2236144040161 9 ef))&&(ax.all (fun a=>ag.contains a)))&&(checkNodeS ga jU jV fM fY 37120784609 9 eg)))&&((((ag.all (fun a=>a==63||ax.contains a))&&(g3.all (fun r=>[63,f4,f9,i1].contains r)))&&(ag.all (fun a=>a==f4||a4.contains a)))&&(ag.all (fun a=>a==i1||a9.contains a))))&&(((((((i3.all (fun r=>[i1,f9].contains r))&&(ag.all (fun a=>a==f9||aD.contains a)))&&(chkTr (unpackSw gi) j7 ga af bN))&&(bN.all (fun a=>ag.contains a)))&&((((chkTr (unpackSw 0x6d70d65552538583d474b1535c92c78c744865d0574db1d97cb35d7051155832818934036130094a119f30968350f) 5506368 gX ao aC)&&(checkNodeS k4 17181183040 39741030656 fQ 32 35 8 eh))&&(a1.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0xde55a25985d3db75a1585d42d38d745565d0574e01df7e336171911359f28788740961b0154a118d78930f08f509) ru k4 aG bv)))&&((((bv.all (fun a=>a1.contains a))&&(checkNodeS gN lj lk fM 32 32 9 cl))&&(chkTr (unpackSw 0x6de0c656425884c3d275d1455e32d78cb4514e01e061b0034a119578930f509221) 238609280 im INP_ALL bn))&&(chkTr (unpackSw jp) ll f1 ae au)))&&((((chkTr (unpackSw iE) nU f1 ae au)&&(checkNodeS gY o1 n3 fM fY 40307923042 9 ei))&&(chkTr (unpackSw 0x6c55432428463c175d1455db2da8dd45964b4c97cb3477235a141f61f48f6a1) gN gY af cm))&&(cm.all (fun a=>ae.contains a)))))&&(((((((aK.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x6d80de54624c8643d274615865505b4c31c97e134f70311559b2898a140f61b0034951897a130f695095) 47256177408 kg INP_ALL bD))&&(checkNodeS o2 17183018496 47257223424 fQ jK 2274 8 ej))&&(chkTr (unpackSw 0x6d00d254e24d8513cf74e1585d42d38d745564f04e4cf1d97dd35b70d11359928788740960900948d19f32169508f) ru o2 bd cn))&&((((cn.all (fun a=>aD.contains a))&&(chkTr (unpackSw 0xd955d25b85a3de75d1535d72d58d445705f4e31e136371910158128389f41300d18f08f50f) rp jI a5 bo))&&(chkTr (unpackSw 0x6d40c855a2428603ce75a1425d42c88e044e6530474d91c17df34d71910159328789f40d61500949b1837a130f) 4981971 hH ae aH))&&(chkTr (unpackSw 0x6c80da54224e8543e07471595c12cd8d345f64b05d4c51d17d736372311158b60d00748d19f68908950920f80f) 79059 f1 ae au)))&&((((checkNodeS gN lj lk fM lA 141475 9 ek)&&(hU.all (fun r=>[f9,63,i1,ik].contains r)))&&(ae.all (fun a=>a==63||bd.contains a)))&&(ae.all (fun a=>a==ik||aG.contains a))))&&((((chkTr (unpackSw g9) gY gN af bw)&&(bw.all (fun a=>ae.contains a)))&&(checkNodeS gq jG jH fS jK jK 10 el))&&(chkTr (unpackSw iT) oY kx ac bg))))&&(((((((chkTr (unpackSw h9) 11012778 f1 ac au)&&(checkNodeS ka 3148326 8913288 gK jB 2305920219361 8 em))&&(chkTr (unpackSw 0x6d40d85552558573d374814c5c92d58cb4470484db1db7dd35971b11558328989540161b0094a118379531550f221) lr ka ao bx))&&(bx.all (fun a=>ac.contains a)))&&((((checkNodeS gq jG jH fS jK 2144 10 en)&&(chkTr (unpackSw km) lq jI aK bo))&&(chkTr (unpackSw 0x6d40d82558573d37422c38c54411db7dd3592a141f18f) ga ga aj bM))&&(bd.all (fun a=>aj.contains a))))&&((((checkNodeS ga jU jV fM 32 33 9 eo)&&(checkNodeS ka 3148326 8913288 gK 0 0 7 []))&&(chkTr (unpackSw 0x6c20c55412458433c67601635df2c38e146105d4d91dd7db35b71911759328189541f48778930308950980f) lq im INP_ALL bn))&&(checkNodeS ga jU jV fM o3 0x9658e38e38e28a1861 9 ep)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma r4:X 647498112 ag 6:=U _ (G (G (G jk))) (Z (F (I (G jb))) lQ)
lemma pB:X 2860 ac 4:=U _ (H (G (G jk))) (Z (F (F (H jg))) n7)
lemma oB:X o0 ac 4:=U _ (F (G (G jk))) (Z (F (G (G jb))) le)
lemma r3:X k3 aD 7:=O (I (G (G jk))) (E (Z (F (G (G jf))) pA) J) (by decide +kernel)
lemma qM:X k3 ai 7:=U _ (G (H (G jk))) (Z (H (H (G jk))) r3)
lemma pC:X j9 ai 8:=O (F (H (G jk))) (E (Z (I (F (F jf))) nF) (E (Z (I (F (F jf))) pB) (E (Z (I (F (F jf))) oB) (E (Z (H (H (I ji))) qI) (E qM J))))) (by decide +kernel)
lemma r5:X ka ax 8:=U _ (I (H (G jk))) (Z (G (F (G jk))) pC)
lemma wG:T ga ax 9 kb:=N (H (F (G jk))) (E (Y 3838 lV) (E (Y 3838 nG) (E (Y 3838 nL) (E (Z (F (F (G jk))) qH) (E (Z (F (F (G jk))) pA) (E (Z (F (F (G jk))) r4) (E r5 J))))))) (by decide +kernel)
lemma wH:T ga ag 9 g3:=N (I (F (G jk))) (E (Y 3839 lV) (E (Y 3839 nG) (E (Y 3839 nL) (E qH (E pA (E r4 J)))))) (by decide +kernel)
lemma wJ:T ga ag 9 kb:=B 63 (G (I (G jk))) wG (rootFree_reqMono (H (I (G jk))) wH)
lemma wL:T ga ag 9 i3:=B f4 (F (I (G jk))) wI wJ
lemma wN:T ga ag 9 jC:=B i1 (I (I (G jk))) wK (rootFree_reqMono (G (G (H jk))) wL)
lemma wO:T ga ag 9 []:=B f9 (H (G (H jk))) wM wN
lemma pD:X ga ag 9:=subRefuteFrom_of_rootFree wO
lemma qQ:X j7 af 9:=U _ (F (G (H jk))) (Z (I (G (H jk))) pD)
lemma wP:X 5506368 ao 4:=U _ (G (H (H jk))) (Z (F (G (G jb))) le)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qN:X k4 a1 8:=O (H (H (H jk))) (E (Z (F (H (H jk))) wP) J) (by decide +kernel)
lemma wQ:X ru aG 8:=U _ (I (H (H jk))) (Z (G (F (H jk))) qN)
lemma w3:T gN aG 9 []:=N (H (F (H jk))) (E wQ J) (by decide +kernel)
lemma mh:X 238609280 INP_ALL 7:=U _ (F (F (H jk))) (Y 1270 kL)
lemma qO:X ll ae 6:=U _ (I (F (H jk))) (Z (H (H (G jb))) kD)
lemma qb:X nU ae 6:=U _ (G (I (H jk))) (Z (H (H (G jb))) kD)
lemma r6:X gY ae 9:=O (H (I (H jk))) (E ql (E rA (E (Y 3967 mh) (E qO (E qb (E (Y 3967 lS) J)))))) (by decide +kernel)
lemma qc:X gN af 9:=U _ (F (I (H jk))) (Z (I (I (H jk))) r6)
lemma w1:T gN aK 9 gt:=rootFree_of_subRefuteFrom _ (Z (G (G (F jk))) qc)
lemma oC:X 47256177408 INP_ALL 4:=U _ (H (G (F jk))) (Y 2738 on)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wR:X o2 aD 8:=O (F (G (F jk))) (E (Y 3831 oj) (E (Y 3831 oC) J)) (by decide +kernel)
lemma wS:X ru bd 8:=U _ (I (G (F jk))) (Z (G (H (F jk))) wR)
lemma wY:T gN bd 9 gb:=N (H (F (H jk))) (E wS J) (by decide +kernel)
lemma wT:X rp a5 8:=U _ (H (H (F jk))) (Z (I (H (I jj))) py)
lemma wW:T gN a5 9 lZ:=N (H (H (G jf))) (E wT J) (by decide +kernel)
lemma wU:X 4981971 ae 6:=U _ (F (H (F jk))) (Z (F (I (G jb))) lQ)
lemma wV:X 79059 ae 6:=U _ (I (H (F jk))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wX:T gN ae 9 hU:=N (G (F (F jk))) (E (Y 3967 o9) (E wU (E wV J))) (by decide +kernel)
lemma wZ:T gN ae 9 lZ:=B f9 (G (G (I jg))) wW (rootFree_reqMono (H (F (F jk))) wX)
lemma w2:T gN ae 9 gb:=B 63 (F (F (F jk))) wY wZ
lemma w4:T gN ae 9 gt:=B i1 (I (G (I jg))) w1 w2
lemma w5:T gN ae 9 []:=B ik (I (F (F jk))) w3 w4
lemma qP:X gN ae 9:=subRefuteFrom_of_rootFree w5
lemma qd:X gY af 9:=U _ (G (I (F jk))) (Z (H (I (F jk))) qP)
lemma xE:T gq af 10 gt:=N (F (I (F jk))) (E qQ (E qd J)) (by decide +kernel)
lemma pE:X oY ac 4:=U _ (I (I (F jk))) (Z (F (F (H jg))) n7)
lemma r7:X 11012778 ac 6:=U _ (G (G (I jk))) (Z (H (H (G jb))) kD)
lemma pF:X ka ac 8:=O (H (G (I jk))) (E oQ (E nF (E ps (E pB (E pE (E oB (E r7 J))))))) (by decide +kernel)
lemma qR:X lr ao 8:=U _ (F (G (I jk))) (Z (I (G (I jk))) pF)
lemma xC:T gq ao 10 gb:=N (G (H (I jk))) (E pS (E qR J)) (by decide +kernel)
lemma w6:X lq aK 8:=U _ (H (H (I jk))) (Z (I (H (I jj))) py)
lemma xe:T ga aK 9 []:=N (G (F (I jj))) (E w6 J) (by decide +kernel)
lemma r8:X ga aj 9:=U _ (F (H (I jk))) (Z (I (I (F jj))) pw)
lemma xc:T ga bd 9 lY:=rootFree_of_subRefuteFrom _ (Z (I (H (I jk))) r8)
lemma w8:T ga aN 9 sS:=N (G (F (I jk))) (E rz J) (by decide +kernel)
lemma w7:X ka ae 7:=O (H (F (I jk))) J (by decide +kernel)
lemma m6:X lq INP_ALL 7:=U _ (F (F (I jk))) (Y 1270 kL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w9:T ga ae 9 o4:=N (I (F (I jk))) (E w7 (E (Y 3967 lV) (E (Y 3967 m6) (E ql (E rZ (E (Y 3967 kf) (E (Y 3967 nG) (E (Y 3967 nl) (E (Y 3967 p9) (E (Y 3967 ow) (E (Y 3967 lC) (E (Y 3967 mQ) J)))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jl:((((((((((chkTr (unpackSw gi) j7 ga al bO)&&(bO.all (fun a=>ae.contains a)))&&(checkNodeS gq jG jH fS jK jK 10 er))&&(chkTr (unpackSw 0xd08501528d204e7ce11189100d78d08f80f) j7 ga ag bN))&&((((checkNodeS gq jG jH fS 32 32 10 es)&&(chkTr (unpackSw 0x6d40c255a24e8603c87531415d92cd8df44771729169520f) f5 f5 aq bz))&&(bz.all (fun a=>ad.contains a)))&&(checkNodeS gq jG jH fS 32 32 10 bY)))&&((((checkNodeS gq jG jH fS 32 32 10 et)&&(chkTr (unpackSw 0x6db0db55a25e85d3d974f1595ce2d28d144d6550551ce7d735370311b59529989b40160900f18d7896a120f) 630610240 lW INP_ALL bS))&&(chkTr (unpackSw 0x6c90c355524f85b3e17471415d32cd8d945f64f0434d51e17c935b70d10159329f88741962100349519b78f30968f221) 218157888 kg INP_ALL bD))&&(checkNodeS it l3 l5 fZ fY 38160443489 8 co)))&&((((checkNodeS it l3 l5 fZ jB 2168447445090 8 eu)&&(checkNodeS it l3 l5 fZ fY 38143666274 8 ev))&&(chkTr (unpackSw 0x6c25452418433c67601435e32df8e14614dd1d97db35b29389541578930980f) 664537536 im INP_ALL bn))&&(checkNodeS gq jG jH fS 0x820820820820820820820820820820820 0x9a69a59249249249249248e38e28a2861 10 ew)))&&(((((((gf.all (fun r=>[js,fY,g0,gI,f4,f9,i1,ik].contains r))&&(chkTr (unpackSw 0xdd55a25e85b3d914b5c88c944765b0634e01c97e135f71911159f28788f40d00d48f783521) 56707206400 kS az bs))&&(checkNodeS gR kp kq f6 32 33 10 ex))&&(chkTr (unpackSw 0x6ca0c854724b84c3c97481425c12c58c244364b04b4d91dd7dd35b70559f2a342160700719f315689089221) im jX aB a7))&&((((checkNodeS gR kp kq f6 32 33 10 ey)&&(chkTr (unpackSw 0x6e10e05622638643df7431425e02c58c244164f04e4df1d17c134d71511f58d28d88141360901318d08f52122180f) mG hH aw aH))&&(checkNodeS hk k5 lB fM fY 39251224737 9 ez))&&(aF.all (fun a=>aw.contains a))))&&((((chkTr (unpackSw 0x6e00c255a24e8543c87541425e02c88da44e6630454dd1d17d734b72110359b28f8954096150034a118f79b309) mG gA INP_ALL aL)&&(checkNodeS hk k5 lB fM jM 9320674 9 eA))&&(aG.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6c10d354724d8593df7531475cd2df8c145964704d4df1d97d334170d11f59928188741360301548918f79b321) lf h5 aK aS)))&&((((checkNodeS hk k5 lB fM 32 33 9 eB)&&(chkTr (unpackSw 0x6c10df5472538593cd75f1595d32c78c144d6590414c71d37df34d70111f59328789940d60302148919579b30f) 20719862976 iW aN a6))&&(checkNodeS hk k5 lB fM 32 33 9 eC))&&(checkNodeS hk k5 lB fM fY 39251228833 9 eD))))&&(((((((h8.all (fun r=>[ik,gy].contains r))&&(checkNodeS gR kp kq f6 32 32 10 eE))&&(chkTr (unpackSw 0x6d90c154d24785f3d37591415d32c78df44d6590414cd1c77df35359150f) 22548665664 h5 aW aS))&&(checkNodeS gR kp kq f6 32 34 10 eF))&&((((chkTr (unpackSw 0x6c90c854a24784c3cb74f14e5cb2cd8d24516434c81c17ce34571510158729389340762148d19f50922180f) 117469639 kw ah bf)&&(checkNodeS l6 33583686 218136969 fW jQ 630339746 9 eG))&&(aG.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x6e10e056226385f3e47431425e02c58c144264f04e4c11d17cd71510159f29f89340d60900d19f08f521221) 58888252800 l6 ak cp)))&&((((cp.all (fun a=>aG.contains a))&&(checkNodeS gR kp kq f6 32 32 10 eH))&&(chkTr (unpackSw 0x6c20d455a24e8603c875415a5c22c88e044e6450574dd1d17e334b70311559b28f8a140961501b48318f7a1309) 906194304 lK INP_ALL eI))&&(chkTr (unpackSw 0x6d10d054e25284d3cf74b1525c88c744966304d4e01c77df3611115a389941b61b00f48d18978f3030a150f) mq f1 ah au)))&&((((checkNodeS gR kp kq f6 hI 0x269249249249238e2 10 eJ)&&(gk.all (fun r=>[gg,js,g0,gI].contains r)))&&(ah.all (fun a=>a==js||aG.contains a)))&&(chkTr (unpackSw 0x6db0c95432558613cf75b1555c92c38e144f65d04b4c51d77e335111758b007487) j9 ka ag bx))))&&(((((((chkTr (unpackSw 0x6e20e255026285076015a5ce2c28d444866305d4d11c57d734b72111b58f28389540960900f49b19578332168308952120f80f) jI im INP_ALL bn)&&(chkTr (unpackSw jN) 47244643116 kg INP_ALL bD))&&(checkNodeS fR hO hQ fW o3 0x9249238e38e3861860 9 eK))&&(chkTr (unpackSw gD) 56720624896 gl ag aX))&&((((checkNodeS gL kr ks fU jK 2144 10 eL)&&(checkNodeS fR hO hQ fW hI 0x249248e38e38e1860 9 eM))&&(chkTr (unpackSw 0x6e40cc55e2468583d27585e466304b4dd1c57d735172110959b28389540f61b0094951837a130f6a1521) mz gl ap aX))&&(checkNodeS gL kr ks fU jK 2144 10 eN)))&&((((checkNodeS fR hO hQ fW 32 32 9 bX)&&(aT.all (fun a=>aw.contains a)))&&(chkTr (unpackSw 0x6c55432468423c174b5c98c844765d0454db1cb7dd3597235a141f61f48f6a1) j9 kC af bh))&&(bh.all (fun a=>ad.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma xd:T ga ae 9 sS:=B f4 (I (H (H jb))) w8 w9
lemma xf:T ga ae 9 lY:=B 63 (F (F (F jk))) xc xd
lemma xg:T ga ae 9 []:=B i1 (I (G (I jg))) xe xf
lemma r9:X ga ae 9:=subRefuteFrom_of_rootFree xg
lemma sc:X j7 al 9:=U _ (G (G (G jl))) (Z (H (G (G jl))) r9)
lemma xA:T gq al 10 f2:=N (F (G (G jl))) (E sc (E qB J)) (by decide +kernel)
lemma qS:X j7 ag 9:=U _ (I (G (G jl))) (Z (I (G (H jk))) pD)
lemma xy:T gq ag 10 fX:=N (G (H (G jl))) (E qS J) (by decide +kernel)
lemma xh:X f5 aq 9:=U _ (H (H (G jl))) (Z (F (H (G jl))) ob)
lemma xw:T gq aq 10 iU:=N (I (H (G jl))) (E xh J) (by decide +kernel)
lemma xu:T gq ad 10 ib:=N (I (H (G jl))) (E ob J) (by decide +kernel)
lemma xr:T gq ae 10 g6:=N (G (F (G jl))) (E r6 J) (by decide +kernel)
lemma xp:T gq ac 10 gf:=N (I (H (G jl))) (E pR J) (by decide +kernel)
lemma mP:X 630610240 INP_ALL 6:=U _ (H (F (G jl))) (Y 2774 kO)
lemma m7:X 218157888 INP_ALL 4:=U _ (F (F (G jl))) (Y 2738 on)
lemma xm:T it ah 8 []:=N (I (F (G jl))) (E (Y 4091 lz) (E (Y 4091 mP) (E (Y 4091 lD) (E (Y 4091 lF) (E (Y 4091 nG) (E (Y 4091 m7) J)))))) (by decide +kernel)
lemma xk:T it af 8 gt:=N (I (F (G jl))) (E (Y 4093 lz) (E (Y 4093 mP) (E (Y 4093 lD) (E (Y 4093 lF) (E (Y 4093 nG) (E (Y 4093 m7) J)))))) (by decide +kernel)
lemma xi:T it ao 8 gb:=N (G (I (G jl))) (E (Y 4087 lD) (E (Y 4087 lz) (E (Y 4087 lF) (E (Y 4087 nG) (E (Y 4087 mP) (E (Y 4087 m7) (E qR J))))))) (by decide +kernel)
lemma xj:T it INP_ALL 8 f2:=N (H (I (G jl))) (E lD (E lz (E lF (E nG (E mP (E m7 J)))))) (by decide +kernel)
lemma xl:T it INP_ALL 8 gb:=B f9 (I (H (G jg))) xi xj
lemma xn:T it INP_ALL 8 gt:=B i1 (G (H (I jc))) xk xl
lemma xo:T it INP_ALL 8 []:=B ik (H (G (H jc))) xm xn
lemma lP:X it INP_ALL 8:=subRefuteFrom_of_rootFree xo
lemma m8:X 664537536 INP_ALL 7:=U _ (F (I (G jl))) (Y 1270 kL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xq:T gq INP_ALL 10 iN:=N (I (I (G jl))) (E nE (E lP (E mh (E m8 (E m6 (E kO (E lz (E mP (E kf (E lR (E mR (E lD (E mX (E nA (E lF (E nG (E nL (E pX (E m7 (E mQ (E lS (E l9 J)))))))))))))))))))))) (by decide +kernel)
lemma xt:T gq INP_ALL 10 gf:=B gT (F (H (F jc))) xp xq
lemma xv:T gq INP_ALL 10 g6:=B js (I (G (I jc))) xr (rootFree_reqMono (G (G (H jl))) xt)
lemma xx:T gq INP_ALL 10 ib:=B fY (G (H (F jc))) xu xv
lemma xz:T gq INP_ALL 10 iU:=B g0 (F (H (G jg))) xw xx
lemma xB:T gq INP_ALL 10 fX:=B gI (G (H (F ji))) xy xz
lemma xD:T gq INP_ALL 10 f2:=B f4 (G (H (G jg))) xA xB
lemma xF:T gq INP_ALL 10 gb:=B f9 (I (H (G jg))) xC xD
lemma xH:T gq INP_ALL 10 gt:=B i1 (G (H (I jc))) xE xF
lemma xI:T gq INP_ALL 10 []:=B ik (H (G (H jc))) xG xH
lemma nq:X gq INP_ALL 10:=subRefuteFrom_of_rootFree xI
lemma sd:X 56707206400 az 8:=U _ (H (G (H jl))) (Z (F (I (H jg))) qy)
lemma yd:T gR az 10 []:=N (F (G (H jl))) (E sd J) (by decide +kernel)
lemma se:X im aB 8:=U _ (I (G (H jl))) (Z (G (H (G jf))) oq)
lemma yb:T gR aB 10 gG:=N (G (H (H jl))) (E se J) (by decide +kernel)
lemma xJ:X mG aw 6:=U _ (H (H (H jl))) (Z (F (I (G jb))) lQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xS:T hk aF 9 []:=N (F (H (H jl))) (E (Y 3935 kL) (E (Z (G (I (F jg))) o8) (E (Z (I (H (H jl))) xJ) (E (Y 3935 ou) (E (Y 3935 ov) (E (Z (G (I (F jg))) pL) J)))))) (by decide +kernel)
lemma qT:X mG INP_ALL 5:=U _ (G (F (H jl))) (Y 1690 j6)
lemma xQ:T hk aG 9 gO:=N (H (F (H jl))) (E (Z (F (F (H jl))) o8) (E (Y 3963 ov) (E (Y 3963 qT) (E (Y 3963 ou) J)))) (by decide +kernel)
lemma xK:X lf aK 7:=U _ (I (F (H jl))) (Z (F (F (G jf))) mW)
lemma xO:T hk aK 9 h8:=N (G (I (H jl))) (E xK J) (by decide +kernel)
lemma xL:X 20719862976 aN 7:=U _ (H (I (H jl))) (Z (F (G (H jb))) oI)
lemma xM:T hk aN 9 kd:=N (F (I (H jl))) (E xL J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xN:T hk ae 9 lx:=N (I (I (H jl))) (E (Y 3967 kL) (E o8 (E (Y 3967 ou) (E (Y 3967 ov) (E (Y 3967 qT) (E pL J)))))) (by decide +kernel)
lemma xP:T hk ae 9 kd:=B f4 (I (H (H jb))) xM xN
lemma xR:T hk ae 9 h8:=B i1 (I (G (I jg))) xO xP
lemma xT:T hk ae 9 gO:=B ik (I (F (F jk))) xQ (rootFree_reqMono (G (G (F jl))) xR)
lemma xU:T hk ae 9 []:=B gy (H (G (I jg))) xS xT
lemma xV:X hk ae 9:=subRefuteFrom_of_rootFree xU
lemma x9:T gR aG 10 ge:=N (H (G (F jl))) (E (Z (F (F (H jl))) xV) J) (by decide +kernel)
lemma sf:X 22548665664 aW 7:=U _ (F (G (F jl))) (Z (F (F (G jf))) mW)
lemma xZ:T gR aW 10 jD:=N (I (G (F jl))) (E sf J) (by decide +kernel)
lemma sg:X 117469639 ah 6:=U _ (G (H (F jl))) (Z (H (H (I jb))) pc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xW:X l6 aG 9:=O (H (H (F jl))) (E (Z (F (H (F jl))) sg) (E (Z (F (F (H jl))) qb) (E (Y 3963 p9) (E (Y 3963 m7) (E (Y 3963 lS) J))))) (by decide +kernel)
lemma sh:X 58888252800 ak 9:=U _ (I (H (F jl))) (Z (G (F (F jl))) xW)
lemma xX:T gR ak 10 gk:=N (H (F (F jl))) (E sh J) (by decide +kernel)
lemma pG:X 906194304 INP_ALL 6:=U _ (F (F (F jl))) (Y 1742 mY)
lemma si:X mq ah 6:=U _ (I (F (F jl))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xY:T gR ah 10 jW:=N (G (I (F jl))) (E (Y 4091 kL) (E (Y 4091 pG) (E si (E (Y 4091 ou) (E (Y 4091 n8) (E (Y 4091 ov) (E (Y 4091 mb) (E (Y 4091 oM) (E (Y 4091 qT) (E (Y 4091 ox) (E (Y 4091 n5) J))))))))))) (by decide +kernel)
lemma x8:T gR ah 10 gk:=B fY (H (F (F jh))) xX xY
lemma ya:T gR ah 10 jD:=B gg (F (F (F jh))) xZ (rootFree_reqMono (H (I (F jl))) x8)
lemma yc:T gR ah 10 ge:=B js (F (I (F jl))) x9 ya
lemma ye:T gR ah 10 gG:=B g0 (I (F (F jh))) yb yc
lemma yf:T gR ah 10 []:=B gI (G (I (F jh))) yd ye
lemma q4:X gR ah 10:=subRefuteFrom_of_rootFree yf
lemma pH:X j9 ag 8:=U _ (I (I (F jl))) (Z (I (G (I jk))) pF)
lemma mi:X jI INP_ALL 7:=U _ (G (G (I jl))) (Y 1270 kL)
lemma oT:X 47244643116 INP_ALL 4:=U _ (H (G (I jl))) (Y 2738 on)
lemma qe:X fR ag 9:=O (F (G (I jl))) (E pH (E (Y 3839 lG) (E (Y 3839 mi) (E pn (E (Y 3839 nl) (E (Y 3839 lU) (E (Y 3839 oA) (E (Y 3839 oR) (E (Y 3839 oj) (E (Y 3839 oC) (E (Y 3839 oT) (E pA J)))))))))))) (by decide +kernel)
lemma qf:X 56720624896 ag 8:=U _ (I (G (I jl))) (Z (H (H (I jg))) nB)
lemma zd:T gL ag 10 []:=N (G (H (I jl))) (E qe (E qf J)) (by decide +kernel)
lemma sj:X fR ap 9:=O (H (H (I jl))) (E qE (E (Y 3071 lG) (E (Y 3071 mi) (E (Y 3071 nl) (E (Y 3071 lU) (E (Y 3071 oA) (E (Y 3071 oR) (E (Y 3071 oj) (E (Y 3071 oC) (E (Y 3071 oT) (E qn J))))))))))) (by decide +kernel)
lemma yg:X mz ap 8:=U _ (F (H (I jl))) (Z (H (H (I jg))) nB)
lemma y8:T gL ap 10 gG:=N (I (H (I jl))) (E sj (E yg J)) (by decide +kernel)
lemma sk:X fR aw 9:=O (G (F (I jl))) (E rV J) (by decide +kernel)
lemma yz:T fR aT 9 []:=rootFree_of_subRefuteFrom _ (Z (H (F (I jl))) sk)
lemma sl:X j9 af 8:=U _ (F (F (I jl))) (Z (I (F (I jl))) mO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jd:((((((((((checkNodeS fR hO hQ fW 32 32 9 eO)&&(chkTr (unpackSw iH) mH h5 a8 aS))&&(checkNodeS fR hO hQ fW 32 33 9 eP))&&(chkTr (unpackSw 0x6da0d45422488603ce75a1425d42c88e044e6590534c11c77df34d117095) 64424513340 k4 ar bv))&&((((checkNodeS fR hO hQ fW 32 32 9 eQ)&&(chkTr (unpackSw 0x6c55432468423c174b5c98c844765d0454db1cb7dd35971710359528989b41361b0034a11897953156a150f) 3380 gX aj aC))&&(chkTr (unpackSw 0x6c55432468423c174b5c98c84476634e135f59b41961b0034951897a131550f) mH f1 aj au))&&(chkTr (unpackSw 0x6c40c55462438423c174515d5c52db8da45964304b4db1c97c934711729589b41360101318f78f695095221) mF hH aj aH)))&&((((checkNodeS fR hO hQ fW ko 0x9249218a2924923 9 eR)&&(checkNodeS fR hO hQ fW jr 0x9208a2924923 9 eS))&&(ax.all (fun a=>aj.contains a)))&&(checkNodeS fR hO hQ fW fY 37087234339 9 eT)))&&((((gj.all (fun r=>[gI,gT,fY,gg].contains r))&&(chkTr (unpackSw iH) fR fR ao cq))&&(cq.all (fun a=>aj.contains a)))&&(checkNodeS fR hO hQ fW fY 36030269732 9 eU)))&&(((((((chkTr (unpackSw iH) fR fR ad cr)&&(cr.all (fun a=>ac.contains a)))&&(checkNodeS gL kr ks fU jK 2144 10 eV))&&(checkNodeS gS mI mJ fM 32 33 9 bJ))&&((((chkTr (unpackSw gD) gS fV ao bE)&&(checkNodeS gS mI mJ fM 32 32 9 b8))&&(checkNodeS gS mI mJ fM jM 9586980 9 eW))&&(f0.all (fun r=>[i1,f9,gy].contains r))))&&((((checkNodeS gL kr ks fU jK jK 10 eX)&&(chkTr (unpackSw gD) 886050048 gA INP_ALL aL))&&(checkNodeS fR hO hQ fW iZ 0x249249218e49238e3863 9 eY))&&(checkNodeS fR hO hQ fW jT 9445119011731555 9 eZ)))&&((((chkTr (unpackSw gD) gS fV INP_ALL bV)&&(checkNodeS gL kr ks fU jB 2578616305956 10 e0))&&(checkNodeS gL kr ks fU fY 35995666724 10 e1))&&(hW.all (fun r=>[f4,gT,fY,gg,gI].contains r)))))&&(((((((chkTr (unpackSw jo) 57811406197 gL INP_ALL e2)&&(chkTr (unpackSw 0x6c90c354f25585b3e17551435e12cf8c945b64b0454d11d77dd36370f10359b2a189540961b0034951897a130f68950f20f80f) 477218560 g1 INP_ALL bi))&&(checkNodeS 1039654720 540433984 499220736 fU jQ 545925283 9 e3))&&(chkTr (unpackSw 0x6de0d855224c8643c61525d20544ce11759101348d09550f) 64440487680 fR INP_ALL cs))&&((((chkTr (unpackSw jo) 56922213749 fR INP_ALL cs)&&(aV.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x6d40d82558573d374e1525d32cf8d144d04e1db7dd35971910d59328388d40161b00f49518978330908f221) 238608384 f1 ao au))&&(checkNodeS gY o1 n3 fM jM 9054563 9 e4)))&&((((chkTr (unpackSw 0xd05508501525d28d204e4ce7ce11159189100d48d78d08f50f80f) 234939264 hH ac aH)&&(checkNodeS gY o1 n3 fM ko rv 9 ct))&&(aE.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x6e10db54f2438553c97551615c92db8cf44366305d4d11c57d734b71712358b89160f0154831a178931b68908f50980f) 56908537205 gY ag cu)))&&((((cu.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x6c454a74315b5c92d58e144f6424c871b1035952898a140f601487683509) rx f5 ag bz))&&(checkNodeS sT 571631616 76022144 gK 0 0 8 []))&&(checkNodeS o5 571631616 40878211456 sU 32 32 9 e5))))&&(((((((chkTr (unpackSw h9) 11451115 f5 INP_ALL e6)&&(chkTr (unpackSw 0x6e00d455a24284e3c874e15a5e02d48c84426630574dd1c57d134b72111559b28388f40961500948318f79b321) 58888031670 gM INP_ALL cv))&&(chkTr (unpackSw 0x6c40c65432428453c17431585d52d48d74536420544c97cb34771510359b28989541960101348f78f683521) l6 gM INP_ALL cv))&&(chkTr (unpackSw 0x44e14275a2c88e05d4) 25087967255 jF INP_ALL e7))&&((((chkTr (unpackSw 0x6d80c655e24c8643d26550434db1c97e134f717613) 920128896 gx ag aP)&&(chkTr (unpackSw gi) 12249984 kC ah bh))&&(chkTr (unpackSw 0x6c474664305b4d51c97e134f705601) mK im INP_ALL bn))&&(checkNodeS fQ io ip fN fL 0x279a69a69a69a69a69a69a69659659659659659659659659659659659659249249249249249249249238e38e38a28a2 14 e8)))&&((((az.all (fun a=>ah.contains a))&&(az.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x6ca0c954724b84c3c874b15b5d92dd8cb45a6490434c11c57db34312159f2a341b60701519f3156a108f221) mK jX aB a7))&&(chkTr (unpackSw 0x6c40d654a7421545c82da8e044e6430554c91db7e134f70911b5832958a140f61b0034951897a130f683095509) 7633662407 o5 aB bk)))&&((((bk.all (fun a=>az.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma qU:X fR af 9:=O (G (G (G jd))) (E sl J) (by decide +kernel)
lemma yx:T fR ai 9 gO:=rootFree_of_subRefuteFrom _ (Z (H (H (I ji))) qU)
lemma yh:X mH a8 7:=U _ (H (G (G jd))) (Z (F (F (G jf))) mW)
lemma yo:T fR a8 9 []:=N (F (G (G jd))) (E yh J) (by decide +kernel)
lemma sn:X 64424513340 ar 8:=U _ (I (G (G jd))) (Z (G (F (H jk))) qN)
lemma ym:T fR ar 9 nI:=N (G (H (G jd))) (E sn J) (by decide +kernel)
lemma qV:X 3380 aj 4:=U _ (H (H (G jd))) (Z (F (G (G jb))) le)
lemma qW:X mH aj 6:=U _ (F (H (G jd))) (Z (H (H (G jb))) kD)
lemma qX:X mF aj 6:=U _ (I (H (G jd))) (Z (F (I (G jb))) lQ)
lemma yk:T fR ay 9 ke:=N (G (F (G jd))) (E (Y 3582 lU) (E (Z (I (F (G jj))) qV) (E (Z (I (F (G jj))) pl) (E (Z (I (F (G jj))) p0) (E (Z (I (F (G jj))) qW) (E (Z (I (F (G jj))) qX) (E rQ (E (Z (F (F (G jj))) nF) (E (Z (F (F (G jj))) oB) (E (Z (F (F (G jj))) pB) J)))))))))) (by decide +kernel)
lemma yi:T fR ax 9 gF:=N (H (F (G jd))) (E (Y 3838 lU) (E (Z (F (F (G jd))) qV) (E (Z (F (F (G jd))) pl) (E (Z (F (F (G jd))) p0) (E (Z (F (F (G jd))) qW) (E (Z (F (F (G jd))) qX) (E (Z (F (F (G jk))) pH) (E (Z (F (F (G jk))) pA) J)))))))) (by decide +kernel)
lemma yj:T fR aj 9 gj:=N (I (F (G jd))) (E (Y 4094 lU) (E qV (E pl (E p0 (E qW (E qX J)))))) (by decide +kernel)
lemma yl:T fR aj 9 gF:=B gI (F (H (G ji))) yi (rootFree_reqMono (G (I (G jd))) yj)
lemma yn:T fR aj 9 ke:=B gT (H (H (G ji))) yk yl
lemma yp:T fR aj 9 nI:=B fY (I (G (G ji))) ym yn
lemma yq:T fR aj 9 []:=B gg (H (G (G ji))) yo yp
lemma oU:X fR aj 9:=subRefuteFrom_of_rootFree yq
lemma qY:X fR ao 9:=U _ (H (I (G jd))) (Z (F (I (G jd))) oU)
lemma yv:T fR aA 9 gv:=rootFree_of_subRefuteFrom _ (Z (H (G (I jf))) qY)
lemma yr:T fR ay 9 f0:=rootFree_of_subRefuteFrom _ (Z (I (F (G jj))) oU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yu:T fR ac 9 gZ:=N (I (I (G jd))) (E nF (E pE (E n9 (E oB (E (Y 3583 lU) (E (Y 3583 lG) J)))))) (by decide +kernel)
lemma yw:T fR ac 9 f0:=B 63 (H (G (G jj))) yr yu
lemma yy:T fR ac 9 gv:=B f9 (F (G (I jf))) yv yw
lemma yA:T fR ac 9 gO:=B i1 (H (H (I jf))) yx yy
lemma yB:T fR ac 9 []:=B gy (G (H (F jg))) yz yA
lemma qZ:X fR ac 9:=subRefuteFrom_of_rootFree yB
lemma q0:X fR ad 9:=U _ (G (G (H jd))) (Z (H (G (H jd))) qZ)
lemma y6:T gL ad 10 hZ:=N (F (G (H jd))) (E q0 (E mO J)) (by decide +kernel)
lemma yI:T gS aT 9 []:=N (I (G (H jd))) (E rK J) (by decide +kernel)
lemma so:X gS ao 9:=U _ (G (H (H jd))) (Z (G (G (I jb))) pb)
lemma yG:T gS aA 9 gO:=rootFree_of_subRefuteFrom _ (Z (H (G (I jf))) so)
lemma yE:T gS ai 9 kH:=N (H (H (H jd))) (E qw J) (by decide +kernel)
lemma yC:T gS aE 9 f0:=N (I (G (H jd))) (E rS J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yD:T gS ac 9 gm:=N (F (H (H jd))) (E n9 (E nJ (E le (E (Y 3583 oC) J)))) (by decide +kernel)
lemma yF:T gS ac 9 f0:=B f4 (G (H (I jf))) yC yD
lemma yH:T gS ac 9 kH:=B i1 (H (H (I jf))) yE (rootFree_reqMono (I (H (H jd))) yF)
lemma yJ:T gS ac 9 gO:=B f9 (F (G (I jf))) yG yH
lemma yK:T gS ac 9 []:=B gy (G (H (F jg))) yI yJ
lemma sp:X gS ac 9:=subRefuteFrom_of_rootFree yK
lemma y4:T gL ac 10 jx:=N (G (F (H jd))) (E qZ (E sp J)) (by decide +kernel)
lemma q1:X 886050048 INP_ALL 5:=U _ (H (F (H jd))) (Y 1690 j6)
lemma yZ:T fR aw 9 []:=rootFree_of_subRefuteFrom _ sk
lemma yX:T fR af 9 gO:=rootFree_of_subRefuteFrom _ qU
lemma yV:T fR ao 9 gv:=rootFree_of_subRefuteFrom _ qY
lemma yT:T fR aj 9 f0:=rootFree_of_subRefuteFrom _ oU
lemma yR:T fR ag 9 gZ:=rootFree_of_subRefuteFrom _ qe
lemma yP:T fR ap 9 kK:=rootFree_of_subRefuteFrom _ sj
lemma yN:T fR ad 9 j5:=rootFree_of_subRefuteFrom _ q0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yL:T fR ac 9 hB:=N (F (F (H jd))) (E (Y 3583 lU) (E (Y 3583 lG) (E (Y 3583 nl) (E (Y 3583 oA) (E (Y 3583 oR) (E (Y 3583 oC) (E (Y 3583 oT) (E (Y 3583 oj) (E (Y 3583 mi) (E nF (E n9 (E pE (E oB J))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yM:T fR INP_ALL 9 ja:=N (I (F (H jd))) (E lU (E lG (E nl (E oA (E oR (E oC (E oT (E oj (E mi J))))))))) (by decide +kernel)
lemma yO:T fR INP_ALL 9 hB:=B gT (F (H (F jc))) yL yM
lemma yQ:T fR INP_ALL 9 j5:=B fY (G (H (F jc))) yN yO
lemma yS:T fR INP_ALL 9 kK:=B gg (I (I (G jc))) yP yQ
lemma yU:T fR INP_ALL 9 gZ:=B gI (G (H (F ji))) yR yS
lemma yW:T fR INP_ALL 9 f0:=B 63 (I (H (F ji))) yT yU
lemma yY:T fR INP_ALL 9 gv:=B f9 (I (H (G jg))) yV yW
lemma y0:T fR INP_ALL 9 gO:=B i1 (G (H (I jc))) yX yY
lemma y1:T fR INP_ALL 9 []:=B gy (G (G (H jc))) yZ y0
lemma oD:X fR INP_ALL 9:=subRefuteFrom_of_rootFree y1
lemma nm:X gS INP_ALL 8:=U _ (G (I (H jd))) (Y 3770 md)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2:T gL al 10 gj:=N (H (I (H jd))) (E (Y 4079 oh) (E (Y 4079 q1) (E (Y 4079 nG) (E (Y 4079 oD) (E (Y 4079 lN) (E (Y 4079 nm) (E pa J))))))) (by decide +kernel)
lemma y3:T gL INP_ALL 10 hW:=N (F (I (H jd))) (E oh (E q1 (E nG (E oD (E lN (E nm J)))))) (by decide +kernel)
lemma y5:T gL INP_ALL 10 gj:=B f4 (G (H (G jg))) y2 (rootFree_reqMono (I (I (H jd))) y3)
lemma y7:T gL INP_ALL 10 jx:=B gT (F (H (F jc))) y4 y5
lemma y9:T gL INP_ALL 10 hZ:=B fY (G (H (F jc))) y6 y7
lemma ze:T gL INP_ALL 10 gG:=B gg (I (I (G jc))) y8 y9
lemma zf:T gL INP_ALL 10 []:=B gI (G (H (F ji))) zd ze
lemma m9:X gL INP_ALL 10:=subRefuteFrom_of_rootFree zf
lemma nr:X 57811406197 INP_ALL 10:=U _ (G (G (F jd))) (Y 3899 m9)
lemma oE:X 477218560 INP_ALL 6:=U _ (H (G (F jd))) (Y 2746 kN)
lemma ns:X 1039654720 INP_ALL 9:=O (F (G (F jd))) (E q1 (E oE (E nj (E mS (E lP J))))) (by decide +kernel)
lemma nt:X 64440487680 INP_ALL 9:=U _ (I (G (F jd))) (Y 3883 oD)
lemma nu:X 56922213749 INP_ALL 9:=U _ (G (H (F jd))) (Y 3883 oD)
lemma zm:T gY aV 9 []:=rootFree_of_subRefuteFrom _ (Z (H (H (F jd))) px)
lemma zk:T gY ai 9 gt:=rootFree_of_subRefuteFrom _ (Z (H (H (I ji))) qd)
lemma sq:X 238608384 ao 6:=U _ (F (H (F jd))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi:T gY aA 9 gb:=N (I (H (F jd))) (E (Y 3575 nL) (E (Y 3575 l9) (E (Z (H (G (I jf))) qu) (E (Z (H (G (I jf))) sq) J)))) (by decide +kernel)
lemma sr:X 234939264 ac 6:=U _ (G (F (F jd))) (Z (F (I (G jb))) lQ)
lemma zg:T gY aE 9 f2:=N (H (F (F jd))) (E (Y 3567 mh) (E (Z (F (F (F jd))) sr) (E (Y 3567 lR) (E (Y 3567 mR) (E (Y 3567 nL) (E (Y 3567 pX) (E (Y 3567 m7) (E (Z (F (F (F jd))) oH) (E (Y 3567 lS) (E (Y 3567 l9) J)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zh:T gY ac 9 fX:=N (H (F (F jd))) (E (Y 3583 mh) (E sr (E (Y 3583 lR) (E (Y 3583 mR) (E (Y 3583 nL) (E (Y 3583 pX) (E (Y 3583 m7) (E oH (E (Y 3583 lS) (E (Y 3583 l9) J)))))))))) (by decide +kernel)
lemma zj:T gY ac 9 f2:=B f4 (G (H (I jf))) zg zh
lemma zl:T gY ac 9 gb:=B f9 (F (G (I jf))) zi zj
lemma zn:T gY ac 9 gt:=B i1 (H (H (I jf))) zk zl
lemma zo:T gY ac 9 []:=B ik (F (H (I jf))) zm zn
lemma zp:X gY ac 9:=subRefuteFrom_of_rootFree zo
lemma q5:X 56908537205 ag 9:=U _ (I (F (F jd))) (Z (G (I (F jd))) zp)
lemma q6:X rx ag 9:=U _ (H (I (F jd))) (Z (F (H (G jl))) ob)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:X sT az 8:=O (F (I (F jd))) J (by decide +kernel)
lemma ss:X o5 az 9:=O (I (I (F jd))) (E q2 J) (by decide +kernel)
lemma nv:X 11451115 INP_ALL 8:=U _ (G (G (I jd))) (Y 2782 nE)
lemma nx:X 58888031670 INP_ALL 8:=U _ (H (G (I jd))) (Y 1758 lE)
lemma nd:X l6 INP_ALL 8:=U _ (F (G (I jd))) (Y 1758 lE)
lemma ny:X 25087967255 INP_ALL 8:=U _ (I (G (I jd))) (Y 3449 lO)
lemma q7:X 920128896 ag 8:=U _ (G (H (I jd))) (Z (H (F (H jb))) mT)
lemma q8:X 12249984 ah 8:=U _ (H (H (I jd))) (Z (I (F (I jl))) mO)
lemma nz:X mK INP_ALL 7:=U _ (F (H (I jd))) (Y 1270 kL)
lemma Bt:T fQ az 14 ix:=N (I (H (I jd))) (E (Y 3835 m3) (E (Y 3835 nn) (E (Z (G (F (I jd))) q3) (E (Y 3835 nc) (E (Y 3835 np) (E (Y 3835 nq) (E (Z (G (F (I jd))) q4) (E (Y 3835 m9) (E (Y 3835 nr) (E (Y 3835 ns) (E (Z (H (F (I jd))) p7) (E (Z (G (F (I jd))) px) (E (Z (H (F (I jd))) p6) (E (Z (G (F (I jd))) pN) (E (Z (G (F (I jd))) pO) (E (Z (H (F (I jd))) pD) (E (Z (G (F (I jd))) qa) (E (Z (H (F (I jd))) qe) (E (Y 3835 nt) (E (Y 3835 nu) (E (Z (H (F (I jd))) q5) (E rL (E (Z (H (F (I jd))) q6) (E ss (E (Y 3835 nE) (E (Y 3835 nv) (E (Y 3835 lE) (E (Y 3835 nx) (E (Y 3835 nd) (E (Y 3835 lP) (E (Y 3835 kI) (E (Y 3835 lT) (E (Y 3835 m4) (E (Y 3835 md) (E (Y 3835 mf) (E (Y 3835 me) (E (Y 3835 m5) (E (Z (G (F (I jd))) qD) (E (Y 3835 lN) (E (Y 3835 lO) (E (Y 3835 ny) (E (Y 3835 nm) (E (Z (H (F (I jd))) pH) (E (Z (H (F (I jd))) q7) (E sd (E (Z (H (F (I jd))) qf) (E (Z (G (F (I jd))) q8) (E q2 (E (Y 3835 kL) (E (Y 3835 mh) (E (Y 3835 nz) (E (Y 3835 mN) (E (Y 3835 m8) (E (Z (G (F (I jd))) pf) (E (Y 3835 lG) (E (Y 3835 lV) (E (Y 3835 mi) (E (Y 3835 m6) (E (Z (H (F (I jd))) pn) (E (Z (G (F (I jd))) pY) (E (Z (G (F (I jd))) pZ) (E (Z (H (F (I jd))) p4) (E (Y 3835 kO) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma zt:X mK aB 8:=U _ (F (F (I jd))) (Z (G (H (G jf))) oq)
lemma zu:X 7633662407 aB 9:=U _ (I (F (I jd))) (Z (G (I (I jd))) ss)
abbrev oF:List St:=(Rt hJ lu bZ ak fS i5 i6 11).flatMap (kidsL hJ fS i5 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zI:(Rt hJ lu bZ ak fS i5 i6 11).all (fun s=>!isGoalW lu s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zH:(oF.take 5).all (Fn hJ lu lv fS i5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zG:((oF.drop 5).take 2).all (Fn hJ lu lv fS i5 10)=true:=by decide +kernel
abbrev q9:List St:=((oF.drop 7).take 1).flatMap (kidsL hJ fS i5 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zD:((oF.drop 7).take 1).all (fun s=>!isGoalW lu s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zC:(q9.take 13).all (Fn hJ lu lv fS i5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zB:(q9.drop 13).all (Fn hJ lu lv fS i5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:((oF.drop 7).take 1).all (Fn hJ lu lv fS i5 10)=true:=(expandR hJ lu lv fS i5 7 ((oF.drop 7).take 1) zD (all_first q9 (Fn hJ lu lv fS i5 9) 13 zC zB))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zE:(oF.drop 8).all (Fn hJ lu lv fS i5 10)=true:=by decide +kernel
abbrev ra:List St:=(Rt it l3 fg aI fZ jr 0x9218e59638e3 10).flatMap (kidsL it fZ jr 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zN:(Rt it l3 fg aI fZ jr 0x9218e59638e3 10).all (fun s=>!isGoalW l3 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zM:(ra.take 20).all (Fn it l3 l5 fZ jr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zL:(ra.drop 20).all (Fn it l3 l5 fZ jr 9)=true:=by decide +kernel
abbrev rb:List St:=(Rq hJ lu bZ ad ly fS i5 i6 11).flatMap (kidsL hJ fS i5 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zQ:(Rq hJ lu bZ ad ly fS i5 i6 11).all (fun s=>!isGoalW lu s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zP:(rb.take 12).all (Fn hJ lu lv fS i5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zO:(rb.drop 12).all (Fn hJ lu lv fS i5 10)=true:=by decide +kernel
abbrev oG:List St:=(Rq fQ io fm ah ia fN fL 0x279e79e79e79e79e79e79e69a69a69a69a69a69a59659659659659659659659659659649249249249238e38e38a28a2 14).flatMap (kidsL fQ fN fL 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ac:(Rq fQ io fm ah ia fN fL 0x279e79e79e79e79e79e79e69a69a69a69a69a69a59659659659659659659659659659649249249249238e38e38a28a2 14).all (fun s=>!isGoalW io s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ab:(oG.take 9).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Aa:((oG.drop 9).take 1).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9:((oG.drop 10).take 4).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8:(oG.drop 14).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jm:((((((((((chkTr (unpackSw 0xde55a25d85b3d975d14c5c82cb8c94470481d77d535310b88340161b0094951837a132180f) lK sT aB au)&&(au.all (fun a=>az.contains a)))&&(checkNodeS gM kR ky fW 32 32 9 e9))&&(chkTr (unpackSw hC) iV gM aB aL))&&((((aL.all (fun a=>aB.contains a))&&(checkNodeS o6 17213453382 7868580241 fU fY 35996194981 11 fa))&&(chkKill o6 11 14 aB))&&(chkTr (unpackSw 0x6d90c154d24785f3d37591415d32c78df44d6590414cd1c77df35359161b00348f1897a131550f) mn h5 aW aS)))&&((((chkTr (unpackSw 0x6d70d155d2638453cb75d14b5d72c58d146365504f4db1e17c334971712329189161300d19f78d08980f) mL hH ap aH)&&(checkNodeS jw 17181209664 7520977280 fW jM 9582754 10 fb))&&(chkKill jw 10 14 aW))&&(chkTr (unpackSw 0x6dd0d754b2458513e31585cc8d26590534c71c17cd35f71910758129389f40d61b01548918378f32108950980f) rq iW aG a6)))&&((((chkTr (unpackSw 0x6c40c65422418453c37421585d42d38d74556450574e01df7e336170111359f2878874096030154a118d78930f68f089521) 323826880 k4 aG bv)&&(checkNodeS gM kR ky fW jM 8792291 10 fc))&&(chkKill gM 10 14 aG))&&(chkTr (unpackSw 0x6ce0d054f2528513cd7481525c98cb44764204d4c31c77c534170d10159b28788d4196014a178d68308f80f) lr j9 ak bu)))&&(((((((chkTr (unpackSw 0x6d90c155324785f3cd6590414d31c77df34d71910159328789f40d) lt kC ad bh)&&(chkTr (unpackSw 0x6d80c655e24c8643d27531415d92c78df44d6550434db1c97e134f71310159928789f40d61b0034951897a130f) 630458688 f1 ad au))&&(checkNodeS hJ lu lv fS i5 i6 11 bZ))&&(chkTr (unpackSw 0x6db0c955524f8433e114c2d28d20481ce7ce10b29189100718d78d08f221) lr kC ad bh))&&((((chkTr (unpackSw 0x6ca0c954724c8483cb7491435c12c38c24456480614df1e136370311b5992898a140360900f48d19b7a130309520f) lt j9 an bu)&&(chkTr (unpackSw 0x6d90c755324d8413df75a1485d42ce8c246065d04b4d71d17c53631232a389161b00949518f7833210a122180f) lL h5 aU aS))&&(chkTr (unpackSw 0x6c90e155524385b3cf74315b5d52e18c944f6480601e072110959529b88340f61b0034951897a130f6890a1221) 630456357 h5 aU aS))&&(checkNodeS i4 nZ 226525193 fM jr 0x9a59238e28a2 10 fd)))&&((((aU.all (fun a=>ad.contains a))&&(checkNodeS hJ lu lv fS 32 32 11 fe))&&(checkNodeS hJ lu lv fS kE 0x279a69a69a69a69a59649249249248e38a28a28a1 11 ff))&&(ar.all (fun a=>aj.contains a))))&&((((checkNodeS it l3 l5 fZ jr 0x9218e59638e3 10 fg)&&(checkNodeS hJ lu lv fS 32 32 11 fh))&&(ad.all (fun a=>a==63||ar.contains a)))&&(checkNodeS qk 540434020 499220761 fT 32 32 12 fj))))&&(((((((checkNodeS fQ io ip fN fL 0x269a69a69a69a69a69a69a69a59659659659659659659659659659659649249249249249249238e38e38e38a28a28a1 14 fk)&&(ak.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x6dd0d756324b8453d175d1635c52cb8d74516590534df1c77c134d71911f58128789340d01f49f095521) 20406075411 g2 aR aO))&&(chkTr (unpackSw 0x6de0e454624c8583d21585e465d0634c51cb7d735171911f58128789340d61b02148318979530f0a1521) 9177315 h5 aR aS))&&((((checkNodeS j3 17180134498 37594071185 fM lA 141474 10 fl)&&(chkTr (unpackSw 0x6d90cd55324785f3c115204e11108f) jY j3 aV bp))&&(bp.all (fun a=>aR.contains a)))&&(chkKill jY 10 14 aV)))&&((((checkNodeS fQ io ip fN fL 0x279e79e79e79e79e79e79e69a69a69a69a69a69a59659659659659659659659659659649249249249238e38e38a28a2 14 fm)&&(chkTr (unpackSw 0x6e40e15622638603df15b5e42dd8da45965904f4df1d17ce34d71b1035a128388f40161b00948f183789303095221) 55848419328 hH aw aH))&&(chkTr (unpackSw 0x6c55462438413c275d1455dd2db8d945a6630414d91e17df35f71729589341961500349b18978932169520f) mC gl aw aX))&&(chkTr (unpackSw i8) mu gx aw aP)))&&((((chkTr (unpackSw 0x6dd0c555726384b3d175d1455d72cb8e345165d0454d71e37cb35119f221) mw hH ap aH)&&(chkTr (unpackSw 0x6c50d155d2638573cb75114b5c52d78dd46364304f4db1e17d534970b12359160f00948319579b3216890a150f) mx hH ap aH))&&(checkNodeS k6 17716891684 40080834577 fM jQ 596523170 9 fn))&&(chkTr (unpackSw 0x6d30d52548573d874d14f2ce8d16470497cb71f12101b) k6 k6 aw cw))))&&(((((((cw.all (fun a=>ap.contains a))&&(checkNodeS k7 17718202404 40093417489 fU jB 2578633599266 11 fo))&&(chkKill k7 11 14 bA))&&(bA.all (fun a=>aw.contains a)))&&((((chkTr (unpackSw kW) my g2 aJ aO)&&(checkNodeS k8 3148324 47253029128 fQ 0 0 7 []))&&(chkTr (unpackSw 0x54a75b1435c92d58e144f4c858b487) k8 k8 aJ cx))&&(cx.all (fun a=>bA.contains a))))&&((((checkNodeS fR hO hQ fW fY 40307935585 10 fp)&&(chkTr (unpackSw iH) fR fR aT cy))&&(cy.all (fun a=>aJ.contains a)))&&(checkNodeS gW k9 la fU 32 32 11 cz)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma zq:X lK aB 8:=U _ (G (G (G jm))) (Z (H (G (G jm))) q2)
lemma zr:X gM aB 9:=O (F (G (G jm))) (E zq J) (by decide +kernel)
lemma zv:X iV aB 9:=U _ (I (G (G jm))) (Z (G (H (G jm))) zr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zw:X o6 aB 11:=O (H (H (G jm))) (E (Y 4027 ov) (E se (E (Y 4027 oy) (E zt (E zu (E zv J)))))) (by decide +kernel)
lemma Bu:T fQ aB 14 [63,i1,f9,f4,gy,js,gI,gT,gg,fY]:=killP (F (H (G jm))) zw
lemma zx:X mn aW 7:=U _ (I (H (G jm))) (Z (F (F (G jf))) mW)
lemma zy:X mL ap 6:=U _ (G (F (G jm))) (Z (F (I (G jb))) lQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma su:X jw aW 10:=O (H (F (G jm))) (E sf (E zx (E (Z (G (H (G jh))) zy) (E (Y 3067 o9) J)))) (by decide +kernel)
lemma Bv:T fQ aW 14 [63,i1,f9,f4,gy,g0,js,gI,gT,fY]:=killP (F (F (G jm))) su
lemma zz:X rq aG 7:=U _ (I (F (G jm))) (Z (F (G (H jb))) oI)
lemma zA:X 323826880 aG 8:=U _ (G (I (G jm))) (Z (G (F (H jk))) qN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sv:X gM aG 10:=O (H (I (G jm))) (E (Z (F (F (H jl))) qb) (E (Z (F (F (H jl))) qO) (E zz (E zA J)))) (by decide +kernel)
lemma Bw:T fQ aG 14 [63,i1,f9,f4,gy,g0,gI,gT,gg,fY]:=killP (F (I (G jm))) sv
lemma sw:X lr ak 8:=U _ (I (I (G jm))) (Z (G (F (G jk))) pC)
lemma pI:X lt ad 8:=U _ (G (G (H jm))) (Z (I (F (I jl))) mO)
lemma pJ:X 630458688 ad 6:=U _ (H (G (H jm))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zZ:T hJ ak 11 []:=N (F (G (H jm))) (E (Z (I (H (H jc))) ni) (E (Y 2043 lP) (E (Z (I (H (H jc))) n6) (E sw (E (Z (I (H (H jc))) mO) (E (Z (I (H (H jc))) pI) (E (Z (I (H (H jc))) nh) (E (Z (I (H (H jc))) nO) (E (Y 2043 mP) (E (Z (I (H (H jc))) oK) (E (Z (I (H (H jc))) m1) (E (Z (I (H (H jc))) oS) (E (Z (I (H (H jc))) oc) (E (Z (I (H (H jc))) oN) (E (Z (I (H (H jc))) pJ) (E (Y 2043 lF) (E (Y 2043 nl) (E (Z (I (H (H jc))) oo) (E (Y 2043 m7) (E (Z (I (H (H jc))) mU) (E (Z (I (H (H jc))) pu) (E (Z (I (H (H jc))) oa) (E (Z (I (H (H jc))) nD) (E (Z (I (H (H jc))) pv) (E (Y 2043 lC) J))))))))))))))))))))))))) (expandR hJ lu lv fS i5 8 (Rt hJ lu bZ ak fS i5 i6 11) zI (all_first oF (Fn hJ lu lv fS i5 10) 5 zH (all_next oF (Fn hJ lu lv fS i5 10) 5 2 zG (all_next oF (Fn hJ lu lv fS i5 10) 7 1 zF zE))))
lemma oV:X lr ad 8:=U _ (I (G (H jm))) (Z (I (F (I jl))) mO)
lemma sx:X lt an 8:=U _ (G (H (H jm))) (Z (G (F (G jk))) pC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zX:T hJ an 11 gt:=N (F (G (H jm))) (E (Z (G (F (H jc))) ni) (E (Y 2045 lP) (E (Z (G (F (H jc))) n6) (E (Z (G (F (H jc))) oV) (E (Z (G (F (H jc))) mO) (E sx (E (Z (G (F (H jc))) nh) (E (Z (G (F (H jc))) nO) (E (Y 2045 mP) (E (Z (G (F (H jc))) oK) (E (Z (G (F (H jc))) m1) (E (Z (G (F (H jc))) oS) (E (Z (G (F (H jc))) oc) (E (Z (G (F (H jc))) oN) (E (Z (G (F (H jc))) pJ) (E (Y 2045 lF) (E (Y 2045 nl) (E (Z (G (F (H jc))) oo) (E (Y 2045 m7) (E (Z (G (F (H jc))) mU) (E (Z (G (F (H jc))) pu) (E (Z (G (F (H jc))) oa) (E (Z (G (F (H jc))) nD) (E (Z (G (F (H jc))) pv) (E (Y 2045 lC) J))))))))))))))))))))))))) (by decide +kernel)
lemma zJ:X lL aU 7:=U _ (H (H (H jm))) (Z (F (F (G jf))) mW)
lemma zK:X 630456357 aU 7:=U _ (F (H (H jm))) (Z (F (F (G jf))) mW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sy:X i4 aU 10:=O (I (H (H jm))) (E (Z (G (F (H jm))) nO) (E zJ (E zK (E (Z (G (F (H jm))) m1) (E (Z (G (F (H jm))) oc) (E (Y 2039 lF) (E (Z (G (F (H jm))) nD) (E (Y 2039 lC) J)))))))) (by decide +kernel)
lemma zV:T hJ aU 11 gb:=N (H (F (H jm))) (E sy J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zT:T hJ ar 11 f2:=N (F (F (H jm))) (E (Z (G (H (I jh))) ni) (E (Y 2046 lP) (E (Z (G (H (I jh))) n6) (E (Z (G (H (I jh))) oV) (E (Z (G (H (I jh))) mO) (E (Z (G (H (I jh))) pI) (E (Z (G (H (I jh))) nh) (E (Z (G (H (I jh))) nO) (E (Y 2046 mP) (E (Z (G (H (I jh))) oK) (E (Z (G (H (I jh))) m1) (E (Z (G (H (I jh))) oS) (E (Z (G (H (I jh))) oc) (E (Z (G (H (I jh))) oN) (E (Z (G (H (I jh))) pJ) (E (Y 2046 lF) (E (Y 2046 nl) (E (Z (G (H (I jh))) oo) (E (Y 2046 m7) (E (Z (G (H (I jh))) mU) (E (Z (I (F (H jm))) pl) (E (Z (G (H (I jh))) pu) (E (Z (G (H (I jh))) oa) (E (Z (G (H (I jh))) nD) (E (Z (G (H (I jh))) pv) (E (Z (I (F (H jm))) rR) (E (Y 2046 lC) J))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sB:X it aI 10:=O (G (I (H jm))) (E (Z (G (I (F jb))) oS) (E (Z (G (I (F jb))) m1) (E (Z (G (I (F jb))) oK) (E (Z (G (I (F jb))) nD) (E (Z (G (I (F jb))) mU) (E (Z (G (I (F jb))) pJ) (E (Z (G (I (F jb))) oV) (E (Y 2031 lF) J)))))))) (expandR it l3 l5 fZ jr 7 (Rt it l3 fg aI fZ jr 0x9218e59638e3 10) zN (all_first ra (Fn it l3 l5 fZ jr 9) 20 zM zL))
lemma zR:T hJ aI 11 hU:=N (H (I (H jm))) (E sB J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zS:T hJ ad 11 ly:=N (F (G (H jm))) (E ni (E (Y 2047 lP) (E n6 (E oV (E mO (E pI (E nh (E nO (E (Y 2047 mP) (E oK (E m1 (E oS (E oc (E oN (E pJ (E (Y 2047 lF) (E (Y 2047 nl) (E oo (E (Y 2047 m7) (E mU (E pu (E oa (E nD (E pv (E (Y 2047 lC) J))))))))))))))))))))))))) (expandR hJ lu lv fS i5 8 (Rq hJ lu bZ ad ly fS i5 i6 11) zQ (all_first rb (Fn hJ lu lv fS i5 10) 12 zP zO))
lemma zU:T hJ ad 11 hU:=B f4 (I (F (H jc))) zR zS
lemma zW:T hJ ad 11 f2:=B 63 (F (I (H jm))) zT zU
lemma zY:T hJ ad 11 gb:=B f9 (G (I (H jc))) zV zW
lemma z3:T hJ ad 11 gt:=B i1 (H (I (H jc))) zX zY
lemma z4:T hJ ad 11 []:=B ik (F (I (H jc))) zZ z3
lemma qg:X hJ ad 11:=subRefuteFrom_of_rootFree z4
lemma qh:X qk ad 12:=O (I (I (H jm))) (E qg J) (by decide +kernel)
lemma Bx:T fQ ak 14 iy:=N (G (G (F jm))) (E (Z (I (H (H jc))) qh) (E (Y 2043 m3) (E (Y 2043 nn) (E (Z (H (G (F jm))) q3) (E (Y 2043 nc) (E (Z (I (H (H jc))) qg) (E (Y 2043 np) (E (Y 2043 nq) (E (Z (H (G (F jm))) q4) (E (Z (I (H (H jc))) ph) (E (Z (I (H (H jc))) pm) (E (Y 2043 m9) (E (Y 2043 nr) (E (Y 2043 ns) (E (Z (I (H (H jc))) ob) (E (Z (H (G (F jm))) px) (E (Z (H (G (F jm))) pN) (E (Z (H (G (F jm))) pO) (E (Z (I (H (H jc))) pw) (E (Z (H (G (F jm))) qa) (E (Z (I (H (H jc))) q0) (E (Y 2043 nt) (E (Y 2043 nu) (E sh (E (Z (I (H (H jc))) ni) (E (Y 2043 nv) (E (Y 2043 lE) (E (Y 2043 nx) (E (Y 2043 nd) (E (Y 2043 lP) (E (Y 2043 kI) (E (Y 2043 lT) (E (Y 2043 m4) (E (Y 2043 md) (E (Z (I (H (H jc))) n6) (E (Y 2043 mf) (E (Y 2043 me) (E (Y 2043 m5) (E (Y 2043 mg) (E (Y 2043 lN) (E (Y 2043 lO) (E (Y 2043 ny) (E (Y 2043 nm) (E sw (E (Z (I (H (H jc))) mO) (E (Z (I (H (H jc))) pI) (E (Z (H (G (F jm))) q8) (E (Y 2043 kL) (E (Y 2043 mh) (E (Y 2043 nz) (E (Y 2043 mN) (E (Y 2043 m8) (E (Z (I (H (H jc))) nh) (E (Z (H (G (F jm))) pf) (E (Y 2043 lG) (E (Z (I (H (H jc))) pg) (E (Y 2043 lV) (E (Y 2043 mi) (E (Y 2043 m6) (E (Z (I (H (H jc))) nO) (E (Z (H (G (F jm))) pY) (E (Z (H (G (F jm))) pZ) (E (Z (I (H (H jc))) p3) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma z5:X 20406075411 aR 7:=U _ (F (G (F jm))) (Z (F (G (H jg))) m0)
lemma z6:X 9177315 aR 7:=U _ (I (G (F jm))) (Z (F (F (G jf))) mW)
lemma pK:X j3 aR 10:=O (G (H (F jm))) (E rO (E z5 (E z6 J))) (by decide +kernel)
lemma z7:X jY aV 10:=U _ (H (H (F jm))) (Z (F (H (F jm))) pK)
lemma By:T fQ aV 14 [63,i1,f9,f4,gy,g0,js,gI,gg,fY]:=killP (I (H (F jm))) z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bz:T fQ ah 14 ia:=N (G (F (F jm))) (E (Y 4091 nc) (E (Y 4091 m3) (E (Y 4091 nn) (E q3 (E q4 (E (Y 4091 np) (E (Y 4091 nq) (E (Y 4091 m9) (E (Y 4091 nr) (E (Y 4091 ns) (E (Y 4091 nt) (E pN (E px (E pO (E qa (E (Y 4091 oD) (E (Y 4091 nu) (E (Y 4091 nE) (E (Y 4091 nv) (E (Y 4091 lE) (E (Y 4091 nx) (E (Y 4091 nd) (E (Y 4091 lP) (E (Y 4091 kI) (E (Y 4091 lT) (E (Y 4091 m4) (E (Y 4091 md) (E (Y 4091 mf) (E (Y 4091 me) (E (Y 4091 m5) (E (Y 4091 mg) (E qD (E (Y 4091 lN) (E (Y 4091 lO) (E (Y 4091 ny) (E (Y 4091 nm) (E q8 (E (Y 4091 kL) (E (Y 4091 mh) (E (Y 4091 nz) (E (Y 4091 mN) (E (Y 4091 m8) (E pf (E (Y 4091 lG) (E (Y 4091 lV) (E (Y 4091 mi) (E (Y 4091 m6) (E pY (E pZ (E sg (E (Y 4091 kO) (E (Y 4091 lz) (E (Y 4091 mY) (E (Y 4091 kN) (E (Y 4091 mZ) (E (Y 4091 oE) (E (Y 4091 nj) (E (Y 4091 mS) (E (Y 4091 mP) (E (Y 4091 ma) (E (Y 4091 nN) (E (Y 4091 pG) (E si J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR fQ io ip fN fL 11 (Rq fQ io fm ah ia fN fL 0x279e79e79e79e79e79e79e69a69a69a69a69a69a59659659659659659659659659659649249249249238e38e38a28a2 14) Ac (all_first oG (Fn fQ io ip fN fL 13) 9 Ab (all_next oG (Fn fQ io ip fN fL 13) 9 1 Aa (all_next oG (Fn fQ io ip fN fL 13) 10 4 z9 z8))))
lemma Ag:X 55848419328 aw 6:=U _ (H (F (F jm))) (Z (F (I (G jb))) lQ)
lemma sC:X mC aw 8:=U _ (F (F (F jm))) (Z (H (H (I jg))) nB)
lemma Ah:X mu aw 8:=U _ (I (F (F jm))) (Z (H (F (H jb))) mT)
lemma Ad:X mw ap 6:=U _ (G (I (F jm))) (Z (F (I (G jb))) lQ)
lemma Ae:X mx ap 6:=U _ (H (I (F jm))) (Z (F (I (G jb))) lQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Af:X k6 ap 9:=O (F (I (F jm))) (E Ad (E Ae (E (Y 3071 ox) (E (Y 3071 oO) (E (Y 3071 mb) J))))) (by decide +kernel)
lemma Ai:X k6 aw 9:=U _ (I (I (F jm))) (Z (G (G (I jm))) Af)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc:X k7 aw 11:=O (H (G (I jm))) (E rW (E Ag (E sC (E qA (E Ah (E Ai (E (Y 4063 oy) J))))))) (by decide +kernel)
lemma BA:T fQ bA 14 [63,i1,ik,f9,f4,g0,js,gT,gg,fY]:=killP (F (G (I jm))) (Z (I (G (I jm))) rc)
lemma Ak:X my aJ 7:=U _ (G (H (I jm))) (Z (F (G (H jg))) m0)
lemma Aj:X k8 bA 7:=O (H (H (I jm))) J (by decide +kernel)
lemma Al:X k8 aJ 7:=U _ (F (H (I jm))) (Z (I (H (I jm))) Aj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Am:X fR aJ 10:=O (G (F (I jm))) (E py (E (Z (H (H (I jj))) qx) (E (Y 2015 oj) (E Ak (E Al (E (Y 2015 oT) J)))))) (by decide +kernel)
lemma sD:X fR aT 10:=U _ (H (F (I jm))) (Z (F (F (I jm))) Am)
lemma AE:T gW aT 11 []:=N (I (F (I jm))) (E sD J) (by decide +kernel)
abbrev rd:List St:=(Rt fR hO fq ai fW kc 0x259659659659249238a2861 10).flatMap (kidsL fR fW kc 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ap:(Rt fR hO fq ai fW kc 0x259659659659249238a2861 10).all (fun s=>!isGoalW hO s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ao:(rd.take 19).all (Fn fR hO hQ fW kc 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma An:(rd.drop 19).all (Fn fR hO hQ fW kc 9)=true:=by decide +kernel
abbrev nQ:List St:=(Rq gW k9 fv ac gZ fU 0x820820820820820820820820 0x9619659a69a69a69248a1865 11).flatMap (kidsL gW fU 0x820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ax:(Rq gW k9 fv ac gZ fU 0x820820820820820820820820 0x9619659a69a69a69248a1865 11).all (fun s=>!isGoalW k9 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Aw:(nQ.take 7).all (Fn gW k9 la fU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Av:((nQ.drop 7).take 2).all (Fn gW k9 la fU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Au:((nQ.drop 9).take 9).all (Fn gW k9 la fU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma At:((nQ.drop 18).take 2).all (Fn gW k9 la fU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma As:(nQ.drop 20).all (Fn gW k9 la fU 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma je:((((((((((checkNodeS fR hO hQ fW kc 0x259659659659249238a2861 10 fq)&&(chkTr (unpackSw 0x6da0c85602428543ce14c5e465d04b4e31c57d735171b1095a128389540f61b0034951897a130f089521) 14159286 kS aD bs))&&(checkNodeS lc 3149350 13107608 sU jM 8788322 10 fr))&&(chkTr (unpackSw iS) lc lc aA cA))&&((((cA.all (fun a=>aD.contains a))&&(checkNodeS gW k9 la fU 32 32 11 fs))&&(chkTr (unpackSw 0x6da0e05422488543ce1645e465d0634c51cb7d735101f49f0a1521) g2 g2 aQ aO))&&(checkNodeS gu kZ k0 fM lA 141474 10 ft)))&&((((chkTr (unpackSw kn) gu gu ay bP)&&(bP.all (fun a=>aQ.contains a)))&&(checkNodeS gW k9 la fU 32 32 11 fu))&&(chkTr (unpackSw h9) 62292233914 fV ac bK)))&&((((checkNodeS gW k9 la fU 0x820820820820820820820820 0x9619659a69a69a69248a1865 11 fv)&&(chkTr (unpackSw kT) ld gW aq cB))&&(cB.all (fun a=>ac.contains a)))&&(chkKill ld 11 14 b2)))&&(((((((b2.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0x6da0d454e2428603c875a14e5c82d48e04420484c81ce11759129101348d18d09550f20f) mL iW aM a6))&&(chkTr (unpackSw 0x6da0d454e2428603c875a14e5c82d48e04420484c81ce11759129161b01548f1837a130908f509) 20406153216 iW aM a6))&&(chkTr (unpackSw 0x6d70dd56324b8453d17531595df2c78c144d65505b4e11c97c334f72311761f0136a1095) mr f1 ap au))&&((((checkNodeS jw 17181209664 7520977280 fW jQ 613562530 10 fw)&&(aM.all (fun a=>ap.contains a)))&&(chkKill jw 10 14 aM))&&(chkTr (unpackSw 0x6c30db5552498613cf75b1435d52c98e144f64305b4d51c97e134f70561b0034951897a130f683) mA g2 aJ aO)))&&((((chkTr (unpackSw 0x6c10d955324785f3cd7591415d32c78df44d6410594d31c77df34d705683) mB g2 aJ aO)&&(checkNodeS jF 17718050852 40093351953 fZ jB 2513152125089 10 fx))&&(aJ.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6de0d25582468643cc75a14e5d42c28e044865b04f4d51c37e134911129161b00f4951837a130908920f) kX jF aF bQ)))&&((((bQ.all (fun a=>aJ.contains a))&&(chkKill kX 10 14 aF))&&(chkKill jF 10 14 aJ))&&(chkKill fR 10 14 aT))))&&(((((((chkKill k7 11 14 aw)&&(chkTr (unpackSw 0x6d60d45552538573d87571605e12df8e34636550554db1d97dd35771311958928788741f62100948f18d095) sV gu a9 bP))&&(chkKill sV 10 14 a9))&&(chkTr (unpackSw hC) iV gM aY cC))&&((((cC.all (fun a=>aG.contains a))&&(chkKill iV 10 14 aY))&&(chkTr (unpackSw iq) iV jw br bR))&&(bR.all (fun a=>aM.contains a))))&&((((chkKill iV 10 14 br)&&(chkTr (unpackSw iq) iV jw aK cD))&&(cD.all (fun a=>aW.contains a)))&&(chkKill iV 10 14 aK)))&&((((checkNodeS hX ng l7 f6 32 32 11 fy)&&(checkNodeS hX ng l7 f6 32 32 11 b3))&&(chkTr (unpackSw iG) lh lh af bC))&&(chkTr (unpackSw 0x6c80ca54c24784b3c974e1495d22cd8d144f6420474c91c17c534370710158329988741b60900d48f18f78331569508980f) 12483 kx af bg))))&&(((((((chkTr (unpackSw 0x6c90ca54b24784c3c874f1485d12cd8d244e6430474c51c17c134771b10959b29988f40361501549b19b7833096a108950f) 87381 f1 af au)&&(chkTr (unpackSw 0x6c90c854a24b84c3c77551545cb2d78cb4536434c81c57c53417212a341f60f48719f509221) n0 hH af aH))&&(chkTr (unpackSw 0x6c80ca54b24784c3c974e1495d12cd8d244f6420474c51c17c934370710158729988341b60148779b31568909580f) 79059 f1 af au))&&(checkNodeS gM kR ky fW fY 38177220770 9 fz))&&((((chkTr (unpackSw hC) iV gM af cE)&&(cE.all (fun a=>ae.contains a)))&&(checkNodeS hX ng l7 f6 jr 0x8649249a1862 11 fA))&&(af.all (fun a=>a==js||aK.contains a))))&&((((af.all (fun a=>a==gg||br.contains a))&&(af.all (fun a=>a==g0||aY.contains a)))&&(af.all (fun a=>a==gI||a9.contains a)))&&(checkNodeS fQ io ip fN fL 0x269a69a69a69a69a69659659659659659659659659659659659659649249249249249249248e38e38e38e28a28a28a1 14 fB)))&&((((an.all (fun a=>af.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sE:X fR ai 10:=O (G (G (G je))) (E qL (E pC (E (Y 3581 mi) (E qM (E (Z (H (H (I ji))) qI) (E (Y 3581 lU) (E (Y 3581 oR) (E (Y 3581 oj) (E (Y 3581 oC) (E (Y 3581 oT) (E (Z (I (F (F jf))) nF) (E (Z (I (F (F jf))) pB) (E (Z (I (F (F jf))) pE) (E (Z (I (F (F jf))) oB) (E (Z (I (F (F jf))) n9) J))))))))))))))) (expandR fR hO hQ fW kc 7 (Rt fR hO fq ai fW kc 0x259659659659249238a2861 10) Ap (all_first rd (Fn fR hO hQ fW kc 9) 19 Ao An))
lemma AC:T gW ai 11 gO:=N (I (F (I jm))) (E sE J) (by decide +kernel)
lemma Aq:X 14159286 aD 8:=U _ (H (G (G je))) (Z (F (I (H jg))) qy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sF:X lc aD 10:=O (F (G (G je))) (E r3 (E (Z (F (G (G jf))) rG) (E oq (E Aq J)))) (by decide +kernel)
lemma sG:X lc aA 10:=U _ (I (G (G je))) (Z (G (H (G je))) sF)
lemma AA:T gW aA 11 gv:=N (H (H (G je))) (E sG J) (by decide +kernel)
lemma Ar:X g2 aQ 7:=U _ (F (H (G je))) (Z (F (G (H jg))) m0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma re:X gu aQ 10:=O (I (H (G je))) (E mW (E Ar (E (Y 3063 mN) J))) (by decide +kernel)
lemma sH:X gu ay 10:=U _ (G (F (G je))) (Z (H (F (G je))) re)
lemma Ay:T gW ay 11 f0:=N (F (F (G je))) (E sH J) (by decide +kernel)
lemma sI:X 62292233914 ac 9:=U _ (I (F (G je))) (Z (F (H (F jg))) pU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Az:T gW ac 11 gZ:=N (G (I (G je))) (E (Y 3583 oA) (E p5 (E qZ (E pF (E oQ (E r7 (E pB (E ps (E pE (E pT (E po (E oB (E (Y 3583 pe) (E (Y 3583 lU) (E sI (E (Y 3583 pp) J)))))))))))))))) (expandR gW k9 la fU 0x820820820820820820820820 8 (Rq gW k9 fv ac gZ fU 0x820820820820820820820820 0x9619659a69a69a69248a1865 11) Ax (all_first nQ (Fn gW k9 la fU 0x820820820820820820820820 10) 7 Aw (all_next nQ (Fn gW k9 la fU 0x820820820820820820820820 10) 7 2 Av (all_next nQ (Fn gW k9 la fU 0x820820820820820820820820 10) 9 9 Au (all_next nQ (Fn gW k9 la fU 0x820820820820820820820820 10) 18 2 At As)))))
lemma AB:T gW ac 11 f0:=B 63 (H (G (G jj))) Ay Az
lemma AD:T gW ac 11 gv:=B f9 (F (G (I jf))) AA AB
lemma AF:T gW ac 11 gO:=B i1 (H (H (I jf))) AC AD
lemma AG:T gW ac 11 []:=B gy (G (H (F jg))) AE AF
lemma rf:X gW ac 11:=subRefuteFrom_of_rootFree AG
lemma rg:X ld aq 11:=U _ (H (I (G je))) (Z (F (I (G je))) rf)
lemma BB:T fQ b2 14 [63,i1,ik,f9,f4,js,gI,gT,gg,fY]:=killP (I (I (G je))) (Z (G (G (H je))) rg)
lemma AH:X mL aM 7:=U _ (H (G (H je))) (Z (F (G (H jb))) oI)
lemma AI:X 20406153216 aM 7:=U _ (F (G (H je))) (Z (F (G (H jb))) oI)
lemma AJ:X mr ap 6:=U _ (I (G (H je))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rh:X jw aM 10:=O (G (H (H je))) (E AH (E AI (E (Z (H (H (H je))) AJ) (E (Y 3039 ou) (E (Y 3039 o9) J))))) (by decide +kernel)
lemma BC:T fQ aM 14 [63,i1,ik,f9,f4,g0,js,gI,gT,fY]:=killP (F (H (H je))) rh
lemma AK:X mA aJ 7:=U _ (I (H (H je))) (Z (F (G (H jg))) m0)
lemma AL:X mB aJ 7:=U _ (G (F (H je))) (Z (F (G (H jg))) m0)
lemma ri:X jF aJ 10:=O (H (F (H je))) (E (Z (H (H (I jj))) sC) (E (Z (F (F (H je))) p3) (E AK (E AL (E (Y 2015 oe) (E (Y 2015 oh) (E (Y 2015 oP) J))))))) (by decide +kernel)
lemma AM:X kX aF 10:=U _ (I (F (H je))) (Z (G (I (H je))) ri)
lemma BD:T fQ aF 14 [63,i1,ik,f9,f4,g0,gI,gT,gg,fY]:=killP (H (I (H je))) AM
lemma BE:T fQ aJ 14 [63,i1,ik,f9,f4,g0,js,gI,gT,gg]:=killP (F (I (H je))) ri
lemma BF:T fQ aT 14 [63,i1,ik,f9,f4,g0,js,gI,gg,fY]:=killP (I (I (H je))) sD
lemma BG:T fQ aw 14 [63,i1,ik,f9,f4,g0,js,gI,gT,gg,fY]:=killP (G (G (F je))) rc
lemma sJ:X sV a9 10:=U _ (H (G (F je))) (Z (H (F (G je))) re)
lemma BH:T fQ a9 14 [63,ik,f9,f4,gy,g0,js,gT,gg,fY]:=killP (F (G (F je))) sJ
lemma sK:X iV aY 10:=U _ (I (G (F je))) (Z (G (H (F je))) sv)
lemma BI:T fQ aY 14 [63,ik,f9,f4,gy,js,gI,gT,gg,fY]:=killP (H (H (F je))) sK
lemma sL:X iV br 10:=U _ (F (H (F je))) (Z (I (H (F je))) rh)
lemma BJ:T fQ br 14 [63,ik,f9,f4,gy,g0,js,gI,gT,fY]:=killP (G (F (F je))) sL
lemma sM:X iV aK 10:=U _ (H (F (F je))) (Z (F (F (F je))) su)
lemma BK:T fQ aK 14 [63,ik,f9,f4,gy,g0,gI,gT,gg,fY]:=killP (I (F (F je))) sM
lemma AY:T hX a9 11 []:=N (G (I (F je))) (E sJ J) (by decide +kernel)
lemma AW:T hX aY 11 gG:=N (H (I (F je))) (E sK J) (by decide +kernel)
lemma AU:T hX br 11 ge:=N (H (I (F je))) (E sL J) (by decide +kernel)
lemma AS:T hX aK 11 f7:=N (H (I (F je))) (E sM J) (by decide +kernel)
lemma rj:X lh af 9:=U _ (F (I (F je))) (Z (G (I (H jb))) rB)
lemma AO:X 12483 af 4:=U _ (I (I (F je))) (Z (F (F (H jg))) n7)
lemma AP:X 87381 af 6:=U _ (G (G (I je))) (Z (H (H (G jb))) kD)
lemma AQ:X n0 af 6:=U _ (H (G (I je))) (Z (F (I (G jb))) lQ)
lemma AR:X 79059 af 6:=U _ (F (G (I je))) (Z (H (H (G jb))) kD)
lemma AN:X gM ae 9:=O (I (G (I je))) (E o8 (E qb (E qO (E n4 (E (Y 3967 ot) (E (Y 3967 os) J)))))) (by decide +kernel)
lemma rk:X iV af 9:=U _ (G (H (I je))) (Z (H (H (I je))) AN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AT:T hX af 11 gk:=N (F (H (I je))) (E p8 (E qc (E rj (E AO (E AP (E AQ (E AR (E rk J)))))))) (by decide +kernel)
lemma AV:T hX af 11 f7:=B js (I (H (I je))) AS AT
lemma AX:T hX af 11 ge:=B gg (G (F (I je))) AU AV
lemma AZ:T hX af 11 gG:=B g0 (H (F (I je))) AW AX
lemma A0:T hX af 11 []:=B gI (F (F (I je))) AY AZ
lemma qi:X hX af 11:=subRefuteFrom_of_rootFree A0
lemma BL:T fQ an 14 iv:=N (I (F (I je))) (E (Z (G (F (H jc))) qh) (E (Y 2045 m3) (E (Y 2045 nn) (E (Y 2045 oi) (E (Y 2045 nc) (E (Z (G (I (I je))) qi) (E (Z (G (F (H jc))) qg) (E (Z (G (I (I je))) qs) (E (Y 2045 np) (E (Y 2045 nq) (E (Z (G (F (H jc))) ph) (E (Z (G (F (H jc))) pm) (E (Y 2045 m9) (E (Y 2045 nr) (E (Y 2045 ns) (E (Z (G (F (H jc))) ob) (E (Z (G (I (I je))) qc) (E (Z (G (I (I je))) qd) (E (Z (G (I (I je))) rj) (E (Z (G (I (I je))) qr) (E (Z (G (F (H jc))) pw) (E (Z (G (I (I je))) qQ) (E (Z (G (I (I je))) qU) (E (Y 2045 nt) (E (Y 2045 nu) (E (Z (G (F (H jc))) ni) (E (Z (G (I (I je))) rk) (E (Y 2045 nv) (E (Y 2045 lE) (E (Y 2045 nx) (E (Y 2045 nd) (E (Y 2045 lP) (E (Y 2045 kI) (E (Y 2045 lT) (E (Y 2045 m4) (E (Y 2045 md) (E (Y 2045 m2) (E (Z (G (F (H jc))) n6) (E (Z (G (I (I je))) qq) (E (Y 2045 mf) (E (Y 2045 me) (E (Y 2045 m5) (E (Y 2045 mg) (E (Y 2045 lN) (E (Y 2045 lO) (E (Y 2045 ny) (E (Y 2045 nm) (E (Z (G (F (H jc))) oV) (E (Z (G (I (I je))) p8) (E (Z (G (F (H jc))) mO) (E (Z (G (I (I je))) sl) (E sx (E (Y 2045 kL) (E (Y 2045 mh) (E (Y 2045 nz) (E (Y 2045 mN) (E (Y 2045 m8) (E (Z (G (F (H jc))) nh) (E (Y 2045 lG) (E (Z (G (I (I je))) qo) (E (Z (G (I (I je))) qp) (E (Z (G (F (H jc))) pg) (E (Y 2045 lV) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev kJ:List St:=(Rq fQ io fK INP_ALL hV fN fL 0x28a28a28a279e79e79e79e79e79e79e79e79a69a69a69a69a59659659659659659659659659659249248e38e38a28a2 14).flatMap (kidsL fQ fN fL 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bs:(Rq fQ io fK INP_ALL hV fN fL 0x28a28a28a279e79e79e79e79e79e79e79e79a69a69a69a69a59659659659659659659659659659249248e38e38a28a2 14).all (fun s=>!isGoalW io s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Br:(kJ.take 1).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bq:((kJ.drop 1).take 2).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bp:((kJ.drop 3).take 4).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bo:((kJ.drop 7).take 1).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bn:((kJ.drop 8).take 2).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bm:((kJ.drop 10).take 4).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bl:((kJ.drop 14).take 1).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bk:((kJ.drop 15).take 2).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bj:((kJ.drop 17).take 6).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi:((kJ.drop 23).take 2).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bh:((kJ.drop 25).take 4).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bg:((kJ.drop 29).take 7).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bf:((kJ.drop 36).take 5).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Be:(kJ.drop 41).all (Fn fQ io ip fN fL 13)=true:=by decide +kernel
abbrev Cg:List ℕ:=[3835,4027,3067,3963,2043,3579,4091,3807,3999,3039,3935,2015,3551,4063,3837,4029,3069,3965,2045,3581,4093,3831,4023,3063,3959,2039,3575,4087,3838,4030,3070,3966,2046,3582,4094,3823,4015,3055,3951,2031,3567,4079,3839,4031,3071,3967,2047,3583,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jJ:((((((((((checkNodeS fQ io ip fN fL 0x279e69a69a69a69a69a69a59659659659659659659659659659659649249249249249249249248e38e38e38a28a28a2 14 fC)&&(chkKill hX 11 14 af))&&(chkKill lc 10 14 aD))&&(chkKill ld 11 14 a1))&&((((a1.all (fun a=>aq.contains a))&&(chkKill gu 10 14 aQ))&&(chkTr (unpackSw iG) l8 hX ae cF))&&(cF.all (fun a=>af.contains a))))&&((((chkKill l8 11 14 a5)&&(chkKill i4 10 14 aU))&&(chkKill lc 10 14 aA))&&(chkTr (unpackSw 0x6c40c65422438453c17421585d42d58d74536430554c81c97cb34770911558329b88941960101348718f78f695221) rx f5 ao bz)))&&((((chkTr (unpackSw iI) i4 i4 ao cG)&&(cG.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x6d60d85532558543d77585c12c38c24456530414d91db7d335d71910159f2a189341361f48d18f69550f80f) lt ka ao bx))&&(chkTr (unpackSw 0x6d40d65532558583d77421535c12c38d34450544d91db7d935d71b11558728988340949f1a13030a152120f) 119275527 f1 ao au)))&&(((((((checkNodeS fQ io ip fN fL 0x289e79e79e79e79e79e79e79e69a69a69a69a69a59659659659659659659659659659249249249248e38e38e38a28a2 14 fD)&&(chkTr (unpackSw 0xda55925d85b3de7591545d32d78d54534c11c57c334171b10359f2a38a141561b0034871a178930950980f) 54761045235 gN aj bw))&&(chkTr (unpackSw i9) 10226151 kC aj bh))&&(checkNodeS fQ io ip fN fL 0x279e79e79e69a69a69a69a69a69a59659659659659659659659659659659659659249249249249249248e38e38a28a2 14 fE))&&((((chkKill j3 10 14 aR)&&(chkTr (unpackSw iI) mM k7 ap cH))&&(cH.all (fun a=>aw.contains a)))&&(chkKill mM 11 14 a8)))&&((((chkTr (unpackSw 0x6de0e45582528463cc75b1615d52cf8c344965d0634d71d17c534b01f18d0a120f) 7190235 jw bd bR)&&(chkKill 7190235 10 14 bd))&&(checkNodeS fQ io ip fN fL 0x279e79e69a69a69a69a69a69a69a59659659659659659659659659659659659659249249249248e38e38e38a28a28a1 14 fF))&&(chkKill gu 10 14 ay)))&&((((checkNodeS fQ io ip fN jB 2514243180898 14 fG)&&(chkTr (unpackSw 0x6c20c65452468433c175a15a5dd2c28db45964e0594d11c17cf34d71111129189541360f01b4951837a132108f221) o7 jF a4 bQ))&&(chkKill o7 10 14 a4))&&(chkTr (unpackSw h9) j0 j3 bj bp))))&&(((((((chkKill j0 10 14 bj)&&(chkTr (unpackSw 0x6c10d955f2478533cd7465e46424e071910159328789f40d60149f683521) fV j3 bl bp))&&(chkKill fV 10 14 bl))&&(chkKill l8 11 14 aN))&&((((chkKill it 10 14 aI)&&(chkTr (unpackSw 0x6c10d955324785f3cd746642705683) fV j3 aE bp))&&(chkKill fV 10 14 aE))&&(chkTr (unpackSw iz) ml gN al bw)))&&((((chkTr (unpackSw i9) 664537575 ga al bO)&&(chkTr (unpackSw 0x29e1d81922462245e459b4d548f54352115e11d05b0110dd0a341934f3d939f89a7e185b71c) 352408917 15175737 INP_ALL fH))&&(checkNodeS fQ io ip fN fL 0x279e79e79e79e79e79e79e79e79a69a69a69a69a59659659659659659659659659659649249249249248e38e38a28a2 14 fI))&&(checkNodeS fQ io ip fN fL 0x279e79e79e79e79e79a69a69a69a69a69a59659659659659659659659659659659659249249249249248e38e38a28a2 14 fJ)))&&((((chkKill ld 11 14 aq)&&(chkKill mM 11 14 ap))&&(chkKill l8 11 14 ae))&&(chkKill qk 12 14 ad))))&&(((((((chkKill gW 11 14 ac)&&(checkNodeS fQ io ip fN fL 0x28a28a28a279e79e79e79e79e79e79e79e79a69a69a69a69a59659659659659659659659659659249248e38e38a28a2 14 fK))&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma BM:T fQ ai 14 iu:=N (G (G (G jJ))) (E (Y 3581 m3) (E (Y 3581 nn) (E (Y 3581 oi) (E (Y 3581 nc) (E (Z (H (H (I ji))) qi) (E (Z (I (F (F jf))) rf) (E (Z (H (H (I ji))) qs) (E (Y 3581 np) (E (Y 3581 nq) (E (Y 3581 m9) (E (Y 3581 nr) (E sE (E (Y 3581 ns) (E (Z (I (F (F jf))) pR) (E (Z (I (F (F jf))) pU) (E (Z (I (F (F jf))) qK) (E (Z (H (H (I ji))) qc) (E (Z (H (H (I ji))) qd) (E (Z (H (H (I ji))) rj) (E (Z (I (F (F jf))) p5) (E (Z (H (H (I ji))) qr) (E (Z (H (H (I ji))) qQ) (E (Y 3581 nt) (E (Y 3581 nu) (E (Z (H (H (I ji))) rk) (E (Z (I (F (F jf))) sI) (E (Z (I (F (F jf))) sp) (E (Y 3581 nv) (E (Y 3581 lE) (E (Y 3581 nx) (E (Y 3581 nd) (E (Y 3581 lP) (E (Y 3581 kI) (E (Y 3581 lT) (E (Y 3581 m4) (E (Y 3581 m2) (E (Z (H (H (I ji))) qq) (E (Y 3581 mf) (E (Y 3581 me) (E (Y 3581 m5) (E (Y 3581 mg) (E (Y 3581 lN) (E (Y 3581 lO) (E (Y 3581 ny) (E (Z (I (F (F jf))) pF) (E qL (E qw (E (Z (H (H (I ji))) p8) (E pC (E (Y 3581 kL) (E (Y 3581 mh) (E (Y 3581 nz) (E (Y 3581 mN) (E (Y 3581 m8) (E (Z (I (F (F jf))) oL) (E (Z (I (F (F jf))) nC) (E (Z (H (H (I ji))) qp) (E (Y 3581 lV) (E (Y 3581 mi) (E (Y 3581 m6) (E qM (E (Y 3581 kO) (E (Y 3581 lz) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma BN:T fQ af 14 [63,ik,f9,f4,gy,g0,js,gI,gT,gg,fY]:=killP (H (G (G jJ))) qi
lemma BO:T fQ aD 14 [63,i1,ik,f4,gy,g0,js,gT,gg,fY]:=killP (F (G (G jJ))) sF
lemma BP:T fQ a1 14 [63,i1,ik,f4,gy,js,gI,gT,gg,fY]:=killP (I (G (G jJ))) (Z (G (H (G jJ))) rg)
lemma BQ:T fQ aQ 14 [63,i1,ik,f4,gy,g0,js,gI,gT,fY]:=killP (H (H (G jJ))) re
lemma rl:X l8 ae 11:=U _ (F (H (G jJ))) (Z (I (H (G jJ))) qi)
lemma BR:T fQ a5 14 [63,i1,ik,f4,gy,g0,gI,gT,gg,fY]:=killP (G (F (G jJ))) (Z (H (I (F jg))) rl)
lemma BS:T fQ aU 14 [63,i1,ik,f4,gy,g0,js,gI,gT,gg]:=killP (H (F (G jJ))) sy
lemma BT:T fQ aA 14 [63,i1,ik,f4,gy,g0,js,gI,gg,fY]:=killP (F (F (G jJ))) sG
lemma A3:X rx ao 9:=U _ (I (F (G jJ))) (Z (F (H (G jl))) ob)
lemma A4:X i4 ao 9:=U _ (G (I (G jJ))) (Z (H (I (G jJ))) ni)
lemma A5:X lt ao 8:=U _ (F (I (G jJ))) (Z (I (G (I jk))) pF)
lemma A6:X 119275527 ao 6:=U _ (I (I (G jJ))) (Z (H (H (G jb))) kD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BU:T fQ ao 14 ic:=N (G (G (H jJ))) (E (Y 4087 m3) (E (Y 4087 nn) (E (Y 4087 oi) (E (Y 4087 nc) (E (Y 4087 nq) (E rI (E (Y 4087 np) (E rU (E (Y 4087 m9) (E (Y 4087 nr) (E (Y 4087 ns) (E qY (E A3 (E A4 (E pS (E (Y 4087 nt) (E (Y 4087 nu) (E so (E (Y 4087 md) (E (Y 4087 nv) (E (Y 4087 lE) (E (Y 4087 nx) (E (Y 4087 nd) (E (Y 4087 lP) (E (Y 4087 kI) (E (Y 4087 lT) (E (Y 4087 m4) (E (Y 4087 m2) (E (Y 4087 mf) (E (Y 4087 me) (E (Y 4087 m5) (E (Y 4087 mg) (E (Y 4087 lN) (E (Y 4087 lO) (E (Y 4087 ny) (E A5 (E qR (E (Y 4087 kL) (E (Y 4087 mh) (E (Y 4087 nz) (E (Y 4087 mN) (E (Y 4087 m8) (E qv (E (Y 4087 lG) (E (Y 4087 lV) (E (Y 4087 mi) (E (Y 4087 m6) (E (Y 4087 kO) (E (Y 4087 lz) (E (Y 4087 mY) (E (Y 4087 kN) (E (Y 4087 mZ) (E (Y 4087 oE) (E (Y 4087 nj) (E (Y 4087 mP) (E (Y 4087 ma) (E (Y 4087 nN) (E (Y 4087 pG) (E (Y 4087 od) (E (Y 4087 nP) (E A6 (E sq (E (Y 4087 ow) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma rm:X 54761045235 aj 9:=U _ (H (G (H jJ))) (Z (H (I (F jk))) qP)
lemma rn:X 10226151 aj 8:=U _ (F (G (H jJ))) (Z (I (F (I jl))) mO)
lemma BV:T fQ ax 14 il:=N (I (G (H jJ))) (E (Y 3838 m3) (E (Y 3838 nn) (E (Y 3838 oi) (E (Y 3838 nc) (E (Y 3838 np) (E (Y 3838 nq) (E (Y 3838 m9) (E (Y 3838 nr) (E (Y 3838 ns) (E (Z (F (F (G jk))) p7) (E (Z (F (F (G jk))) p6) (E (Z (F (F (G jk))) pD) (E (Z (F (F (G jk))) qS) (E (Z (F (F (G jd))) oU) (E (Y 3838 nt) (E (Y 3838 nu) (E (Z (F (F (G jk))) q5) (E rP (E (Z (F (F (G jk))) q6) (E (Z (F (F (G jd))) rm) (E (Y 3838 nE) (E (Y 3838 nv) (E (Y 3838 lE) (E (Y 3838 nx) (E (Y 3838 nd) (E (Y 3838 lP) (E (Y 3838 kI) (E (Y 3838 lT) (E (Y 3838 m4) (E (Y 3838 md) (E (Y 3838 m2) (E (Y 3838 mf) (E (Y 3838 me) (E (Y 3838 m5) (E (Y 3838 mg) (E (Z (F (F (G jk))) qG) (E (Y 3838 lO) (E (Y 3838 ny) (E (Y 3838 nm) (E r5 (E (Z (F (F (G jd))) pt) (E (Z (F (F (G jk))) pH) (E (Z (F (F (G jk))) q7) (E (Z (F (F (G jk))) qf) (E (Z (F (F (G jd))) rn) (E (Y 3838 kL) (E (Y 3838 mh) (E (Y 3838 nz) (E (Y 3838 mN) (E (Y 3838 m8) (E (Y 3838 lG) (E (Y 3838 lV) (E (Y 3838 mi) (E (Y 3838 m6) (E (Z (F (F (G jk))) pn) (E (Z (F (F (G jd))) qF) (E (Z (F (F (G jk))) p4) (E (Y 3838 kO) (E (Y 3838 lz) (E (Y 3838 mY) (E (Y 3838 kN) (E (Y 3838 mZ) (E (Y 3838 oE) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma BW:T fQ aR 14 [i1,ik,f9,f4,gy,js,gI,gT,gg,fY]:=killP (G (H (H jJ))) pK
lemma sN:X mM ap 11:=U _ (H (H (H jJ))) (Z (F (H (H jJ))) rc)
lemma BX:T fQ a8 14 [i1,ik,f9,f4,gy,g0,js,gI,gT,fY]:=killP (I (H (H jJ))) (Z (I (H (I jh))) sN)
lemma A7:X 7190235 bd 10:=U _ (G (F (H jJ))) (Z (I (H (F je))) rh)
lemma BY:T fQ bd 14 [i1,ik,f9,f4,gy,g0,gI,gT,gg,fY]:=killP (H (F (H jJ))) A7
lemma BZ:T fQ ar 14 ir:=N (F (F (H jJ))) (E (Z (G (H (I jh))) qh) (E (Y 2046 m3) (E (Y 2046 nn) (E (Y 2046 oi) (E (Y 2046 nc) (E (Z (G (H (I jh))) qg) (E (Y 2046 np) (E (Y 2046 nq) (E (Z (G (H (I jh))) ph) (E (Z (G (H (I jh))) pm) (E (Y 2046 m9) (E (Y 2046 nr) (E (Y 2046 ns) (E (Z (G (H (I jh))) ob) (E (Z (G (H (I jh))) pw) (E (Z (I (F (H jm))) oU) (E (Y 2046 nt) (E (Y 2046 nu) (E (Z (G (H (I jh))) ni) (E (Z (I (F (H jm))) rm) (E (Y 2046 nv) (E (Y 2046 lE) (E (Y 2046 nx) (E (Y 2046 nd) (E (Y 2046 lP) (E (Y 2046 kI) (E (Y 2046 lT) (E (Y 2046 m4) (E (Y 2046 md) (E (Y 2046 m2) (E (Z (G (H (I jh))) n6) (E (Y 2046 mf) (E (Y 2046 me) (E (Y 2046 m5) (E (Y 2046 mg) (E (Y 2046 lN) (E (Y 2046 lO) (E (Y 2046 ny) (E (Y 2046 nm) (E (Z (G (H (I jh))) oV) (E (Z (I (F (H jm))) pt) (E (Z (G (H (I jh))) mO) (E sn (E (Z (G (H (I jh))) pI) (E (Z (I (F (H jm))) rn) (E (Y 2046 kL) (E (Y 2046 mh) (E (Y 2046 nz) (E (Y 2046 mN) (E (Y 2046 m8) (E (Z (G (H (I jh))) nh) (E (Y 2046 lG) (E (Z (G (H (I jh))) pg) (E (Y 2046 lV) (E (Y 2046 mi) (E (Y 2046 m6) (E (Z (G (H (I jh))) nO) (E (Z (I (F (H jm))) qF) (E (Z (G (H (I jh))) p3) (E (Y 2046 kO) (E (Y 2046 mY) (E (Y 2046 kN) (E (Y 2046 mZ) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma B0:T fQ ay 14 [i1,ik,f9,f4,gy,g0,js,gI,gg,fY]:=killP (I (F (H jJ))) sH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B1:T fQ aj 14 hY:=N (G (I (H jJ))) (E (Y 4094 nc) (E (Y 4094 nd) (E pt (E oU (E r8 (E rn (E rm J))))))) (by decide +kernel)
lemma A8:X o7 a4 10:=U _ (H (I (H jJ))) (Z (G (I (H je))) ri)
lemma B2:T fQ a4 14 [63,i1,ik,f9,gy,g0,js,gT,gg,fY]:=killP (F (I (H jJ))) A8
lemma A9:X j0 bj 10:=U _ (I (I (H jJ))) (Z (F (H (F jm))) pK)
lemma B3:T fQ bj 14 [63,i1,ik,f9,gy,js,gI,gT,gg,fY]:=killP (G (G (F jJ))) A9
lemma Ba:X fV bl 10:=U _ (H (G (F jJ))) (Z (F (H (F jm))) pK)
lemma B4:T fQ bl 14 [63,i1,ik,f9,gy,g0,js,gI,gT,fY]:=killP (F (G (F jJ))) Ba
lemma B5:T fQ aN 14 [63,i1,ik,f9,gy,g0,gI,gT,gg,fY]:=killP (I (G (F jJ))) (Z (G (H (H jb))) rl)
lemma B6:T fQ aI 14 [63,i1,ik,f9,gy,g0,js,gI,gT,gg]:=killP (G (H (F jJ))) sB
lemma Bb:X fV aE 10:=U _ (H (H (F jJ))) (Z (F (H (F jm))) pK)
lemma B7:T fQ aE 14 [63,i1,ik,f9,gy,g0,js,gI,gg,fY]:=killP (F (H (F jJ))) Bb
lemma Bc:X ml al 9:=U _ (I (H (F jJ))) (Z (H (I (F jk))) qP)
lemma Bd:X 664537575 al 9:=U _ (G (F (F jJ))) (Z (H (G (G jl))) r9)
lemma sO:X 352408917 INP_ALL 6:=U _ (H (F (F jJ))) (Y 3661 og)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B8:T fQ al 14 ii:=N (F (F (F jJ))) (E (Y 4079 m3) (E (Y 4079 nn) (E rT (E (Y 4079 nc) (E (Y 4079 np) (E (Y 4079 nq) (E (Y 4079 m9) (E (Y 4079 nr) (E (Y 4079 ns) (E qB (E pb (E Bc (E sc (E (Y 4079 oD) (E (Y 4079 nt) (E (Y 4079 nu) (E Bd (E (Y 4079 nv) (E (Y 4079 lE) (E (Y 4079 nx) (E (Y 4079 nd) (E (Y 4079 lP) (E (Y 4079 kI) (E (Y 4079 lT) (E (Y 4079 m4) (E (Y 4079 m2) (E (Y 4079 mf) (E (Y 4079 me) (E (Y 4079 m5) (E (Y 4079 mg) (E (Y 4079 lN) (E (Y 4079 lO) (E (Y 4079 ny) (E (Y 4079 nm) (E rY (E pM (E rJ (E (Y 4079 kL) (E (Y 4079 mh) (E (Y 4079 nz) (E (Y 4079 mN) (E (Y 4079 m8) (E (Y 4079 lG) (E (Y 4079 lV) (E (Y 4079 mi) (E (Y 4079 m6) (E (Y 4079 kO) (E (Y 4079 lz) (E (Y 4079 mY) (E (Y 4079 kN) (E (Y 4079 mZ) (E (Y 4079 oE) (E (Y 4079 nj) (E (Y 4079 mS) (E (Y 4079 mP) (E (Y 4079 ma) (E (Y 4079 nN) (E (Y 4079 pG) (E (Y 4079 od) (E (Y 4079 nP) (E (Y 4079 oe) (E (Y 4079 og) (E (Y 4079 sO) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B9:T fQ ag 14 ij:=N (I (F (F jJ))) (E (Y 3839 m3) (E (Y 3839 nn) (E (Y 3839 oi) (E (Y 3839 nc) (E (Y 3839 np) (E (Y 3839 nq) (E (Y 3839 m9) (E (Y 3839 nr) (E (Y 3839 ns) (E p7 (E p6 (E pD (E qS (E qe (E (Y 3839 nt) (E (Y 3839 nu) (E q5 (E q6 (E (Y 3839 nE) (E (Y 3839 nv) (E (Y 3839 lE) (E (Y 3839 nx) (E (Y 3839 nd) (E (Y 3839 lP) (E (Y 3839 kI) (E (Y 3839 lT) (E (Y 3839 m4) (E (Y 3839 md) (E (Y 3839 m2) (E (Y 3839 mf) (E (Y 3839 me) (E (Y 3839 m5) (E (Y 3839 mg) (E qG (E (Y 3839 lN) (E (Y 3839 lO) (E (Y 3839 ny) (E (Y 3839 nm) (E pH (E q7 (E qf (E (Y 3839 kL) (E (Y 3839 mh) (E (Y 3839 nz) (E (Y 3839 mN) (E (Y 3839 m8) (E (Y 3839 lG) (E (Y 3839 lV) (E (Y 3839 mi) (E (Y 3839 m6) (E pn (E p4 (E (Y 3839 kO) (E (Y 3839 lz) (E (Y 3839 mY) (E (Y 3839 kN) (E (Y 3839 mZ) (E (Y 3839 oE) (E (Y 3839 nj) (E (Y 3839 mS) (E (Y 3839 mP) (E (Y 3839 ma) (E (Y 3839 nN) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Ca:T fQ aq 14 [63,i1,ik,f9,f4,gy,js,gI,gT,gg,fY]:=killP (G (I (F jJ))) rg
lemma Cb:T fQ ap 14 [63,i1,ik,f9,f4,gy,g0,js,gI,gT,fY]:=killP (H (I (F jJ))) sN
lemma Cc:T fQ ae 14 [63,i1,ik,f9,f4,gy,g0,gI,gT,gg,fY]:=killP (F (I (F jJ))) rl
lemma Cd:T fQ ad 14 [63,i1,ik,f9,f4,gy,g0,js,gI,gT,gg]:=killP (I (I (F jJ))) qh
lemma Ce:T fQ ac 14 [63,i1,ik,f9,f4,gy,g0,js,gI,gg,fY]:=killP (G (G (I jJ))) rf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cf:T fQ INP_ALL 14 hV:=N (H (G (I jJ))) (E nn (E oi (E nc (E m3 (E np (E nq (E m9 (E nr (E ns (E nt (E nu (E oD (E nv (E nx (E nd (E lT (E m4 (E ny (E md (E lN (E nE (E lE (E lP (E kI (E m2 (E mf (E me (E m5 (E mg (E lO (E nm (E mh (E nz (E mN (E m8 (E kL (E m6 (E lG (E lV (E mi (E mS (E pG (E sO (E kO (E lz (E mY (E kN (E mZ (E oE (E nj (E mP (E ma (E nN (E od (E nP (E oe (E og (E ov (E nl (E p9 (E kf (E ou (E n8 J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR fQ io ip fN fL 11 (Rq fQ io fK INP_ALL hV fN fL 0x28a28a28a279e79e79e79e79e79e79e79e79a69a69a69a69a59659659659659659659659659659249248e38e38a28a2 14) Bs (all_first kJ (Fn fQ io ip fN fL 13) 1 Br (all_next kJ (Fn fQ io ip fN fL 13) 1 2 Bq (all_next kJ (Fn fQ io ip fN fL 13) 3 4 Bp (all_next kJ (Fn fQ io ip fN fL 13) 7 1 Bo (all_next kJ (Fn fQ io ip fN fL 13) 8 2 Bn (all_next kJ (Fn fQ io ip fN fL 13) 10 4 Bm (all_next kJ (Fn fQ io ip fN fL 13) 14 1 Bl (all_next kJ (Fn fQ io ip fN fL 13) 15 2 Bk (all_next kJ (Fn fQ io ip fN fL 13) 17 6 Bj (all_next kJ (Fn fQ io ip fN fL 13) 23 2 Bi (all_next kJ (Fn fQ io ip fN fL 13) 25 4 Bh (all_next kJ (Fn fQ io ip fN fL 13) 29 7 Bg (all_next kJ (Fn fQ io ip fN fL 13) 36 5 Bf Be))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ch:X 68719476735 INP_ALL 14:=coverTop (masks:=Cg) (by decide +kernel) (E Bt (E Bu (E Bv (E Bw (E Bx (E By (E Bz (E BA (E BB (E BC (E BD (E BE (E BF (E BG (E BH (E BI (E BJ (E BK (E BL (E BM (E BN (E BO (E BP (E BQ (E BR (E BS (E BT (E BU (E BV (E BW (E BX (E BY (E BZ (E B0 (E B1 (E B2 (E B3 (E B4 (E B5 (E B6 (E B7 (E B8 (E B9 (E Ca (E Cb (E Cc (E Cd (E Ce (E Cf J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all Ch

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (17753865830 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (17753865830 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125476__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [20, 22]⟩, ⟨.not, [24]⟩, ⟨.or, [23, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125476__k15_aux

open PEqualNP.Outside.V_meta_125476__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125476__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
