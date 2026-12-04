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
abbrev A0:=2145
abbrev A3:=721599168
abbrev A4:=285605888
abbrev A5:=221564928
abbrev A6:=352407573
abbrev A7:=664694784
abbrev A8:=270663736
abbrev A9:=973316154
abbrev AZ:=562298913
abbrev Ba:=221564941
abbrev Bb:=477216796
abbrev Bc:=939757112
abbrev Bd:=425984025
abbrev Be:=369190272
abbrev Bf:=738380544
abbrev Bg:=255652800
abbrev Bh:=419534400
abbrev Bi:=886050100
abbrev j0:=0x4e350554b49d5d180284879a8ce20419c2d038631e01b
abbrev j3:=766955565
abbrev j4:=903089525
abbrev j5:=56922430837
abbrev j9:=2181570690
abbrev jA:=46182346795
abbrev jB:=34905131040
abbrev jE:=67612438462
abbrev jF:=67628691328
abbrev jG:=8726282760
abbrev jJ:=0x7ffffffffffffffffffffff
abbrev jL:=1090785345
abbrev jO:=17452565520
abbrev jR:=0x4c850954a58748b5cc89f40d101719
abbrev jS:=0x5167ce81084f89178d8d220a08469c
abbrev jV:=4363141380
abbrev jX:=44722196521
abbrev jo:=0x7ffffffffffffffffffffffff
abbrev jp:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev jq:=0x7fffffffffffffff
abbrev jr:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev js:=68719476735
abbrev jt:=33294251968
abbrev ju:=31146235712
abbrev jv:=29451093696
abbrev jx:=0xfffffffffffffffffffffffffffffffffffffff
abbrev jy:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jz:=0xffffffffffffffff
abbrev k8:=2233928386592
abbrev k9:=66572251008
abbrev kB:=32723558400
abbrev kG:=16515072
abbrev kH:=903306613
abbrev kK:=10740844288
abbrev kL:=22553407680
abbrev kO:=0xffffffffffffff
abbrev kT:=31632774976
abbrev kZ:=0xfffffffffffffffffffffffffffffffffff
abbrev ka:=31632656192
abbrev kd:=67645734912
abbrev ke:=34359738367
abbrev kf:=0xfffffffffffffff
abbrev kl:=54774205683
abbrev ko:=32723560320
abbrev kq:=67628687360
abbrev kt:=31632773120
abbrev ku:=32715696000
abbrev kv:=971477049
abbrev kx:=67662512064
abbrev ky:=42540628416
abbrev l7:=12848241
abbrev l8:=23628088704
abbrev l9:=37077647394
abbrev lA:=12888096768
abbrev lB:=12884951808
abbrev lC:=10739908648
abbrev lD:=35442438147
abbrev lH:=258048
abbrev lI:=8521760
abbrev lJ:=0x4db5495a148f5c37dd84b7918c51dc1902c435a39b3dc41d31a44205909b0dc11d01a15a65e
abbrev lc:=15032443776
abbrev le:=56922430784
abbrev lf:=31632654365
abbrev lg:=903303221
abbrev li:=0x4db54958348f5e17dd80384b8857918c51d920f24728118d2d135a39b3d940231a45d05c09b0da11a01915965e719
abbrev lj:=18258068544
abbrev lm:=11006003004
abbrev ln:=56606435458
abbrev lp:=11009148672
abbrev lq:=56619542656
abbrev lv:=0x820820820820
abbrev lw:=0x5554d86db65e84f81078d8917d28ce2491cc0c3046
abbrev lx:=11814043648
abbrev ly:=14180208640
abbrev lz:=30541987840
abbrev m0:=954433592
abbrev m1:=954437120
abbrev m2:=425985600
abbrev m3:=1048575
abbrev m4:=5505045
abbrev m6:=23628087296
abbrev m7:=13045809
abbrev m8:=13048945
abbrev m9:=21815623680
abbrev mA:=0x4e350b54549d5d180884279a8ce1c220a24428519c2d03903c631e08401b69c
abbrev mB:=24702186944
abbrev mC:=545392672
abbrev mD:=33806092224
abbrev mE:=425984000
abbrev mF:=419430425
abbrev mG:=32212379520
abbrev mI:=32715694110
abbrev mJ:=22554170688
abbrev mK:=32220243840
abbrev mL:=56920971329
abbrev mM:=32220120960
abbrev mO:=0x5988a41ce20f25029218d2d110671e
abbrev mP:=0x4da49951d82369720b0853915de55c
abbrev mQ:=0x4ce50f5505914925cd7a418c00661e
abbrev mR:=0x4d35164987cd81084f8917928ce1c720a18c35231204108400665969c61e
abbrev mT:=0x7195095cc58748b4c854a38944c40b3073483ca08914c10700b0480ca89f
abbrev mV:=0x55d59c5de4994da51b24b3d10c5863
abbrev mY:=0x7fffffffffffff
abbrev mZ:=835132529
abbrev ma:=33814216704
abbrev mb:=7635468736
abbrev md:=47256354816
abbrev me:=63250341946
abbrev mf:=1056964608
abbrev mh:=28998219456
abbrev mi:=11026188092
abbrev mj:=57693288643
abbrev mk:=22552875072
abbrev ml:=31632773149
abbrev mm:=954433536
abbrev mn:=9150170671482912
abbrev mo:=357827904
abbrev mq:=85196805
abbrev mt:=0x4c750954b58848a5cc7d981b85d89a79c8de1ca28734d3d140d0410c510165c719
abbrev mv:=8593360640
abbrev mw:=409042944
abbrev mx:=36516274176
abbrev my:=24702092736
abbrev mz:=58902183990
abbrev n0:=28998108864
abbrev n1:=13962104832
abbrev n2:=30541873152
abbrev n3:=27917289088
abbrev n4:=20724843712
abbrev n5:=11024991744
abbrev n6:=18426101952
abbrev n7:=49404370944
abbrev n8:=65431392000
abbrev n9:=66588503936
abbrev nA:=0x8420a39051669c822
abbrev nB:=2080
abbrev nD:=698781737
abbrev nE:=352408896
abbrev nF:=340788480
abbrev nG:=746622977
abbrev nH:=286524724
abbrev nI:=616564801
abbrev nJ:=14913024
abbrev nL:=0x417d37948978d88158561d41932972d821525634d4d3659
abbrev nN:=23628087318
abbrev nO:=40802191782
abbrev nP:=24702091287
abbrev nQ:=40812150822
abbrev nR:=23997186070
abbrev nS:=44034330624
abbrev nU:=53687094450
abbrev nV:=58902405174
abbrev nW:=45108338688
abbrev nX:=0x820820820820820
abbrev nY:=0x36438641831e3cc80289479a84850549d54b01b0c96c7
abbrev nZ:=44034330665
abbrev nc:=58902183936
abbrev nd:=14176800768
abbrev nf:=59070221815
abbrev ng:=15036112896
abbrev nh:=11998593024
abbrev ni:=15036055552
abbrev nj:=42949836840
abbrev nl:=61069295672
abbrev nm:=57982283136
abbrev nn:=32220241920
abbrev np:=23622411648
abbrev nr:=13897077
abbrev ns:=31146233856
abbrev nt:=53687299250
abbrev nu:=49392315264
abbrev nv:=40812306432
abbrev nx:=0x1c22851812032442c6
abbrev ny:=62292471482
abbrev nz:=133152
abbrev o0:=0x4c850954a58b4875cc
abbrev o1:=29444014107
abbrev o2:=12884951052
abbrev o3:=42540625920
abbrev o4:=31146116928
abbrev o5:=59070443575
abbrev o6:=40374909120
abbrev o8:=988520448
abbrev o9:=805503024
abbrev oB:=4457553
abbrev oC:=3272343552
abbrev oD:=5506368
abbrev oF:=0x20820820820820820820
abbrev oH:=4032
abbrev oI:=21810462720
abbrev oJ:=19327427712
abbrev oK:=54525952050
abbrev oL:=52626458819
abbrev oM:=23997186048
abbrev oN:=10649640
abbrev oO:=36112994305
abbrev oP:=50478379008
abbrev oQ:=13045760
abbrev oR:=22754201600
abbrev oS:=11009015808
abbrev oT:=21714542592
abbrev oU:=55848419328
abbrev oV:=22554084672
abbrev oW:=47244823296
abbrev oX:=45097328682
abbrev oY:=14180156224
abbrev oa:=11009146880
abbrev ob:=56619540480
abbrev oc:=0x5e350b54549d4d12e124319b1cf84679e7d26c164d050
abbrev od:=0x5a15db54948f4c32a22dc1901c48dd7917c561264600e
abbrev oo:=681738240
abbrev oq:=0x39240d82489f4c25065c358148554469e71920c287
abbrev os:=10915881
abbrev ot:=408946176
abbrev ou:=988520506
abbrev ov:=0x3dc45d41e31b39935a1450035d74952cb1898e37a1
abbrev ow:=20332588
abbrev ox:=0x4d35577d981b85d89c79a8de1c724b34d3d10410c5
abbrev oy:=0x2c820a46036442331f3a23e175a69c1420845d4516
abbrev oz:=0x4d85167d281084f89178d8ce1cc20a04608465e69c
abbrev p0:=14114112
abbrev p5:=0xc524b3d14994da51b55d59c5de863
abbrev p7:=218157069
abbrev p8:=822284337
abbrev p9:=834928689
abbrev pA:=262143
abbrev pB:=2147746864
abbrev pC:=7518027776
abbrev pD:=7518028224
abbrev pE:=8609202216
abbrev pF:=8878571520
abbrev pJ:=2165719296
abbrev pL:=0x6484957a160919b00330f70b74c6ca
abbrev pM:=0x5136ca68760970b64874c81f38d081
abbrev pN:=11714560
abbrev pO:=9850880
abbrev pP:=0x1068a41ce18d2922d120f25059871e
abbrev pQ:=0x3d10c555d5de59c49951b4da24b863
abbrev pR:=0x3cd81b8de89d7da85979c5532470c1
abbrev pS:=11448363
abbrev pT:=0x3543954534173183d68df1417592c7
abbrev pV:=0x54a50931100548b7a361d1975cc4c8
abbrev pW:=0x54a50948b5874c85cc61d7a3311005
abbrev pX:=0x75b44f0ca14908c04800710b5d58e1
abbrev pY:=7722816
abbrev pa:=835129344
abbrev pb:=869216256
abbrev pc:=352321557
abbrev pd:=289669137
abbrev pe:=630607872
abbrev pf:=903086133
abbrev pg:=1459508
abbrev ph:=287703096
abbrev pj:=683773953
abbrev pk:=352322880
abbrev pl:=357913920
abbrev pm:=286672180
abbrev pn:=616634433
abbrev pp:=0x20820820820820820
abbrev ps:=0x8900710b14c0ca048
abbrev pw:=3222012096
abbrev px:=7633633280
abbrev py:=7635468288
abbrev q0:=0xfffffffffffffffffffffffff
abbrev q3:=7516193216
abbrev q4:=4294967295
abbrev q5:=6444024192
abbrev q6:=10747945
abbrev q7:=85217280
abbrev q8:=6444048384
abbrev q9:=7635496960
abbrev qA:=27269529600
abbrev qB:=64440487680
abbrev qC:=27917287450
abbrev qD:=11995710144
abbrev qE:=22906406208
abbrev qF:=27262977600
abbrev qG:=49392315310
abbrev qH:=65447116800
abbrev qI:=26172458496
abbrev qJ:=14176748352
abbrev qK:=30541874944
abbrev qL:=22754099264
abbrev qM:=11814044352
abbrev qN:=61069069880
abbrev qO:=13962105664
abbrev qP:=31138633536
abbrev qQ:=13958697792
abbrev qS:=41886316992
abbrev qT:=10740975360
abbrev qU:=56921536704
abbrev qW:=0x20820820820820820820820820
abbrev qZ:=9699365
abbrev qa:=630456357
abbrev qb:=839065650
abbrev qc:=954207744
abbrev qd:=419432000
abbrev qe:=119275968
abbrev qf:=903306560
abbrev qh:=36516134946
abbrev qi:=13958696960
abbrev qj:=37590138915
abbrev qk:=20406076608
abbrev ql:=35442130977
abbrev qm:=28360310784
abbrev qn:=20724842496
abbrev qo:=23622410240
abbrev qp:=24696156160
abbrev qq:=37077649570
abbrev qr:=33806090271
abbrev qs:=15032386432
abbrev qt:=62174761017
abbrev qu:=37590282240
abbrev qv:=44722028585
abbrev qw:=11009017600
abbrev qx:=21714542720
abbrev qy:=61069299200
abbrev qz:=13086277632
abbrev rA:=822287424
abbrev rB:=698781696
abbrev rC:=688033833
abbrev rD:=477216768
abbrev rE:=357826560
abbrev rF:=971476992
abbrev rG:=119275527
abbrev rH:=119304192
abbrev rI:=749912064
abbrev rJ:=221565760
abbrev rK:=477218560
abbrev rL:=766955520
abbrev rM:=903303168
abbrev rO:=357912597
abbrev rP:=286670900
abbrev rQ:=616632321
abbrev rR:=340787220
abbrev rS:=494260253
abbrev rT:=494262080
abbrev ra:=11983680
abbrev rb:=15179328
abbrev rc:=8878556928
abbrev rd:=14909496
abbrev se:=208050
abbrev t0:=58888252800
abbrev t1:=44722196480
abbrev t4:=46903590955
abbrev t5:=50466061248
abbrev t6:=30072112896
abbrev t7:=60129771576
abbrev t8:=64356089915
abbrev t9:=30541989632
abbrev tA:=62159818809
abbrev tB:=0x51682220a39008469c
abbrev tC:=0x5095cc58b4c854a487
abbrev tD:=62277263418
abbrev tE:=65447120640
abbrev tF:=16106189760
abbrev tG:=22554169344
abbrev tH:=46171074603
abbrev tI:=0x3423834464053013c4
abbrev tJ:=27917395584
abbrev tK:=16110060480
abbrev tL:=53700406450
abbrev tM:=0x1c22032442851812c6
abbrev tN:=22554169365
abbrev tO:=62277029562
abbrev tP:=85197120
abbrev tQ:=23991510400
abbrev tR:=0x20a51608482269c390
abbrev tS:=0x820820820820820820
abbrev tT:=49404370990
abbrev tU:=49073544000
abbrev tV:=16357847055
abbrev tW:=53435636800
abbrev tX:=53448478720
abbrev tY:=31625170973
abbrev tZ:=42540466215
abbrev tr:=54761045184
abbrev ts:=21479555200
abbrev tu:=53687296050
abbrev tv:=44711448576
abbrev tw:=45108338730
abbrev tx:=63366479552
abbrev ty:=21680455680
abbrev tz:=0x5556db8612493cf0c3
abbrev ua:=36507361314
abbrev ub:=62159822400
abbrev uc:=59978776000
abbrev ud:=0x14c04808900710b0ca
abbrev v2:=1039650816
abbrev v3:=8593358848
abbrev v4:=0x70480890ca10b14c
abbrev xV:=6553625
abbrev xW:=5591061
abbrev a1:=inpA 3582
abbrev a2:=inpA 3965
abbrev a3:=inpA 2789
abbrev a4:=inpA 2584
abbrev a5:=inpA 1321
abbrev a6:=inpA 3143
abbrev a7:=inpA 1385
abbrev a8:=inpA 3096
abbrev a9:=inpA 616
abbrev aA:=inpA 3069
abbrev aB:=inpA 3575
abbrev aC:=inpA 3838
abbrev aD:=inpA 2046
abbrev aE:=inpA 3581
abbrev aF:=inpA 3959
abbrev aG:=inpA 3063
abbrev aH:=inpA 3067
abbrev aI:=inpA 3835
abbrev aJ:=inpA 3966
abbrev aK:=inpA 1328
abbrev aL:=inpA 368
abbrev aM:=inpA 3951
abbrev aN:=inpA 1616
abbrev aO:=inpA 1352
abbrev aP:=inpA 1091
abbrev aQ:=inpA 3139
abbrev aR:=inpA 1122
abbrev aS:=inpA 1556
abbrev aT:=inpA 2216
abbrev aU:=inpA 89
abbrev aV:=inpA 1358
abbrev aW:=inpA 2193
abbrev aX:=inpA 1588
abbrev aY:=inpA 902
abbrev aZ:=inpA 3963
abbrev ac:=inpA 4087
abbrev ad:=inpA 3839
abbrev ae:=inpA 4063
abbrev af:=inpA 4094
abbrev ag:=inpA 4091
abbrev ah:=inpA 3967
abbrev ai:=inpA 3071
abbrev aj:=inpA 4079
abbrev ak:=inpA 4093
abbrev al:=inpA 3831
abbrev an:=inpA 2047
abbrev ao:=inpA 3583
abbrev ap:=inpA 3579
abbrev aq:=inpA 4023
abbrev ar:=inpA 3551
abbrev au:=inpA 3837
abbrev aw:=inpA 3807
abbrev ax:=inpA 4031
abbrev ay:=inpA 2039
abbrev az:=inpA 2043
abbrev b2:=inpA 2648
abbrev b3:=inpA 3732
abbrev b4:=inpA 3077
abbrev b5:=inpA 2728
abbrev b6:=inpA 248
abbrev b7:=inpA 2031
abbrev b8:=inpA 736
abbrev b9:=inpA 2824
abbrev bA:=inpA 928
abbrev bB:=inpA 2376
abbrev bC:=inpA 3084
abbrev bD:=inpA 4030
abbrev bE:=inpA 4029
abbrev bF:=inpA 1968
abbrev bG:=inpA 344
abbrev bH:=inpA 332
abbrev bI:=inpA 2392
abbrev bJ:=inpA 802
abbrev bK:=inpA 1346
abbrev bL:=inpA 3462
abbrev bM:=inpA 1554
abbrev bN:=inpA 882
abbrev bO:=inpA 1820
abbrev bP:=inpA 340
abbrev bQ:=inpA 3039
abbrev bR:=inpA 2677
abbrev bS:=inpA 3596
abbrev bT:=inpA 3512
abbrev bU:=inpA 3758
abbrev bV:=inpA 1646
abbrev bW:=inpA 1450
abbrev bX:=inpA 853
abbrev bY:=inpA 3598
abbrev bZ:=inpA 3154
abbrev bd:=inpA 1045
abbrev bf:=inpA 2565
abbrev bg:=inpA 1240
abbrev bh:=inpA 1256
abbrev bi:=inpA 808
abbrev bj:=inpA 1105
abbrev bk:=inpA 1414
abbrev bl:=inpA 498
abbrev bn:=inpA 1112
abbrev bo:=inpA 3823
abbrev bp:=inpA 1660
abbrev bq:=inpA 3610
abbrev br:=inpA 4027
abbrev bs:=inpA 226
abbrev bt:=inpA 1192
abbrev bu:=inpA 1158
abbrev bv:=inpA 376
abbrev bw:=inpA 3217
abbrev bx:=inpA 3504
abbrev bz:=inpA 1896
abbrev c0:=inpA 2550
abbrev c1:=inpA 3179
abbrev c2:=inpA 1912
abbrev c3:=[(qj,8)]
abbrev c4:=inpA 2015
abbrev c5:=inpA 488
abbrev c6:=inpA 940
abbrev c7:=[(ly,9)]
abbrev c8:=[(qu,8)]
abbrev c9:=inpA 3372
abbrev cA:=inpA 1844
abbrev cB:=inpA 500
abbrev cC:=inpA 1464
abbrev cD:=inpA 3332
abbrev cE:=inpA 2468
abbrev cF:=[(nD,9)]
abbrev cG:=inpA 3669
abbrev cH:=inpA 3395
abbrev cI:=inpA 1942
abbrev cJ:=inpA 1298
abbrev cK:=inpA 3070
abbrev cL:=inpA 888
abbrev cM:=inpA 3764
abbrev cN:=inpA 738
abbrev cO:=inpA 1870
abbrev cP:=inpA 1320
abbrev cQ:=inpA 3634
abbrev cR:=inpA 870
abbrev cS:=inpA 1101
abbrev cT:=[(pf,9)]
abbrev cU:=inpA 1117
abbrev cV:=inpA 3163
abbrev cW:=inpA 3238
abbrev cX:=inpA 1906
abbrev cY:=inpA 3999
abbrev cZ:=inpA 2676
abbrev ca:=inpA 2169
abbrev cb:=inpA 1380
abbrev cc:=inpA 2195
abbrev cd:=inpA 356
abbrev ce:=inpA 2045
abbrev cf:=inpA 378
abbrev cg:=inpA 1482
abbrev ch:=[(lz,9)]
abbrev ci:=inpA 868
abbrev cj:=inpA 1601
abbrev ck:=inpA 728
abbrev cl:=inpA 2856
abbrev cm:=inpA 3416
abbrev cn:=inpA 1666
abbrev co:=inpA 632
abbrev cp:=inpA 1717
abbrev cq:=inpA 3672
abbrev cr:=inpA 3207
abbrev cs:=inpA 3854
abbrev ct:=inpA 1696
abbrev cu:=inpA 1978
abbrev cv:=inpA 3733
abbrev cw:=inpA 3374
abbrev cx:=inpA 1892
abbrev cy:=inpA 884
abbrev cz:=inpA 854
abbrev d0:=inpA 3246
abbrev d1:=inpA 1357
abbrev d2:=inpA 2585
abbrev d3:=inpA 1722
abbrev d4:=inpA 3676
abbrev d5:=inpA 1602
abbrev d6:=inpA 774
abbrev d7:=inpA 2988
abbrev d8:=inpA 1402
abbrev d9:=inpA 1778
abbrev dA:=inpA 2467
abbrev dB:=inpA 3235
abbrev dC:=inpA 3149
abbrev dD:=inpA 2217
abbrev dE:=inpA 2139
abbrev dF:=inpA 2645
abbrev dG:=inpA 1908
abbrev dH:=inpA 2629
abbrev dI:=inpA 1350
abbrev dJ:=inpA 1109
abbrev dK:=inpA 3160
abbrev dL:=inpA 3205
abbrev dM:=[(nZ,9)]
abbrev dN:=inpA 2160
abbrev dO:=[(ku,10)]
abbrev dP:=inpA 1566
abbrev dQ:=inpA 1854
abbrev dR:=inpA 2757
abbrev dS:=inpA 473
abbrev dT:=inpA 1848
abbrev dU:=inpA 476
abbrev dV:=inpA 2844
abbrev dW:=inpA 1656
abbrev dX:=inpA 585
abbrev dY:=inpA 874
abbrev dZ:=inpA 3740
abbrev da:=inpA 1964
abbrev db:=inpA 3221
abbrev dc:=inpA 1386
abbrev dd:=[(mm,8)]
abbrev de:=inpA 1777
abbrev df:=inpA 1430
abbrev dg:=inpA 474
abbrev dh:=inpA 3055
abbrev di:=[(nm,9)]
abbrev dj:=inpA 2476
abbrev dk:=[(mB,10)]
abbrev dl:=[(mo,8)]
abbrev dm:=inpA 3567
abbrev dn:=inpA 3935
abbrev dp:=inpA 4015
abbrev dq:=inpA 2117
abbrev dr:=inpA 2136
abbrev ds:=[(m7,8)]
abbrev dt:=inpA 2772
abbrev du:=inpA 3298
abbrev dv:=inpA 3736
abbrev dw:=inpA 3481
abbrev dx:=inpA 1390
abbrev dy:=inpA 3299
abbrev dz:=inpA 3435
abbrev e0:=inpA 3354
abbrev e1:=[(553785408,5)]
abbrev e2:=[(8785953,5),(4526097,5)]
abbrev e3:=[(m7,7),(l7,7),(8652897,5),(4526097,5),(8788032,5),(4527168,5)]
abbrev e4:=[(mw,5),(oo,5)]
abbrev e5:=[(l9,5),(qh,5),(oK,7),(nQ,7),(nR,9),(nc,7)]
abbrev e6:=[(qi,5)]
abbrev e7:=[(qk,8)]
abbrev e8:=[(l7,8)]
abbrev e9:=[(8652897,5),(ql,5),(oB,5),(lj,5),(l7,7),(18258067473,5),(54774205632,7)]
abbrev eA:=inpA 1838
abbrev eB:=inpA 3620
abbrev eC:=inpA 2022
abbrev eD:=inpA 1006
abbrev eE:=inpA 1356
abbrev eF:=inpA 2030
abbrev eG:=inpA 3974
abbrev eH:=inpA 3103
abbrev eI:=[(mZ,10)]
abbrev eJ:=inpA 2137
abbrev eK:=inpA 3413
abbrev eL:=inpA 3411
abbrev eM:=inpA 1828
abbrev eN:=inpA 1914
abbrev eO:=inpA 3150
abbrev eP:=inpA 1846
abbrev eQ:=inpA 982
abbrev eR:=inpA 2684
abbrev eS:=inpA 1102
abbrev eT:=inpA 1620
abbrev eU:=inpA 1354
abbrev eV:=inpA 3485
abbrev eW:=inpA 3437
abbrev eX:=inpA 1510
abbrev eY:=inpA 4020
abbrev eZ:=inpA 3572
abbrev ea:=inpA 1370
abbrev eb:=inpA 1786
abbrev ec:=inpA 3589
abbrev ed:=[(rL,9)]
abbrev ee:=inpA 2957
abbrev ef:=inpA 2905
abbrev eg:=inpA 3900
abbrev eh:=inpA 3186
abbrev ei:=inpA 3192
abbrev ej:=inpA 1418
abbrev ek:=[(mI,10),(ku,10)]
abbrev el:=inpA 2344
abbrev em:=[(os,8)]
abbrev en:=inpA 420
abbrev eo:=inpA 2901
abbrev ep:=inpA 3700
abbrev er:=inpA 3111
abbrev es:=[(62277267072,9)]
abbrev et:=inpA 1974
abbrev eu:=[(ko,11)]
abbrev ev:=inpA 852
abbrev ew:=inpA 549
abbrev ex:=inpA 2285
abbrev ey:=inpA 2297
abbrev ez:=inpA 2532
abbrev f0:=[(l7,6),(qZ,5),(216372,6),(le,9)]
abbrev f1:=[(pD,7)]
abbrev f2:=[(le,9),(nr,8)]
abbrev f3:=[(n1,5)]
abbrev f4:=[(443023386,5),(qb,5),(15441978,6),(m0,8)]
abbrev f5:=[(14180155392,5)]
abbrev f6:=[(le,9),(nr,7)]
abbrev f7:=[(nt,8)]
abbrev f8:=[(52626398321,9)]
abbrev f9:=[(le,9)]
abbrev fA:=[(ku,10),(lz,9)]
abbrev fB:=[(30534647808,8)]
abbrev fC:=[(qy,9),(m1,9)]
abbrev fD:=[(os,7)]
abbrev fE:=[(nn,8)]
abbrev fF:=[(ng,6),(30072225792,5),(27924209664,4)]
abbrev fG:=[(rD,6),(q8,4),(lA,5),(nn,7),(6543138816,5),(qz,5),(oI,5)]
abbrev fH:=[(qm,6),(ni,5),(lz,8)]
abbrev fI:=[(n2,6),(ng,6),(qm,6),(rD,6),(15270993920,7)]
abbrev fJ:=inpA 998
abbrev fK:=inpA 1388
abbrev fL:=[(oV,5),(tG,4),(22548665664,4)]
abbrev fM:=inpA 2765
abbrev fN:=inpA 2524
abbrev fO:=inpA 760
abbrev fP:=[(60129775104,6),(55848209664,4),(55848422656,7),(55834791168,5),(lB,5),(64440483840,7),(oW,6)]
abbrev fQ:=[(pS,8)]
abbrev fR:=[(nS,6),(lx,5),(oX,7)]
abbrev fS:=[(nS,6),(tH,7),(nW,7)]
abbrev fT:=[(tH,7),(pS,7),(45097156650,5),(ql,5),(qh,5)]
abbrev fU:=inpA 1702
abbrev fV:=[(nW,6),(nS,6),(11814088704,5)]
abbrev fW:=inpA 2797
abbrev fX:=[(kB,9),(rD,6),(lB,5),(6543138816,5),(qz,5),(np,6),(28353603200,7),(mK,9),(ku,9)]
abbrev fY:=[(199728,5)]
abbrev fZ:=[(408944664,5),(o8,7),(oN,5)]
abbrev fa:=[(nN,7),(l8,7),(nO,7),(nQ,7),(nU,7),(23622321536,5)]
abbrev fb:=[(m6,5),(23622321536,5),(q3,5),(20401095872,5),(40802191744,5),(40802189350,5),(23622320150,5),(l8,7),(nN,7),(nO,7),(my,9),(nP,9),(41886157287,10),(kl,10),(57996217782,10)]
abbrev fc:=[(oM,8),(qm,7),(oC,4),(11995709440,4),(px,5),(20719861760,5),(nh,6),(py,7),(qn,7),(23991418880,5)]
abbrev fd:=inpA 490
abbrev fe:=inpA 3237
abbrev ff:=[(oN,5),(rB,7),(rC,6),(oo,5)]
abbrev fg:=[(nW,7),(nj,5),(oN,5),(42960322560,5)]
abbrev fh:=[(nD,9),(oo,5),(nj,5),(tv,8),(nZ,9)]
abbrev fj:=[(qo,5)]
abbrev fk:=[(l9,5)]
abbrev fl:=[(818085888,5),(oQ,5)]
abbrev fm:=[(pa,8)]
abbrev fn:=[(51552390144,6),(35442268224,6),(36516276352,6),(62292467712,9),(61218459648,9),(46171077312,9),(61203521088,9),(nJ,8),(10918464,8)]
abbrev fo:=[(nj,5),(o9,5)]
abbrev fp:=[(pD,7),(py,7),(px,5),(oC,4),(q3,5),(q5,4)]
abbrev fq:=[(n1,5),(A5,5),(14180155392,5)]
abbrev fr:=[(rD,6),(n2,6)]
abbrev fs:=[(ly,8),(lz,8),(mE,5),(rE,5)]
abbrev ft:=[(oN,5),(q6,5)]
abbrev fu:=[(822083633,5),(pc,5),(pd,5),(mq,5),(qZ,5),(m4,5),(p9,7),(qa,7)]
abbrev fv:=[(lc,7),(lB,5),(qs,5),(n3,5),(30064885760,5)]
abbrev fw:=[(o9,5),(tA,10),(p8,7),(971243577,9),(m0,9),(nZ,9)]
abbrev fx:=[(46182170667,9)]
abbrev fy:=[(q6,5),(35987128353,5),(ql,5),(AZ,5),(698613801,7)]
abbrev fz:=[(os,7),(nS,6),(nW,6),(8785953,5),(lx,5),(q6,5),(35442266112,5)]
abbrev g0:=[(me,10)]
abbrev g1:=[(63250345658,11)]
abbrev g2:=[(54526156850,9)]
abbrev g3:=inpA 1973
abbrev g4:=inpA 1909
abbrev g5:=inpA 2553
abbrev g6:=inpA 2556
abbrev g7:=inpA 3510
abbrev g8:=[(np,6),(mI,9),(me,9),(ku,9),(n8,9),(nu,8),(t0,9),(Be,5),(61069069824,5),(oW,6),(939757056,6),(174762,5),(55834791168,5),(nO,6),(Bf,5),(nU,6),(se,5),(63250345600,9)]
abbrev g9:=[(tE,11)]
abbrev gA:=[(29451091968,8),(6555200,5),(lx,5),(mE,5),(qn,6),(289670208,5),(lj,5),(460064448,7)]
abbrev gB:=[(n3,5),(lx,5),(28353496704,7),(nh,7),(n4,9)]
abbrev gC:=[(29451091968,8),(qn,6),(460064448,7),(mE,5),(qk,6),(6555200,5),(lx,5),(289670208,5)]
abbrev gD:=[(29444015808,8),(qF,6),(qA,6),(qm,6),(29451091968,8),(qD,6),(qn,6),(m2,6),(323749056,5),(187433664,5),(443025024,5),(460064448,7)]
abbrev gE:=[(l7,7),(qZ,5),(oD,5)]
abbrev gF:=[(n7,8),(o2,5),(nj,5),(nv,7),(15032442894,7),(oX,7),(49404182574,8)]
abbrev gG:=[(rB,7),(pe,7),(rC,6),(p7,6),(pN,5),(pO,5)]
abbrev gH:=inpA 1980
abbrev gI:=inpA 2934
abbrev gJ:=inpA 1013
abbrev gK:=[(rA,7)]
abbrev gL:=[(pa,7)]
abbrev gM:=inpA 2653
abbrev gN:=[(51266715695,11),(j5,10),(jv,10),(qf,10),(qG,10),(29451091995,10),(tV,9),(55616679987,9),(rb,9),(m1,9),(qy,9),(698784320,9),(mh,8),(nD,8),(15445632,8),(11451072,8),(nu,8),(n7,8),(o1,8),(29451091968,8),(29444015808,8),(rM,8),(835129393,8),(qE,7),(460064448,7),(nr,7),(nn,7),(15270993920,7),(pS,7),(tF,7)]
abbrev gO:=[(n3,5),(28353496704,7),(lc,7),(28353495040,4),(qs,5),(lB,5),(26172555264,5),(qz,5),(tQ,9),(mG,9)]
abbrev gP:=[(n3,5),(28353496704,7),(lc,7),(28353495040,4),(qs,5),(lB,5),(26172555264,5),(qz,5),(tQ,9)]
abbrev gQ:=[(335627520,5),(pl,9),(lz,9),(tP,5),(q7,5),(rE,5),(pk,5),(27269531200,9),(nF,5),(qd,5),(mE,5),(151032384,5),(9817030656,5),(mw,5),(qI,5),(218157888,7),(qJ,7),(rD,7),(n2,7),(14176801600,9),(31625172800,10),(kt,10)]
abbrev gR:=[(mF,5),(153354249,5),(xV,5)]
abbrev gS:=[(n3,5),(qs,5),(30072111104,4),(ni,5)]
abbrev gT:=[(mo,8),(qF,7),(oD,5),(lj,5),(pk,5),(m2,8),(qK,9),(ot,5)]
abbrev gU:=[(me,10),(qy,9)]
abbrev gV:=[(pN,5),(42960322560,5),(lA,5)]
abbrev gW:=[(os,7),(qZ,5),(pO,5),(pN,5)]
abbrev gX:=[(qa,7),(pe,7),(11980845,8),(Ba,7)]
abbrev gY:=[(pO,5),(q6,5)]
abbrev gZ:=[(n8,10),(qG,10)]
abbrev ga:=[(27924211328,7),(11814089408,7)]
abbrev gb:=inpA 1774
abbrev gc:=[(le,8)]
abbrev ge:=[(55848209664,4),(55834791168,5),(l7,6),(203889,5),(39738149221,7),(55848422656,7),(tN,7),(oU,4)]
abbrev gf:=[(l8,6)]
abbrev gg:=inpA 1962
abbrev gh:=inpA 2894
abbrev gi:=inpA 3607
abbrev gj:=inpA 3747
abbrev gk:=[(203889,5),(m7,6),(nr,7),(le,8)]
abbrev gl:=[(15175737,9)]
abbrev gm:=[(pk,5)]
abbrev gn:=[(174720,5),(oW,7),(lc,7)]
abbrev gp:=[(m0,9)]
abbrev gq:=[(oN,5),(os,7),(q6,5),(xV,5),(m7,7),(pa,6)]
abbrev gr:=[(971243577,9)]
abbrev gt:=[(n4,9)]
abbrev gu:=[(pk,5),(rE,5),(q7,5),(tP,5),(335627520,5),(nF,5),(nE,7),(357912576,7)]
abbrev gv:=[(qD,7),(qm,7),(n4,8),(27269531200,9)]
abbrev gw:=inpA 2854
abbrev gx:=[(md,6),(ng,6),(nW,6),(nv,6)]
abbrev gy:=inpA 2982
abbrev gz:=[(mo,6)]
abbrev h5:=[(ns,8)]
abbrev h6:=[(oV,5)]
abbrev h7:=[(lB,5),(22548665664,4),(o4,6),(lA,5),(mJ,7),(tG,4)]
abbrev h8:=[(mK,9),(np,6),(nn,7),(mh,9),(ju,9),(20406154432,7)]
abbrev h9:=[(3222024192,5),(oD,5),(lj,5),(pw,5),(l8,6)]
abbrev hB:=[(886046772,5),(nQ,6),(l9,5),(nR,8)]
abbrev hC:=[(k9,10),(57996438912,9),(15978240,7),(ng,7),(nv,6),(m6,5),(lA,5)]
abbrev hE:=[(n8,10),(n9,11)]
abbrev hG:=[(ku,10),(n9,11)]
abbrev hH:=[(n8,10)]
abbrev hI:=[(oM,8)]
abbrev hJ:=[(32723435520,9)]
abbrev hO:=[(nu,9)]
abbrev hQ:=[(66588499968,10)]
abbrev hU:=[(n7,9)]
abbrev hV:=[(n7,8),(lz,8),(pN,5),(ni,5),(rD,6),(n2,6),(qm,6),(886259712,6),(o8,7),(nc,7)]
abbrev hW:=[(kq,11)]
abbrev hX:=[(55834791168,5),(n7,8),(n8,9),(qH,9),(63250345600,9),(t0,9),(ku,9),(kB,9),(nu,8),(rD,6),(n2,6),(rI,5),(443025024,5),(l8,6),(tJ,5),(nJ,6),(qc,5),(374867328,5),(15270936576,5)]
abbrev hY:=[(pw,5)]
abbrev hZ:=[(30064885760,5),(n1,6),(30072111104,4)]
abbrev hk:=[(q6,5),(oN,5),(35442266112,5),(os,7),(8785953,5),(t1,8),(44722028544,5)]
abbrev i0:=[(lf,10),(tY,9),(rS,9),(31146233885,9),(14180208653,9),(rO,9),(30534647836,9),(Bb,7),(A6,7),(p7,6),(rD,6),(n2,6),(qA,6),(357826581,6),(31138631680,6),(30072225792,5),(xW,5),(mq,5),(lA,5),(m4,5),(mF,5),(pc,5),(pd,5),(xV,5),(o2,5),(153354249,5),(rR,5),(5452595205,5),(335626260,5),(tG,4),(mE,4),(340869120,4)]
abbrev i1:=[(187433664,5),(rJ,7),(qe,5),(rH,5)]
abbrev i2:=[(qC,5),(t7,5),(tu,6),(45097156650,5),(15441978,6)]
abbrev i3:=[(tu,6),(19332071442,5),(45097156650,5),(36507224226,5),(qC,5),(t7,5),(nt,8),(60129775160,7),(15445690,8),(62292467770,9),(nU,7),(nt,9)]
abbrev i4:=inpA 2213
abbrev i5:=[(62292467770,9),(tL,9),(15445690,8),(nt,8),(tO,7),(60129775160,7),(15441978,6),(nU,6),(nW,6),(tu,6),(nJ,6),(oX,6),(60129775104,6),(45097331328,6),(rd,5),(t7,5),(se,5),(tJ,5),(174762,5),(qh,5),(qC,5),(45097156650,5),(19332071442,5),(36507224226,5),(27924209664,4),(6923904,4),(ua,4),(45097328640,4)]
abbrev i6:=[(jE,12),(66521915261,12),(jF,12),(51266911168,12),(jt,11),(65514495808,11),(n9,11),(kH,11),(1039650877,11),(67628433470,11),(33294250015,11),(j5,10),(1056694334,10),(kv,10),(jv,10),(qf,10),(qG,10),(jA,10),(29451091995,10),(n8,10),(t4,10),(64340623419,10),(me,9),(mI,9),(ku,9),(kB,9),(ka,9),(lf,9),(tY,9),(qH,9),(tZ,9),(o3,9),(t0,9),(63250345600,9),(ju,9),(j4,9),(rS,9),(tU,9),(tV,9),(55616679987,9),(27269529625,9),(le,8),(mh,8),(nD,8),(rb,8),(nu,8),(n7,8),(o1,8),(29451091968,8),(29444015808,8),(rM,8),(835129393,8),(qE,7),(460064448,7),(nr,7),(nn,7),(15270993920,7),(pS,7),(tF,7),(28353603200,7),(tH,7),(A7,7),(64440483840,7)]
abbrev i7:=[(nm,8),(my,8),(le,9),(57996438912,9),(41886314496,8),(5592384,5),(13847808,5),(9853248,5),(p0,8),(mB,9),(qS,9)]
abbrev i8:=[(qd,5)]
abbrev i9:=[(n9,11),(59070447040,11),(jt,11),(65514495808,11),(50478382016,11),(oP,10),(k9,10),(66588499968,10),(ju,9),(mB,9),(le,9),(57996438912,9),(qS,9),(p0,9),(mh,8),(my,8),(41886314496,8),(nm,8),(nu,8),(n7,8),(15978240,7),(pY,7),(ra,7),(54774205632,7),(nn,7),(tF,7),(64440483840,7),(mM,7),(qO,7),(ng,7),(mJ,6),(ns,6),(qP,6),(o4,6),(l8,6),(qk,6),(nS,6),(nW,6),(pD,6),(nJ,6),(lc,6),(md,6),(oW,6),(nv,6),(np,6),(60129775104,6),(qM,6),(qQ,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(n1,5),(30072225792,5),(oV,5),(55834791168,5),(tJ,5),(11814088704,5),(15036056448,5),(m6,5),(oD,5),(pN,5),(pO,5)]
abbrev iA:=[(6657600,5),(oV,5),(qQ,5),(30072225792,5)]
abbrev iB:=[(ng,6),(l8,6),(nn,7),(mM,7),(np,6),(oV,5),(tJ,5),(11814088704,5),(6657600,5),(mh,8),(7518056448,6),(lc,6),(pD,6),(qQ,5),(30072225792,5),(tF,7),(ju,9)]
abbrev iC:=[(64424759040,9)]
abbrev iD:=[(rO,9)]
abbrev iE:=[(rM,9)]
abbrev iF:=inpA 2725
abbrev iG:=inpA 2637
abbrev iH:=inpA 3157
abbrev iI:=[(m7,7),(qZ,5),(p9,6),(m4,5),(rR,5),(rE,5),(4526097,5),(rM,8),(pa,6)]
abbrev iJ:=[(qf,10),(lg,10)]
abbrev iK:=[(pl,9),(rO,9)]
abbrev iL:=[(qf,10)]
abbrev iM:=inpA 3423
abbrev iN:=[(nr,8),(rE,5),(pd,5),(289670208,5),(rR,5),(nF,5),(qZ,5),(8652897,5),(m4,5),(oD,5),(l7,7),(p9,6),(903089472,7)]
abbrev iO:=[(rS,10)]
abbrev iP:=inpA 3439
abbrev iQ:=inpA 3422
abbrev iR:=[(qs,5),(n3,5),(23622321536,5),(np,7)]
abbrev iS:=[(630458725,9)]
abbrev iT:=[(rR,5),(pk,5),(mq,5),(tP,5),(620759397,6),(nF,5),(nr,7)]
abbrev iU:=[(qF,6),(m2,6),(pk,5),(lj,5),(qK,7)]
abbrev iV:=[(qA,6),(n2,6),(m2,6),(oD,5),(m9,5)]
abbrev iW:=[(qA,6),(qJ,6),(qF,6),(n2,6),(o4,6),(mo,6),(m2,6),(qE,7)]
abbrev iX:=[(jE,12),(66521915261,12),(jF,12),(51266911168,12),(ko,11),(jt,11),(65514495808,11),(kH,11),(1039650877,11),(528347167,11),(33294250015,11),(j5,10),(1056694334,10),(kv,10),(jv,10),(qf,10),(mI,10),(ku,10),(29451091995,10),(lg,10),(j4,10),(rS,10),(jA,9),(me,9),(kB,9),(le,9),(mh,9),(ka,9),(lf,9),(n8,9),(tY,9),(qH,9),(tZ,9),(o3,9),(t0,9),(63250345600,9),(ju,9),(tU,9),(tV,9),(55616679987,9),(lz,9),(1022607360,9),(32723435520,9),(nD,8),(nu,8),(n7,8),(o1,8),(29451091968,8),(29444015808,8),(rM,8),(835129393,8),(956538432,8),(qE,7),(460064448,7),(nr,7),(nn,7),(15270993920,7),(pS,7),(tF,7),(28353603200,7),(tH,7),(A7,7),(64440483840,7)]
abbrev iY:=inpA 1913
abbrev iZ:=[(lz,8)]
abbrev ia:=[(oD,5),(7456512,5)]
abbrev ib:=[(mJ,7)]
abbrev ic:=[(lA,5),(oD,5)]
abbrev ie:=[(61069066296,5)]
abbrev ig:=[(pY,7),(5592384,5)]
abbrev ii:=[(mB,9),(ju,9),(nn,7),(qO,7),(l8,6),(7518056448,6),(n1,5),(ni,5),(lx,5),(oD,5),(6555200,5)]
abbrev ij:=[(mM,9)]
abbrev ik:=[(lc,7),(19332072576,5),(lB,5),(q8,5),(q5,5),(np,7),(mM,8),(nn,8)]
abbrev il:=[(my,9),(mK,10)]
abbrev im:=[(nn,7),(mh,9),(ju,9),(np,6),(l8,6),(oD,5),(4981952,5)]
abbrev io:=[(q5,4)]
abbrev ip:=[(ju,9),(mh,8),(mM,7),(ng,6),(n1,6),(lc,6),(tJ,5),(11814088704,5),(15036056448,5),(6657600,5),(30064885760,5)]
abbrev iq:=[(ju,9),(mh,9),(np,6),(nn,7),(mK,9),(20406154432,7)]
abbrev ir:=[(mB,9),(qP,8),(pY,7)]
abbrev it:=inpA 1898
abbrev iu:=[(mK,9),(ju,9),(16110121920,9),(27924211328,7),(11814089408,7),(pY,6),(np,6),(7518056448,6),(6657600,5),(lA,5),(lB,5),(2929344,4),(6923904,4)]
abbrev iv:=[(mB,9),(ju,9),(my,8),(pY,7),(ng,7),(np,6),(7518056448,6),(q3,5),(qo,5)]
abbrev iw:=[(mh,9),(4981952,5),(np,6),(l8,6),(nn,7),(ju,9),(oD,5)]
abbrev ix:=inpA 2838
abbrev iy:=[(qQ,5)]
abbrev iz:=[(qP,6)]
abbrev j1:=[jL,j9,jG,jO]
abbrev j2:=[jL,jV,jG,jB]
abbrev j6:=[oH,mf,kd,jL,j9,jG,jO]
abbrev j7:=[lH,kG,kd,jL,jV,jG,jO]
abbrev j8:=[oH,kG,kd,jL,j9,jG,jO]
abbrev jC:=[oH,lH,kG,mf,kd,j9,jV,jG,jO,jB]
abbrev jD:=[jL,jV,jB]
abbrev jH:=[63,oH,lH,mf,kd,j9,jV,jG,jO,jB]
abbrev jI:=[j9,jV,jG,jO,jB]
abbrev jK:=[jB]
abbrev jM:=[oH,lH,kG,mf,j9,jV,jG,jO,jB]
abbrev jN:=[63,oH,lH,mf,j9,jV,jG,jO,jB]
abbrev jP:=[oH,kG,mf,j9,jV,jG,jO,jB]
abbrev jQ:=[jL,jB]
abbrev jT:=[63,jL,jV,jO,jB]
abbrev jU:=[j9,jO,jB]
abbrev jW:=[oH,lH,kG,kd,jL,j9,jV,jG]
abbrev jY:=[jV,jG,jO,jB]
abbrev jZ:=[63,oH,mf,j9,jV,jG,jO,jB]
abbrev ja:=[(50478382016,11),(59070447040,11),(jt,11),(65514495808,11),(n9,11),(k9,10),(oP,10),(ju,9),(mB,9),(le,9),(57996438912,9),(qS,9),(p0,9),(mh,8),(my,8),(nm,8),(nu,8),(n7,8),(41886314496,8),(15978240,7),(pY,7),(ra,7),(nn,7),(tF,7),(64440483840,7),(mM,7),(30072227584,7),(ng,7),(mJ,6),(qP,6),(o4,6),(l8,6),(nS,6),(nW,6),(pD,6),(nJ,6),(lc,6),(md,6),(oW,6),(nv,6),(np,6),(60129775104,6),(qQ,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oV,5),(55834791168,5),(tJ,5),(11814088704,5),(15036056448,5),(6657600,5),(7456512,5),(5592384,5),(13847808,5),(9853248,5),(q3,5),(oD,5),(183040,5),(216320,5),(m6,5)]
abbrev jb:=[(45097328640,4)]
abbrev jc:=[(jt,11),(65514495808,11),(n9,11),(59070447040,11),(50478382016,11),(mK,10),(oP,10),(k9,10),(mB,9),(qB,9),(le,9),(ju,9),(57996438912,9),(qS,9),(my,9),(nm,9),(mh,8),(nu,8),(n7,8),(nn,8),(mM,8),(41886314496,8),(p0,8),(tF,7),(mJ,7),(55848422656,7),(64440483840,7),(ra,7),(pY,7),(15978240,7),(ng,7),(lc,7),(nv,7),(np,7),(qP,6),(o4,6),(l8,6),(nS,6),(nW,6),(pD,6),(nJ,6),(md,6),(oW,6),(60129775104,6),(qQ,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oV,5),(55834791168,5),(tJ,5),(11814088704,5),(15036056448,5),(6657600,5),(5592384,5),(13847808,5),(9853248,5),(62277263360,5),(m6,5),(oJ,5),(q3,5)]
abbrev jd:=[(jt,11),(65514495808,11),(n9,11),(59070447040,11),(50478382016,11),(oP,10),(k9,10),(mB,9),(le,9),(ju,9),(57996438912,9),(qS,9),(mh,8),(my,8),(nm,8),(nu,8),(n7,8),(41886314496,8),(p0,8),(nn,7),(tF,7),(64440483840,7),(mM,7),(ra,7),(pY,7),(15978240,7),(ng,7),(mJ,6),(qP,6),(o4,6),(l8,6),(nS,6),(nW,6),(pD,6),(nJ,6),(lc,6),(md,6),(oW,6),(nv,6),(np,6),(60129775104,6),(qQ,6),(30064887552,6),(7518056448,6),(45097331328,6),(31138631680,6),(30072225792,5),(oV,5),(55834791168,5),(tJ,5),(11814088704,5),(15036056448,5),(6657600,5),(5592384,5),(13847808,5),(9853248,5),(m6,5),(q3,5),(qo,5),(lA,5),(lB,5),(oU,4),(27924209664,4)]
abbrev je:=[(65514495808,11),(pf,9),(jA,9),(51254397935,12)]
abbrev jf:=[(630610240,9)]
abbrev jg:=[(60129775104,6),(939757056,6),(qF,7),(Bh,6),(203840,5),(qy,8),(956538432,8),(51539807232,5),(qI,5)]
abbrev jh:=[(o3,10)]
abbrev ji:=[(nv,6),(A7,7),(pO,5),(35442266112,5),(3222024192,5),(pw,5),(pD,6),(q9,8),(mb,8),(qS,9)]
abbrev jj:=[(jE,12),(66521915261,12),(jF,12),(51266911168,12),(jt,11),(65514495808,11),(kq,11),(kH,11),(1039650877,11),(ky,11),(42540468711,11),(33294250015,11),(j5,10),(1056694334,10),(kl,10),(kt,10),(kv,10),(jv,10),(qf,10),(j3,10),(jA,10),(29451091995,10),(ka,10),(lg,10),(j4,10),(rT,10),(jX,10),(mB,9),(me,9),(mI,9),(ku,9),(kB,9),(ou,9),(lf,9),(n8,9),(tY,9),(qH,9),(tZ,9),(o3,9),(t0,9),(63250345600,9),(ju,9),(rS,9),(qS,9),(tU,9),(tV,9),(55616679987,9),(t9,9),(m8,9),(le,8),(mh,8),(Bg,8),(nD,8),(mb,8),(ly,8),(lz,8),(nu,8),(q9,8),(n7,8),(o1,8),(29451091968,8),(29444015808,8),(nr,8)]
abbrev jk:=[(rF,9),(qf,10),(j3,10),(jt,11),(62277267072,9),(66521915261,12),(65514495808,11),(m1,9),(j5,10),(tr,7),(63265546240,10),(46892497600,10),(np,6)]
abbrev jl:=[(jv,10),(65514495808,11),(nu,8),(kH,11),(jt,11),(qK,7),(rK,7),(66521915261,12),(51266911168,12),(64340868800,11),(uc,11),(ku,10),(23997187456,8),(m1,8),(rT,10),(ka,10),(183040,5)]
abbrev jm:=[(66521915261,12),(jE,12),(jF,12),(51266911168,12),(55616683251,11),(jt,11),(65514495808,11),(kH,11),(1039650877,11),(ny,11),(33294250015,11),(j5,10),(1056694334,10),(29451091995,10),(me,10),(tA,10),(kv,10),(jv,10),(qf,10),(lf,10),(j4,10),(jX,10),(ou,9),(jA,9),(31146233885,9),(mz,9),(mI,9),(ku,9),(kB,9),(ka,9),(n8,9),(tY,9),(qH,9),(tZ,9),(o3,9),(t0,9),(63250345600,9),(ju,9),(rS,9),(62292467770,9),(tU,9),(tV,9),(55616679987,9),(tL,9),(52626398321,9),(14180208653,9),(pf,9),(971243577,9),(le,8),(mh,8),(15445690,8),(nR,8),(nD,8),(m0,8),(nu,8),(n7,8),(o1,8),(29451091968,8),(29444015808,8),(nt,8),(954207800,7),(Bb,7),(Bi,7)]
abbrev jn:=[(66521915261,12),(51266911168,12),(jF,12),(jE,12),(33294250015,11),(65514495808,11),(jt,11),(kH,11),(1039650877,11),(1056694334,10),(j5,10),(qf,10),(jv,10),(kv,10),(29451091995,10),(lf,9),(rS,9),(tZ,9),(jA,9),(j4,9),(ka,9),(tV,9),(o3,9),(tU,9),(55616679987,9),(tY,9),(me,9),(qH,9),(t0,9),(mI,9),(ku,9),(kB,9),(n8,9),(63250345600,9),(ju,9),(mh,8),(le,8),(nD,8),(n7,8),(835129393,8),(nu,8),(o1,8),(29451091968,8),(29444015808,8),(rM,8),(460064448,7),(tO,7),(qE,7),(nr,7),(nn,7),(15270993920,7),(rD,6),(n2,6),(oX,6),(nO,6),(357826581,6),(qJ,6),(nQ,6),(l7,6),(23991418902,6),(p7,6),(se,5),(6657600,5)]
abbrev jw:=[jL,jG,jB]
abbrev k0:=[63,oH,lH,mf,kd,jL,j9,jV,jG,jO,jB]
abbrev k3:=[63,oH,lH,kG,mf,kd,jL,j9,jV,jO,jB]
abbrev k4:=[63,oH,lH,kG,mf,kd,j9,jV,jG,jO,jB]
abbrev k5:=[63,oH,lH,kG,mf,kd,jL,j9,jV,jG,jO]
abbrev k6:=[jL,jO,jB]
abbrev k7:=[63,oH,lH,kG,mf,kd,jL,j9,jV,jG,jB]
abbrev kA:=[oH,lH,kd]
abbrev kC:=[j9,jV,jO,jB]
abbrev kD:=[jL,jV,jO,jB]
abbrev kE:=[63,lH,kd,jL,jV,jO,jB]
abbrev kF:=[mf,j9,jV,jG,jO,jB]
abbrev kI:=[oH,kG,kd]
abbrev kJ:=[jG]
abbrev kM:=[jO,jB]
abbrev kN:=[63,oH,lH,kG,mf,kd,jL,j9,jV,jG,jO,jB]
abbrev kP:=[oH,lH,kG,mf,kd,jL,j9,jV,jG,jO,jB]
abbrev kQ:=[j9,jB]
abbrev kR:=[jG,jB]
abbrev kS:=[63,lH,kG,mf,kd,jL,j9,jV,jG,jO,jB]
abbrev kU:=[oH,kG,kd,jL]
abbrev kV:=[oH,lH,kG,kd,jL,jG]
abbrev kW:=[63,oH,kG,mf,kd,jL,j9,jV,jG,jO,jB]
abbrev kX:=[kG,kd,jL,jV,jG]
abbrev kY:=[jL,jV]
abbrev kb:=[oH,lH,kG,kd,jL,jV,jG]
abbrev kc:=[63,oH,mf,jV,jG,jO,jB]
abbrev kg:=[63,mf,jV,jG,jO,jB]
abbrev kh:=[oH,kG,kd,jL,jG,jO]
abbrev kk:=[oH,lH,kG,kd,jL,j9,jV,jG,jO]
abbrev km:=[jG,jO,jB]
abbrev kn:=[63,lH,jL,jV,jO,jB]
abbrev kp:=[oH,kG,mf,kd,jL,j9,jG,jO]
abbrev kr:=[oH,kG,kd,jL,j9,jV,jG,jO]
abbrev ks:=[oH,lH,kG,kd]
abbrev kw:=[oH,mf,j9,jV,jG,jO,jB]
abbrev kz:=[oH,kG,kd,jL,jG]
abbrev lE:=[j9]
abbrev lF:=[oH,lH,kG,kd,jL,jV,jG,jO]
abbrev lG:=[lH,kG,mf,kd]
abbrev la:=[jL,jV,jO]
abbrev ld:=[j9,jG,jB]
abbrev lh:=[63,jV,jG,jO,jB]
abbrev lk:=[jL]
abbrev ll:=[jL,jG,jO,jB]
abbrev lr:=[jL,jV,jG,jO]
abbrev lt:=[jL,j9,jV,jB]
abbrev lu:=[oH,lH,kG,kd,jL]
abbrev m5:=[mf,jL,j9,jG,jO]
abbrev mH:=[j9,jG]
abbrev mN:=[jL,jG]
abbrev mS:=[kG,kd]
abbrev mU:=[oH,mf,jL,j9,jG,jO]
abbrev mW:=[lH,kG,kd,jL,jV,jG]
abbrev mX:=[lH,mf,kd]
abbrev mg:=[63,jL,jV,jB]
abbrev mr:=[jL,jG,jO]
abbrev ms:=[jV,jB]
abbrev mu:=[oH,kG]
abbrev nC:=[jV]
abbrev nK:=[oH,kG,mf]
abbrev nT:=[jL,j9,jO,jB]
abbrev nq:=[lH,kG,kd]
abbrev oA:=[kG,jL,jV,jG]
abbrev oE:=[kG]
abbrev oZ:=[lH]
abbrev oe:=[jL,j9,jG,jB]
abbrev og:=[jG,jO]
abbrev oh:=[mf,kd]
abbrev oi:=[j9,jV,jG,jO]
abbrev oj:=[jL,jO]
abbrev ol:=[j9,jO]
abbrev om:=[jV,jL,jG,jB]
abbrev on:=[oH,lH]
abbrev pG:=[kG,oH,lH,kd]
abbrev pH:=[oH,kd]
abbrev pI:=[jL,jV,jG]
abbrev pU:=[63,lH,kG,kd]
abbrev pZ:=[oH,mf]
abbrev po:=[jO,j9,jB]
abbrev pt:=[jV,jG,jO]
abbrev pu:=[jV,jL,jB]
abbrev pv:=[jL,j9,jO]
abbrev qR:=[63,oH,kG,mf]
abbrev rN:=[jV,jG]
abbrev rh:=[kd,oH,lH]
abbrev rn:=[jO]
abbrev ro:=[kd]
abbrev sf:=[mf]
abbrev v5:=[oH]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:((((((((((checkNodeS mw 270532608 138510336 255 0 0 4 [])&&(chkTr (unpackSw 0x5535945d34946df7207626236646a12632a42df1a01e22213e042246332435f3a10e411f1600220630a1) pw mw ac aS))&&(aS.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x4ce50f5505914925cd7a41ce20f25029118d2d231200661e) mx pw ag bs))&&((((bs.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x36145540331b3c98d488279a8484c25035d758549d54b14501e0cc75d6c72cb) m6 mx ad aT))&&(aT.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x8281452020869a38e8568977938d8) m6 m6 ah bt)))&&((((bt.all (fun a=>ad.contains a))&&(checkNodeS oB 263184 4194369 511 0 0 4 []))&&(chkTr (unpackSw mO) 8785953 oB ac aP))&&(aP.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x4865855c15444c25037a461271174d6d064e68f3014054463c434238318c) AZ 8785953 af dq)&&(dq.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x808e0d411a16020d2532992df3133543903d641c46251659b5e169c763822) 23622321536 AZ ah dr))&&(dr.all (fun a=>af.contains a))))&&(((((((chkTr (unpackSw 0x3513914517dd81a8db89e79985c4de51d5da59b49955c05b09e15d11a0190dc1cb20b2cb) oI mx ag aT)&&(chkTr (unpackSw 0x3a04614233643e231f8248e068874970b64c6ca60750c5c858b4c954a487082142) oJ oI ae aK))&&(aK.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x89a78e8088428d434841b30f3893c34552991892412d361b6c5757003156495) px oJ ah bu))&&((((bu.all (fun a=>ae.contains a))&&(chkTr (unpackSw pL) q3 px ah aL))&&(aL.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x88878e81a8428d44073993c145321d2452d76c3755156) 20401095872 oJ ah bu)))&&((((chkTr (unpackSw 0x6484957a160919b00330f51882468c21e0863925988a470c29e1064126ca) 40802191744 px ah aL)&&(chkTr (unpackSw 0x50854e5824a05da7ce80a8508847908dc24f28318f2db3423833d140530445d05a09b0dd10601c15e6dd61e) 40802189350 oB ah aP))&&(chkTr (unpackSw 0x50854e5824a05da7ce80a8508847908dc24f28318f2db3cd4014590c115d6d9) 23622320150 oB ah aP))&&(chkTr (unpackSw 0x5525905d148d4ce50f6d171275060d64e68f24c28c0c61068648a4) oo mw ag aS)))&&((((chkTr (unpackSw 0x3cd40d0c11015595de59c49d51b4da6c774c70a60b68964885f89f) 553785408 oo ag a4)&&(a4.all (fun a=>ag.contains a)))&&(checkNodeS rA 285344768 536942656 m3 32 33 6 e1))&&(chkTr (unpackSw 0x10100440d3107136166d769565475889f7a22961972532151d42d8) rB rA ag bZ))))&&(((((((bZ.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x3d84534163173953540d31571180160950545575d75936cc74770a60b6896482472cb8648df89f) l7 rB ac b2))&&(b2.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x4c850e5425884a05da7ca8108448827848dc1c920f24328e1902db3913c530245d0450850c115965b69d6d9) py l7 ah aQ))&&((((aQ.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x4c26421c24837a161519b00930f50582369721d08b39159d70b2855c67462c65446c4244) nN py ah bv))&&(bv.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x890ca04810b00714c) l8 nN ah a5)))&&((((a5.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x50954a4c81068a458c29871e4120067a449818c61e3125cc) nO nN ah a5))&&(chkTr (unpackSw 0x5535d36c17057446066426832462852c11841c22033cd44d85f8df) 4526097 mw ac aS))&&(checkNodeS m7 393264 12652545 m3 nB 2210 7 e2)))&&((((aq.all (fun a=>ac.contains a))&&(checkNodeS m8 394288 12654657 ke 32 32 8 ds))&&(chkTr (unpackSw mO) m7 l7 ac aQ))&&(chkTr (unpackSw 0x4d75175937dd81a85c89979b8de1d921d25c29b19a2de35b3993dc41a31d45e05a09b0dc11d01915e65d69d719) m9 pw ac bs))))&&(((((((chkTr (unpackSw pM) lj m9 ac aK)&&(aK.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x5982862c52032441811c28858c68038447817c27067456836c4601642412) 8652897 lj ac aR))&&(aR.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x5535985d36cd71275061164e68f2512902cd1921ce20f3d240d44d0c110614185f8a48df) 8788032 mw ac aS)&&(chkTr (unpackSw 0x5136ca68760970b64874c85080d78f8917ce8d2081) 4527168 m9 ac aK))&&(checkNodeS m8 394288 12654657 ke jB 38177486945 8 e3))&&(ac.all (fun a=>a==jL||aq.contains a))))&&((((chkTr (unpackSw 0x55a5084a05944ce5c268a62271a65074484480c7a48827d28c62442071862921cd2c139230240e445086102) nP m8 ah a6)&&(a6.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x955090d654a0544c811389f58728171940d0074871585cc) my nP ah a7))&&(a7.all (fun a=>ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sg:X mw ac 4:=O (G (G (G lP))) J (by decide +kernel)
lemma sN:X pw ac 4:=U _ (H (G (G lP))) (Z (F (G (G lP))) sg)
lemma sO:X mx ag 4:=U _ (I (G (G lP))) (Z (G (H (G lP))) sN)
lemma rU:X m6 ad 4:=U _ (H (H (G lP))) (Z (F (H (G lP))) sO)
lemma BS:X m6 ah 4:=U _ (I (H (G lP))) (Z (G (F (G lP))) rU)
lemma rV:X oB ac 4:=O (H (F (G lP))) J (by decide +kernel)
lemma u3:X 8785953 ac 4:=U _ (F (F (G lP))) (Z (I (F (G lP))) rV)
lemma xX:X AZ af 4:=U _ (G (I (G lP))) (Z (H (I (G lP))) u3)
lemma we:X 23622321536 ah 4:=U _ (F (I (G lP))) (Z (I (I (G lP))) xX)
lemma u4:X oI ag 4:=U _ (G (G (H lP))) (Z (F (H (G lP))) sO)
lemma u5:X oJ ae 4:=U _ (H (G (H lP))) (Z (F (G (H lP))) u4)
lemma ue:X px ah 4:=U _ (I (G (H lP))) (Z (G (H (H lP))) u5)
lemma ye:X q3 ah 4:=U _ (H (H (H lP))) (Z (F (H (H lP))) ue)
lemma BT:X 20401095872 ah 4:=U _ (I (H (H lP))) (Z (G (H (H lP))) u5)
lemma BU:X 40802191744 ah 4:=U _ (G (F (H lP))) (Z (F (H (H lP))) ue)
lemma BV:X 40802189350 ah 4:=U _ (H (F (H lP))) (Z (I (F (G lP))) rV)
lemma BW:X 23622320150 ah 4:=U _ (F (F (H lP))) (Z (I (F (G lP))) rV)
lemma uf:X oo ag 4:=U _ (I (F (H lP))) (Z (F (G (G lP))) sg)
lemma Bj:X 553785408 ag 4:=U _ (G (I (H lP))) (Z (H (I (H lP))) uf)
lemma v6:X rA ag 6:=O (F (I (H lP))) (E Bj J) (by decide +kernel)
lemma u6:X rB ag 6:=U _ (I (I (H lP))) (Z (G (G (F lP))) v6)
lemma re:X l7 ac 6:=U _ (H (G (F lP))) (Z (F (G (F lP))) u6)
lemma ug:X py ah 6:=U _ (I (G (F lP))) (Z (G (H (F lP))) re)
lemma sP:X nN ah 6:=U _ (H (H (F lP))) (Z (F (H (F lP))) ug)
lemma yb:X l8 ah 6:=U _ (I (H (F lP))) (Z (G (F (F lP))) sP)
lemma yc:X nO ah 6:=U _ (H (F (F lP))) (Z (G (F (F lP))) sP)
lemma v7:X 4526097 ac 4:=U _ (F (F (F lP))) (Z (F (G (G lP))) sg)
lemma u7:X m7 aq 7:=O (I (F (F lP))) (E (Z (G (I (F lP))) u3) (E (Z (G (I (F lP))) v7) J)) (by decide +kernel)
lemma Bm:T m8 aq 8 []:=N (H (I (F lP))) (E u7 J) (by decide +kernel)
lemma v8:X m7 ac 6:=U _ (F (I (F lP))) (Z (G (H (F lP))) re)
lemma sQ:X m9 ac 4:=U _ (I (I (F lP))) (Z (G (H (G lP))) sN)
lemma ri:X lj ac 4:=U _ (G (G (I lP))) (Z (H (G (I lP))) sQ)
lemma v9:X 8652897 ac 4:=U _ (F (G (I lP))) (Z (I (G (I lP))) ri)
lemma Bk:X 8788032 ac 4:=U _ (G (H (I lP))) (Z (F (G (G lP))) sg)
lemma Bl:X 4527168 ac 4:=U _ (H (H (I lP))) (Z (H (G (I lP))) sQ)
lemma Bn:T m8 ac 8 lk:=N (F (H (I lP))) (E v8 (E re (E v9 (E v7 (E Bk (E Bl J)))))) (by decide +kernel)
lemma Bo:T m8 ac 8 []:=B jL (I (H (I lP))) Bm Bn
lemma uh:X m8 ac 8:=subRefuteFrom_of_rootFree Bo
lemma ui:X nP ah 8:=U _ (G (F (I lP))) (Z (H (F (I lP))) uh)
lemma BX:X my ah 8:=U _ (F (F (I lP))) (Z (I (F (I lP))) ui)
abbrev rp:List St:=(Rt nf 2148795700 fb ah 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11).flatMap (kidsL nf 0xffffffffffffffffffffffff 0x20820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BR:(Rt nf 2148795700 fb ah 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11).all (fun s=>!isGoalW 2148795700 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BQ:(rp.take 15).all (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BP:((rp.drop 15).take 11).all (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BO:((rp.drop 26).take 12).all (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BN:((rp.drop 38).take 13).all (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BM:(rp.drop 51).all (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:((((((((((chkTr (unpackSw 0x3643a146042331f3e27c68038c28857818444de51b5da59d49955c0461cc) l9 mx ae aT)&&(chkTr (unpackSw 0x7586546956137176d62d81d4215193297256) qh l9 ae aW))&&(aW.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5a35e45215624a04df29d2de21b25c19a1d900230e) oK l7 ae aQ))&&((((chkTr (unpackSw 0x81f7a30810057586546936177156d62d81d421719529325638d311) nQ oK ae bw)&&(bw.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x80250520468138684854b6c73cc4e365f36471341831e) nR nP ae a7))&&(chkTr (unpackSw 0x5986d071275160d64e68f28c1068a4) oo mw ac aS)))&&((((checkNodeS o8 270663680 717856768 134217727 nB A0 6 e4)&&(chkTr (unpackSw 0x54a58c5c748b4c85096d071274d61164e68f2872c740d44d1061418a48df) A3 o8 ak b3))&&(b3.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x2ce1cd28f19121025246035f4213233a23e47636617246226a06df8e17e28a27a11420411030030845d44d3595495516) tr A3 ag dt)))&&((((dt.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x20c230e3ce7236206df6a16627648977948538157d68d82971932562151d42d8494554) o8 tr ag du))&&(du.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x3964554173583d43138148d68977d585879369c75c65c5185d44d620a2ca1ca084144044) nc o8 ac dv)))&&(((((((dv.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x49f5a35e45624e152065b34f0431c9) nc nc ae bx))&&(bx.all (fun a=>ac.contains a)))&&(checkNodeS mz 2416967732 56485216258 kf jB 37053147428 9 e5))&&((((chkTr (unpackSw mA) mB mz ah dw)&&(dw.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x1c204e18100d20308f5988a471e28611240c2d21522440d0) 41886157287 mB ah dx))&&(dx.all (fun a=>ah.contains a))))&&((((checkNodeS qi 8589950976 5368745984 255 0 0 4 [])&&(checkNodeS nd 8606728192 5570072576 pA 32 34 7 e6))&&(ap.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x55e51949a59c4db5dd6e469f6207226617638468017828847c38c524c20718828c3c63813024043434450c5082002106) qj nd ay aL)))&&((((aL.all (fun a=>ap.contains a))&&(checkNodeS kl pB oL mY 32 33 9 c3))&&(chkTr (unpackSw 0x56239208652481869e20c3110054a379761d18b4121065988a471e28c4e0) mm nd ap aL))&&(chkTr (unpackSw 0x3570511cb4e36457dd45314d2c75df7418d941f11328759970d8813c10d924754d6df8533950955216a1) qj mm aF a8))))&&(((((((a8.all (fun a=>ap.contains a))&&(chkTr (unpackSw 0x55d51949a59c4db5de6e369f62072266176484b80778888a7c98cc25120d18e2901cf2d23d138e30e0c5081002) qk nd aG aL))&&(checkNodeS kl pB oL mY 32 33 9 e7))&&(chkTr (unpackSw 0x75c71961c65c50f5d058d4924d154e3a146241f3243633e00a11631220200640df2212df2a01a31e2264) nS m7 az b4))&&((((b4.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0x5455044865834c25c16dd69d61e84b80a78c8897c88c724920b3c3385301404342446006) l7 nS aq a9))&&(a9.all (fun a=>az.contains a)))&&(checkNodeS kl pB oL mY 32 33 9 e8)))&&((((chkTr (unpackSw 0x5982862c52032441811c28a47057466836c4601642106412) ql lj ac aR)&&(chkTr (unpackSw 0x2852c62032441811c27057466836c4601642) 18258067473 lj ac aR))&&(chkTr (unpackSw pM) 54774205632 nc ac bx))&&(checkNodeS kl pB oL mY k8 2375696927012 9 e9)))&&((((ac.all (fun a=>a==jO||aG.contains a))&&(jU.all (fun r=>po.contains r)))&&(ac.all (fun a=>a==j9||aF.contains a)))&&(ac.all (fun a=>a==jB||ay.contains a)))))&&(((((((chkTr (unpackSw 0x50e55a5824a05c880d8598818c721225e2863db4030dd) kl kl ah dy)&&(dy.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x1068a459828c71e4120067a449818c61e312) nQ nN ah a5))&&(chkTr (unpackSw 0x8c881a79488284e14b09d0170d174c64868c61870b6d22c919524f5d554d44f) nU oK ah bw))&&((((checkNodeS 57996217782 2148533556 55847684226 jq jB 39234185378 9 fa)&&(checkNodeS nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11 fb))&&(chkTr (unpackSw 0x4e365f1e406136249d19e01b31c5052063845918a271c2921044105d08e275c2d0144456250) nV nf ae dz))&&(dz.all (fun a=>ah.contains a))))&&((((chkKill nV 11 14 c4)&&(c4.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x49f61f31f01f19f5606d43da0ce2428485a171541b10f2838895c976145515b2cf8c34c86603480605036893a1) oM mm aM a8))&&(chkTr (unpackSw 0x8ce7d280f78d89085115204e08f00d1110d07546586956137166d72ce1d220f18d290251) nW oK ag bw)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sh:X l9 ae 4:=U _ (G (G (G lQ))) (Z (F (H (G lP))) sO)
lemma Bs:X qh ae 4:=U _ (H (G (G lQ))) (Z (F (G (G lQ))) sh)
lemma u8:X oK ae 6:=U _ (I (G (G lQ))) (Z (G (H (F lP))) re)
lemma Bt:X nQ ae 6:=U _ (G (H (G lQ))) (Z (H (H (G lQ))) u8)
lemma Bu:X nR ae 8:=U _ (F (H (G lQ))) (Z (I (F (I lP))) ui)
lemma Bp:X oo ac 4:=U _ (I (H (G lQ))) (Z (F (G (G lP))) sg)
lemma wc:X o8 ac 6:=O (G (F (G lQ))) (E sg (E Bp J)) (by decide +kernel)
lemma Bq:X A3 ak 6:=U _ (H (F (G lQ))) (Z (F (F (G lQ))) wc)
lemma xY:X tr ag 6:=U _ (I (F (G lQ))) (Z (G (I (G lQ))) Bq)
lemma Br:X o8 ag 6:=U _ (H (I (G lQ))) (Z (F (I (G lQ))) xY)
lemma u9:X nc ac 6:=U _ (I (I (G lQ))) (Z (G (G (H lQ))) Br)
lemma Bv:X nc ae 6:=U _ (H (G (H lQ))) (Z (F (G (H lQ))) u9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bw:X mz ae 9:=O (I (G (H lQ))) (E sh (E Bs (E u8 (E Bt (E Bu (E Bv J)))))) (by decide +kernel)
lemma va:X mB ah 9:=U _ (G (H (H lQ))) (Z (H (H (H lQ))) Bw)
lemma BY:X 41886157287 ah 9:=U _ (F (H (H lQ))) (Z (I (H (H lQ))) va)
lemma wd:X qi ao 4:=O (G (F (H lQ))) J (by decide +kernel)
lemma uj:X nd ap 7:=O (H (F (H lQ))) (E (Z (F (F (H lQ))) wd) J) (by decide +kernel)
lemma Bx:X qj ay 7:=U _ (I (F (H lQ))) (Z (G (I (H lQ))) uj)
lemma BI:T kl ay 9 []:=N (H (I (H lQ))) (E Bx J) (by decide +kernel)
lemma vb:X mm ap 7:=U _ (F (I (H lQ))) (Z (G (I (H lQ))) uj)
lemma xZ:X qj aF 7:=U _ (I (I (H lQ))) (Z (G (G (F lQ))) vb)
lemma BG:T kl aF 9 jK:=N (H (I (H lQ))) (E xZ J) (by decide +kernel)
lemma By:X qk aG 7:=U _ (H (G (F lQ))) (Z (G (I (H lQ))) uj)
lemma BE:T kl aG 9 kQ:=N (F (G (F lQ))) (E By J) (by decide +kernel)
lemma x8:X nS az 7:=U _ (I (G (F lQ))) (Z (G (H (F lQ))) u7)
lemma Bz:X l7 aq 7:=U _ (H (H (F lQ))) (Z (F (H (F lQ))) x8)
lemma BC:T kl aq 9 jU:=N (I (H (F lQ))) (E Bz J) (by decide +kernel)
lemma BA:X ql ac 4:=U _ (G (F (F lQ))) (Z (I (G (I lP))) ri)
lemma BB:X 18258067473 ac 4:=U _ (H (F (F lQ))) (Z (I (G (I lP))) ri)
lemma x9:X 54774205632 ac 6:=U _ (F (F (F lQ))) (Z (F (G (H lQ))) u9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BD:T kl ac 9 nT:=N (I (F (F lQ))) (E v9 (E BA (E rV (E ri (E re (E BB (E x9 J))))))) (by decide +kernel)
lemma BF:T kl ac 9 jU:=B jL (I (H (I lP))) BC BD
lemma BH:T kl ac 9 kQ:=B jO (G (I (F lQ))) BE (rootFree_reqMono (H (I (F lQ))) BF)
lemma BJ:T kl ac 9 jK:=B j9 (F (I (F lQ))) BG BH
lemma BK:T kl ac 9 []:=B jB (I (I (F lQ))) BI BJ
lemma ya:X kl ac 9:=subRefuteFrom_of_rootFree BK
lemma wf:X kl ah 9:=U _ (G (G (I lQ))) (Z (H (G (I lQ))) ya)
lemma BL:X nQ ah 6:=U _ (F (G (I lQ))) (Z (G (F (F lP))) sP)
lemma yd:X nU ah 6:=U _ (I (G (I lQ))) (Z (H (H (G lQ))) u8)
lemma BZ:X 57996217782 ah 9:=O (G (H (I lQ))) (E sP (E yb (E yc (E BL (E yd (E we J)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uk:X nf ah 11:=O (H (H (I lQ))) (E BS (E we (E ye (E BT (E BU (E BV (E BW (E yb (E sP (E yc (E BX (E ui (E BY (E wf (E BZ J))))))))))))))) (expandR nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 8 (Rt nf 2148795700 fb ah 0xffffffffffffffffffffffff 0x20820820820820820820820 0x218618a29249269a69a69a6 11) BR (all_first rp (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 15 BQ (all_next rp (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 15 11 BP (all_next rp (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 26 12 BO (all_next rp (Fn nf 2148795700 56921426115 0xffffffffffffffffffffffff 0x20820820820820820820820 10) 38 13 BN BM)))))
lemma vc:X nV ae 11:=U _ (F (H (I lQ))) (Z (I (H (I lQ))) uk)
lemma LY:T js c4 14 [63,oH,lH,kG,mf,jL,j9,jV,jG,jO]:=killP (G (F (I lQ))) (Z (H (F (I lQ))) vc)
lemma yf:X oM aM 7:=U _ (F (F (I lQ))) (Z (G (G (F lQ))) vb)
lemma vd:X nW ag 6:=U _ (I (F (I lQ))) (Z (H (H (G lQ))) u8)
abbrev ul:List St:=(Rt ma 11026038784 fc aM kO nX 0x9638e49659a68e2 10).flatMap (kidsL ma kO nX 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B3:(Rt ma 11026038784 fc aM kO nX 0x9638e49659a68e2 10).all (fun s=>!isGoalW 11026038784 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B2:(ul.take 11).all (Fn ma 11026038784 22788177920 kO nX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B1:((ul.drop 11).take 5).all (Fn ma 11026038784 22788177920 kO nX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B0:(ul.drop 16).all (Fn ma 11026038784 22788177920 kO nX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:((((((((((chkTr (unpackSw 0x35a39b45d41e3193dc8e35d705a09b15e11d0190dc75d2cb) qm nW aj b5)&&(b5.all (fun a=>ag.contains a)))&&(checkNodeS pC 2148794368 5369233408 511 0 0 3 []))&&(chkTr (unpackSw 0x4df51354758d4995c181f84888e79a8c21da21925928f19b2c335a39b3d941931c44405a09c0db11901d15969d61e) oC pC INP_ALL c5))&&((((chkTr (unpackSw 0x1a14a00246223231db4da05e7e265c35d51b08c68a38b55c0d83d75de44559d) 11995709440 oC INP_ALL b6)&&(chkTr (unpackSw 0x50854e59a4a05c27c880984f89b7898c31da20b25129d19b2c539141c31c44405a09b0dc11901d15d69971e) 20719861760 oB ah aP))&&(checkNodeS ng 10740580352 4295532544 m3 0 0 5 []))&&(chkTr (unpackSw 0x51359381f89f20728735a3993dc41b31d45e05a09d0dc11901b15e) nh ng INP_ALL c6)))&&((((chkTr (unpackSw mP) qn py ah bv)&&(chkTr (unpackSw 0x4977a361d18b005311) 23991418880 px ah aL))&&(checkNodeS ma 11026038784 22788177920 kO nX 0x9638e49659a68e2 10 fc))&&(aM.all (fun a=>aj.contains a))))&&((((aM.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x4d85167d281084f89178d8ce1ce20f25029118d2d235239004608465e69c) v2 ma b7 bz))&&(bz.all (fun a=>aM.contains a)))&&(chkKill v2 10 14 b7)))&&(((((((checkNodeS mq 18087940 67108865 255 0 0 4 [])&&(chkTr (unpackSw 0x9521369439781851601819f6203237a44a21162987024168865841622e47484585ca0d42606da3c284855a05464e) ni mq ac aU))&&(aU.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x51359381f89f20728738d40d081101699719) lx ni ac bA))&&((((bA.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x49258d5d154f4d050e7918928cd84e7cf81060d7117526d064e68f3124123cf34f0061060c304318c28c2491c9) pN lx ag b8))&&(b8.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x3cd85f6d95532470c1) pO pN ag b9)))&&((((b9.all (fun a=>ag.contains a))&&(chkTr (unpackSw nY) o9 pO an bB))&&(bB.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x4565dc1447502ca8e241c59010471628a8a23134993544da39551b) oN o9 ao bd)))&&((((bd.all (fun a=>an.contains a))&&(checkNodeS l8 2148533504 ts m3 0 0 5 []))&&(chkTr (unpackSw jR) pD l8 INP_ALL bW))&&(chkTr (unpackSw 0x18c4860187a461e3124c250324c5580c68646de3d25c6585) nO pD INP_ALL fd))))&&(((((((chkTr (unpackSw 0x82308520b51769d391) nU nO INP_ALL dA)&&(chkTr (unpackSw pP) tu nU INP_ALL dB))&&(chkTr (unpackSw 0x34d0411c74d965f7d35de76459d7233cd0c124755f6d385951b6a1) m7 tu INP_ALL fe))&&(chkTr (unpackSw pQ) rC m7 INP_ALL dC))&&((((checkNodeS nD 19267624 679514113 js lI 9316451 8 ff)&&(ap.all (fun a=>ag.contains a)))&&(checkNodeS oN 2228264 8421376 255 0 0 4 []))&&(chkTr (unpackSw 0x4e05215625a349f5e4) nj oN ae bf)))&&((((bf.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x8d08918527ce78d80f1442ca75c5d6) nj nj ag bf))&&(bf.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x39208651882469e20c4121065988a471e28c) tv nd ap aL)))&&((((chkTr (unpackSw 0x54f50d4925904d15ce6db69961e71e65e84980778c88a7cb8c824d21218e28f1d02d13c33813064043454420c5085005102046) 42960322560 oB ag aP)&&(checkNodeS tw 10739646504 34368692226 js lI 9320673 8 fg))&&(chkTr (unpackSw 0x4df5205625a14a35e47e381f1c720728734d38d40d041081101659699719) nZ tw ap dD))&&(dD.all (fun a=>ap.contains a)))))&&(((((((checkNodeS jX pE oO kO mC 562714977 10 fh)&&(chkTr (unpackSw 0x4ca50459c4a25d07c78018998cd1cb20525c29d1992d135138641e04511b65d) oP jX ay ca))&&(ca.all (fun a=>ap.contains a)))&&(chkKill oP 10 14 ay))&&((((chkTr (unpackSw 0x88e78881a8428d430b39d3c54571da29d18921b2432d561b6c1753003156495) qo oJ ah bu)&&(checkNodeS qp 2147500032 22548656128 4095 32 32 5 fj))&&(chkTr (unpackSw 0x4ce7d264d1cf05035149179861119501631750f80c68f08a38b5928a471828c1224245d28de15c55085c6d0) 51552390144 qp ag cb))&&(cb.all (fun a=>ah.contains a))))&&((((checkNodeS qq 2147483680 34930165890 4095 32 32 5 fk)&&(chkTr (unpackSw 0x8cd7d280e78f8918501530580940151170d674f64d69260e7116d02c71c72075d54d344e34f38d) 35442268224 qq ag cc))&&(cc.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x4cd7d264f1d10507986151970165188246a42230a239288c70c10a8de15c85c) 36516276352 qp ag cb)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yg:X qm aj 6:=U _ (G (G (G lR))) (Z (H (G (G lR))) vd)
lemma wg:X pC INP_ALL 3:=O (F (G (G lR))) J (by decide +kernel)
lemma sR:X oC INP_ALL 3:=U _ (I (G (G lR))) (Y 488 wg)
lemma B4:X 11995709440 INP_ALL 3:=U _ (G (H (G lR))) (Y 248 sR)
lemma B5:X 20719861760 ah 4:=U _ (H (H (G lR))) (Z (I (F (G lP))) rV)
lemma rW:X ng INP_ALL 5:=O (F (H (G lR))) J (by decide +kernel)
lemma yh:X nh INP_ALL 5:=U _ (I (H (G lR))) (Y 940 rW)
lemma B6:X qn ah 6:=U _ (G (F (G lR))) (Z (F (H (F lP))) ug)
lemma B7:X 23991418880 ah 4:=U _ (H (F (G lR))) (Z (F (H (H lP))) ue)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve:X ma aM 10:=O (F (F (G lR))) (E yf (E (Z (I (F (G lR))) yg) (E (Y 3951 sR) (E (Y 3951 B4) (E (Z (G (I (G lR))) ue) (E (Z (G (I (G lR))) B5) (E (Y 3951 yh) (E (Z (G (I (G lR))) ug) (E (Z (G (I (G lR))) B6) (E (Z (G (I (G lR))) B7) J)))))))))) (expandR ma 11026038784 22788177920 kO nX 7 (Rt ma 11026038784 fc aM kO nX 0x9638e49659a68e2 10) B3 (all_first ul (Fn ma 11026038784 22788177920 kO nX 9) 11 B2 (all_next ul (Fn ma 11026038784 22788177920 kO nX 9) 11 5 B1 B0)))
lemma B8:X v2 b7 10:=U _ (H (I (G lR))) (Z (F (I (G lR))) ve)
lemma LZ:T js b7 14 [63,oH,lH,kG,kd,jL,j9,jV,jG,jO]:=killP (I (I (G lR))) B8
lemma rX:X mq ad 4:=O (G (G (H lR))) J (by decide +kernel)
lemma sS:X ni ac 4:=U _ (H (G (H lR))) (Z (F (G (H lR))) rX)
lemma sT:X lx ac 4:=U _ (I (G (H lR))) (Z (G (H (H lR))) sS)
lemma vf:X pN ag 4:=U _ (H (H (H lR))) (Z (F (H (H lR))) sT)
lemma vg:X pO ag 4:=U _ (I (H (H lR))) (Z (G (F (H lR))) vf)
lemma sU:X o9 an 4:=U _ (H (F (H lR))) (Z (F (F (H lR))) vg)
lemma yi:X oN ao 4:=U _ (I (F (H lR))) (Z (G (I (H lR))) sU)
lemma p6:X l8 INP_ALL 5:=O (H (I (H lR))) J (by decide +kernel)
lemma si:X pD INP_ALL 5:=U _ (F (I (H lR))) (Y 1450 p6)
lemma vh:X nO INP_ALL 5:=U _ (I (I (H lR))) (Y 490 si)
lemma vi:X nU INP_ALL 5:=U _ (G (G (F lR))) (Y 2467 vh)
lemma vj:X tu INP_ALL 5:=U _ (H (G (F lR))) (Y 3235 vi)
lemma wh:X m7 INP_ALL 5:=U _ (F (G (F lR))) (Y 3237 vj)
lemma vk:X rC INP_ALL 5:=U _ (I (G (F lR))) (Y 3149 wh)
lemma wi:X nD ap 8:=O (G (H (F lR))) (E (Z (F (F (H lQ))) yi) (E (Z (H (H (F lR))) u6) (E (Y 3579 vk) (E (Z (H (H (F lR))) uf) J)))) (by decide +kernel)
lemma sj:X oN ac 4:=O (F (H (F lR))) J (by decide +kernel)
lemma yj:X nj ae 4:=U _ (I (H (F lR))) (Z (G (F (F lR))) sj)
lemma yk:X nj ag 4:=U _ (H (F (F lR))) (Z (F (F (F lR))) yj)
lemma ym:X tv ap 7:=U _ (I (F (F lR))) (Z (G (I (H lQ))) uj)
lemma yl:X 42960322560 ag 4:=U _ (G (I (F lR))) (Z (I (F (G lP))) rV)
lemma B9:X tw ap 8:=O (H (I (F lR))) (E (Z (H (H (F lR))) vd) (E (Z (H (H (F lR))) yk) (E (Z (F (F (H lQ))) yi) (E (Z (H (H (F lR))) yl) J)))) (by decide +kernel)
lemma Ca:X nZ ap 8:=U _ (F (I (F lR))) (Z (I (I (F lR))) B9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wj:X jX ap 10:=O (G (G (I lR))) (E wi (E (Z (H (H (F lR))) uf) (E (Z (H (H (F lR))) yk) (E ym (E Ca J))))) (by decide +kernel)
lemma Cb:X oP ay 10:=U _ (H (G (I lR))) (Z (F (G (I lR))) wj)
lemma L0:T js ay 14 [63,oH,lH,mf,kd,jL,j9,jV,jG,jO]:=killP (I (G (I lR))) Cb
lemma Cc:X qo ah 4:=U _ (G (H (I lR))) (Z (G (H (H lP))) u5)
lemma yn:X qp ah 5:=O (H (H (I lR))) (E Cc J) (by decide +kernel)
lemma Cg:X 51552390144 ag 5:=U _ (F (H (I lR))) (Z (I (H (I lR))) yn)
lemma yo:X qq ae 5:=O (G (F (I lR))) (E sh J) (by decide +kernel)
lemma Ch:X 35442268224 ag 5:=U _ (H (F (I lR))) (Z (F (F (I lR))) yo)
lemma Ci:X 36516276352 ag 5:=U _ (I (F (I lR))) (Z (I (H (I lR))) yn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:((((((((((chkTr (unpackSw pQ) 818085888 oo ag a4)&&(chkTr (unpackSw 0x3cd0c155f8536d924739208652481869e20c3110054a379761d18b5a34e0) oQ qi ax cd))&&(cd.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x3187a418c61e4920064173953543d6) oQ oQ an bC))&&((((bC.all (fun a=>ax.contains a))&&(checkNodeS pa A4 549523456 m3 nB 2210 7 fl))&&(az.all (fun a=>ag.contains a)))&&(az.all (fun a=>an.contains a))))&&((((checkNodeS pb A4 583610368 q4 32 32 8 fm)&&(chkTr (unpackSw 0x4d77dd6631cb04535149679c62218a00431051682269c20a0843908de85c) 62292467712 pb az bg))&&(bg.all (fun a=>az.contains a)))&&(chkTr (unpackSw 0x4e37dd6571cb0453514a279c61618a00431051d8176a320b08539159c89672228a1044105e48de55c85c) 61218459648 pb az bg)))&&((((chkTr (unpackSw 0x4c77d365f1d904134d48a79662219c0043105098096895a289c70a2961044105cc8cc74c) 46171077312 pb az bg)&&(chkTr (unpackSw 0x4df7d36471d904134d4a279660a19c00431052281668a21c0843905a370b5e474c) 61203521088 pb az bg))&&(chkTr (unpackSw 0x75c61c65c50f5d05914924cd54e44e31008914a10b00c0470c82c818a8e27a27e2) nJ m7 az b4))&&(chkTr (unpackSw 0x84a80978788b7c88cc) 10918464 nS az a9)))&&(((((((checkNodeS tx 10739910144 52626569408 jJ mn 0x238e28a28a5965 11 fn)&&(chkKill tx 11 14 az))&&(chkTr (unpackSw 0x4da51b55d59c4995de7c880984b88a7878cc3d10c5) mZ jX aH ca))&&(chkTr (unpackSw 0x7d28867a480c8588de34d40131e3873d34591c728318c2552db6537046186956d67560410060d71574d6498) qr mZ bD dE))&&((((dE.all (fun a=>aH.contains a))&&(chkTr (unpackSw 0x4808900714c10b0ca) mD qr bE bF))&&(bF.all (fun a=>bD.contains a)))&&(chkTr (unpackSw 0x8582351720b69139d6d064e0067a449818c61231e) k9 mD ce bF)))&&((((bF.all (fun a=>bE.contains a))&&(chkKill k9 10 14 ce))&&(chkTr (unpackSw 0x7642e441059610472229c88a6ca26261f19f6601e06a1221) nj o9 an bd))&&(checkNodeS nl 8858501176 52210794496 js nB 2275 8 fo)))&&((((aD.all (fun a=>an.contains a))&&(chkTr (unpackSw oq) ly nl al aX))&&(aX.all (fun a=>aD.contains a)))&&(checkNodeS kt pF oR jq 32 32 9 c7))))&&(((((((chkTr (unpackSw 0x39144b41735d3e330581d8c88947da85a7826857477136596c26015175c94c555348320b1c72471860850c1) n0 nl aE aX)&&(chkTr (unpackSw 0x50a4a259c4d05c468b62365174584a80978988b7cf8c32071cd2c138d442081) ly n0 aq bh))&&(bh.all (fun a=>aE.contains a)))&&(chkTr (unpackSw pL) pD py ah bv))&&((((chkTr (unpackSw 0x18348901b7a161530f1c24c205a21b5032445440dc2c65c615e28558511d) q5 oC INP_ALL b6)&&(checkNodeS mb 2165571840 5469896896 ke jB 39251490913 8 fp))&&(chkTr (unpackSw 0x4e165f1e30643624957a161519701831650982369720b08c38a70b11e41c5cc74c44454a6ca) my mb ae cf))&&(cf.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw lJ) lz my ai cg)&&(cg.all (fun a=>ae.contains a)))&&(checkNodeS kt pF oR jq 32 32 9 ch))&&(aG.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x55550948f5a14db5c36e168b61172366374584f80778d88d7d18c124919028f1d02c43cf30e4420c3002102) ly n0 aB bh)&&(checkNodeS n1 v3 5368745984 m3 0 0 4 []))&&(chkTr (unpackSw pR) A5 n1 ac ci))&&(ci.all (fun a=>ac.contains a)))))&&(((((((chkTr (unpackSw 0x35a39945e41d31b3dc81f51305a09b15e11d0190dc699207) 14180155392 n1 ac ci)&&(checkNodeS ly 8610136064 5570072576 js nz 141474 7 fq))&&(chkTr (unpackSw 0x75b44f1432c95d58e1) p7 rC INP_ALL dF))&&(chkTr (unpackSw 0xd60953110174857a361d18b158054) rD p7 INP_ALL bX))&&((((chkTr (unpackSw 0x3e10d554f8436db24938352132301749178561d18b4055a34641585e43600544e0) n2 p7 INP_ALL bX)&&(checkNodeS lz 8861532160 ty ke nB A0 7 fr))&&(chkTr (unpackSw 0x4561537572d48d541c11929a89b0cd24e84f1827837c9) mE o9 ac bd))&&(chkTr (unpackSw tz) rE mE ac aN)))&&((((aN.all (fun a=>ac.contains a))&&(checkNodeS kt pF oR jq lI 9586785 9 fs))&&(ac.all (fun a=>a==jG||aB.contains a)))&&(lr.all (fun r=>[jG,jL,jV,jO].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cd:X 818085888 ag 4:=U _ (G (G (G lS))) (Z (H (I (H lP))) uf)
lemma wk:X oQ ax 4:=U _ (H (G (G lS))) (Z (F (G (G lS))) wd)
lemma Ce:X oQ an 4:=U _ (I (G (G lS))) (Z (G (H (G lS))) wk)
lemma Cf:X pa az 7:=O (H (H (G lS))) (E (Z (F (H (G lS))) Cd) (E (Z (I (H (G lS))) Ce) J)) (by decide +kernel)
lemma vl:X pb az 8:=O (G (F (G lS))) (E Cf J) (by decide +kernel)
lemma Cj:X 62292467712 az 8:=U _ (H (F (G lS))) (Z (F (F (G lS))) vl)
lemma Ck:X 61218459648 az 8:=U _ (I (F (G lS))) (Z (F (F (G lS))) vl)
lemma Cl:X 46171077312 az 8:=U _ (G (I (G lS))) (Z (F (F (G lS))) vl)
lemma Cm:X 61203521088 az 8:=U _ (H (I (G lS))) (Z (F (F (G lS))) vl)
lemma Cn:X nJ az 7:=U _ (F (I (G lS))) (Z (G (H (F lQ))) u7)
lemma Co:X 10918464 az 7:=U _ (I (I (G lS))) (Z (F (H (F lQ))) x8)
lemma Cp:X tx az 11:=O (G (G (H lS))) (E (Z (F (H (G lS))) Cg) (E (Z (F (H (G lS))) Ch) (E (Z (F (H (G lS))) Ci) (E Cj (E Ck (E Cl (E Cm (E Cn (E Co J))))))))) (by decide +kernel)
lemma L1:T js az 14 [63,oH,kG,mf,kd,jL,j9,jV,jG,jO]:=killP (H (G (H lS))) Cp
lemma yp:X mZ aH 10:=U _ (F (G (H lS))) (Z (F (G (I lR))) wj)
lemma yq:X qr bD 10:=U _ (I (G (H lS))) (Z (G (H (H lS))) yp)
lemma wl:X mD bE 10:=U _ (H (H (H lS))) (Z (F (H (H lS))) yq)
lemma Cq:X k9 ce 10:=U _ (I (H (H lS))) (Z (G (F (H lS))) wl)
lemma L2:T js ce 14 [63,lH,kG,mf,kd,jL,j9,jV,jG,jO]:=killP (H (F (H lS))) Cq
lemma Cr:X nj an 4:=U _ (F (F (H lS))) (Z (G (I (H lR))) sU)
lemma um:X nl aD 8:=O (I (F (H lS))) (E (Z (G (I (H lS))) Cr) (E (Z (G (I (H lS))) sU) J)) (by decide +kernel)
lemma Cs:X ly al 8:=U _ (H (I (H lS))) (Z (F (I (H lS))) um)
lemma CB:T kt al 9 []:=N (I (I (H lS))) (E Cs J) (by decide +kernel)
lemma vm:X n0 aE 8:=U _ (G (G (F lS))) (Z (F (I (H lS))) um)
lemma Ct:X ly aq 8:=U _ (H (G (F lS))) (Z (F (G (F lS))) vm)
lemma Cz:T kt aq 9 nC:=N (I (I (H lS))) (E Ct J) (by decide +kernel)
lemma yr:X pD ah 6:=U _ (I (G (F lS))) (Z (F (H (F lP))) ug)
lemma yu:X q5 INP_ALL 3:=U _ (G (H (F lS))) (Y 248 sR)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yv:X mb ah 8:=O (H (H (F lS))) (E yr (E ug (E ue (E (Y 3967 sR) (E ye (E (Y 3967 yu) J)))))) (by decide +kernel)
lemma vn:X my ae 8:=U _ (F (H (F lS))) (Z (I (H (F lS))) yv)
lemma wm:X lz ai 8:=U _ (G (F (F lS))) (Z (H (F (F lS))) vn)
lemma Cx:T kt aG 9 kY:=N (F (F (F lS))) (E (Z (I (F (F lS))) wm) J) (by decide +kernel)
lemma Cu:X ly aB 8:=U _ (G (I (F lS))) (Z (F (G (F lS))) vm)
lemma Cv:T kt aB 9 la:=N (I (I (H lS))) (E Cu J) (by decide +kernel)
lemma sV:X n1 ac 4:=O (H (I (F lS))) J (by decide +kernel)
lemma yw:X A5 ac 4:=U _ (F (I (F lS))) (Z (I (I (F lS))) sV)
lemma yx:X 14180155392 ac 4:=U _ (G (G (I lS))) (Z (I (I (F lS))) sV)
lemma vo:X ly ac 7:=O (H (G (I lS))) (E sV (E yw (E yx J))) (by decide +kernel)
lemma sW:X p7 INP_ALL 5:=U _ (F (G (I lS))) (Y 2645 vk)
lemma rY:X rD INP_ALL 5:=U _ (I (G (I lS))) (Y 853 sW)
lemma rj:X n2 INP_ALL 5:=U _ (G (H (I lS))) (Y 853 sW)
lemma sl:X lz ac 7:=O (H (H (I lS))) (E (Y 4087 rY) (E (Y 4087 rj) J)) (by decide +kernel)
lemma sk:X mE ac 4:=U _ (F (H (I lS))) (Z (G (I (H lR))) sU)
lemma wn:X rE ac 4:=U _ (I (H (I lS))) (Z (G (F (I lS))) sk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cw:T kt ac 9 lr:=N (H (F (I lS))) (E vo (E sl (E sk (E wn J)))) (by decide +kernel)
lemma Cy:T kt ac 9 la:=B jG (F (F (I lS))) Cv (rootFree_reqMono (I (F (I lS))) Cw)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lK:((((((((((la.all (fun r=>[jO,jL,jV].contains r))&&(ac.all (fun a=>a==jV||al.contains a)))&&(chkTr (unpackSw 0x5445815c24854c350671975a65b2442852c31811c620240d44e34f10189f8e07e1) tA kt af dG))&&(dG.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x3423834454063013c47c28038c68857818445d714575d2cb) m4 pO af bB)&&(chkTr (unpackSw 0x180540960d511315718c20a28c31239041249759861e69c71e7a48228a4) q6 m4 ac aO))&&(aO.all (fun a=>af.contains a)))&&(checkNodeS os 2490408 8425473 m3 nB A0 6 ft)))&&((((chkTr (unpackSw 0x4e351f5625a44a05e17e48248a47a41c52012442861822c335138d41231204608610600665d69971e61e) lc os ae dH)&&(dH.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x7d989a79c81b85d8de34d40d3101c728718a65c7190411010044d3593496) nE lc aj aY))&&(aY.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x70374960f6e16552852c51912631d72034014413df3531060e40588a47d6598) A6 nE ad dI)&&(dI.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x8620c69e392824518) p8 A6 an dJ))&&(dJ.all (fun a=>ad.contains a))))&&(((((((chkTr (unpackSw 0x850c520b24b3913d14994da51d55b59c5de69c6dd823863) mF m4 af aO)&&(chkTr (unpackSw 0x11d01c0d909b05a15e3107a218a496) mF mF aj aN))&&(aN.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x6c17446836426067053cd44d0c61412472c75535d385f8df) 822083633 mF af cj))&&((((cj.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0xc33cf6db861249555) pc mF af aN))&&(chkTr (unpackSw 0x4c25045435854865c18227a420a18c35a39c3db41d31e459) mq oN af bf))&&(chkTr (unpackSw 0x1004d08f0ce11115218e1d020f24d2912d24964d662265f6a16e07237647a07e2) lA mq ag bG)))&&((((bG.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x39945e41d35a3db31c81c8de89d7da85979b5135532072470810c1) q7 lA aj bi))&&(bi.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x6977557186136546d65185d73854434063013423c408614520b2cb8238e3) pd q7 ac bH)))&&((((bH.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x4855815c65444c25037a361d31118b) pd pd af bj))&&(bj.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x10628c41259871e8a4) qZ m4 af aO))))&&(((((((chkTr (unpackSw 0x7a135a41d31b3993dc45e1d42971952132562d80541170130950d6158495) nh lc ae aY)&&(chkTr (unpackSw 0x7907d284f80d88e8d10040460c310618a1cc24928c4964d855559860f6516cd69071274e) md nh ag ck))&&(ck.all (fun a=>ae.contains a)))&&(chkTr (unpackSw pR) pe md ag cl))&&((((cl.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x3c444640330138534255c5de59b49951d4da2898a1) p9 pe af bI))&&(bI.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1038a128940f4da49959b5de51d55c) qa p9 af dK)))&&((((dK.all (fun a=>af.contains a))&&(checkNodeS pf 286523444 616562689 ke lv 0x8618e38e38e3 8 fu))&&(chkTr (unpackSw tB) 971243577 pf af cm))&&(cm.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x7d48158d8897793856) m0 nl aD aX)&&(chkTr (unpackSw tC) lB lA ag bi))&&(chkTr (unpackSw 0x4643603e13a231f4236db2490c3555) lB lB ae bJ))&&(bJ.all (fun a=>ag.contains a)))))&&(((((((chkTr (unpackSw 0x170540950d61131581931d42152562972d831149761d7a3) oD m4 ac aO)&&(chkTr (unpackSw 0x5a35e45225614a04df20a18869c61a08400239030e) n3 oD ae bK))&&(bK.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8a17a140f30f28918971b61b103003595495) qs n3 ae cn))&&((((cn.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x3110054977a361d18b) 30064885760 qi ao cd))&&(checkNodeS mG 10737436416 21474943104 js mC 596523233 8 fv))&&(ar.all (fun a=>ae.contains a))))&&((((ar.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x5184988247a41c22062442851832c139231208100669e61e) tD mG ar bk))&&(bk.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x3c145341f31938735915612201c08a05c5625d75a349d50b4df6ca74b72161b6896472df2a02088e37a0820) nZ tD aD dL)))&&((((dL.all (fun a=>ar.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma CA:T kt ac 9 kY:=B jO (G (I (F lQ))) Cx (rootFree_reqMono (G (G (G lK))) Cy)
lemma CC:T kt ac 9 nC:=B jL (I (H (I lP))) Cz CA
lemma CD:T kt ac 9 []:=B jV (H (G (G lK))) CB CC
lemma yy:X kt ac 9:=subRefuteFrom_of_rootFree CD
lemma wu:X tA af 9:=U _ (F (G (G lK))) (Z (I (G (G lK))) yy)
lemma rk:X m4 af 4:=U _ (G (H (G lK))) (Z (F (F (H lR))) vg)
lemma un:X q6 ac 4:=U _ (H (H (G lK))) (Z (F (H (G lK))) rk)
lemma sX:X os ac 6:=O (I (H (G lK))) (E sj (E un J)) (by decide +kernel)
lemma rl:X lc ae 6:=U _ (G (F (G lK))) (Z (H (F (G lK))) sX)
lemma yz:X nE aj 6:=U _ (F (F (G lK))) (Z (I (F (G lK))) rl)
lemma yA:X A6 ad 6:=U _ (G (I (G lK))) (Z (H (I (G lK))) yz)
lemma CH:X p8 an 6:=U _ (F (I (G lK))) (Z (I (I (G lK))) yA)
lemma sY:X mF af 4:=U _ (G (G (H lK))) (Z (F (H (G lK))) rk)
lemma yB:X mF aj 4:=U _ (H (G (H lK))) (Z (F (G (H lK))) sY)
lemma CE:X 822083633 af 4:=U _ (I (G (H lK))) (Z (G (H (H lK))) yB)
lemma yE:X pc af 4:=U _ (H (H (H lK))) (Z (F (G (H lK))) sY)
lemma wo:X mq af 4:=U _ (F (H (H lK))) (Z (G (F (F lR))) sj)
lemma sn:X lA ag 4:=U _ (I (H (H lK))) (Z (G (F (H lK))) wo)
lemma uo:X q7 aj 4:=U _ (H (F (H lK))) (Z (F (F (H lK))) sn)
lemma wp:X pd ac 4:=U _ (I (F (H lK))) (Z (G (I (H lK))) uo)
lemma yF:X pd af 4:=U _ (H (I (H lK))) (Z (F (I (H lK))) wp)
lemma CF:X qZ af 4:=U _ (I (I (H lK))) (Z (F (H (G lK))) rk)
lemma wq:X nh ae 6:=U _ (G (G (F lK))) (Z (I (F (G lK))) rl)
lemma yC:X md ag 6:=U _ (H (G (F lK))) (Z (F (G (F lK))) wq)
lemma wr:X pe ag 6:=U _ (I (G (F lK))) (Z (G (H (F lK))) yC)
lemma yD:X p9 af 6:=U _ (H (H (F lK))) (Z (F (H (F lK))) wr)
lemma yG:X qa af 6:=U _ (I (H (F lK))) (Z (G (F (F lK))) yD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up:X pf af 8:=O (H (F (F lK))) (E CE (E yE (E yF (E wo (E CF (E rk (E yD (E yG J)))))))) (by decide +kernel)
lemma wv:X 971243577 af 8:=U _ (F (F (F lK))) (Z (I (F (F lK))) up)
lemma CI:X m0 aD 8:=U _ (G (I (F lK))) (Z (F (I (H lS))) um)
lemma uq:X lB ag 4:=U _ (H (I (F lK))) (Z (F (F (H lK))) sn)
lemma sp:X lB ae 4:=U _ (F (I (F lK))) (Z (I (I (F lK))) uq)
lemma rm:X oD ac 4:=U _ (G (G (I lK))) (Z (F (H (G lK))) rk)
lemma so:X n3 ae 4:=U _ (H (G (I lK))) (Z (F (G (I lK))) rm)
lemma vp:X qs ae 4:=U _ (I (G (I lK))) (Z (G (H (I lK))) so)
lemma wt:X 30064885760 ao 4:=U _ (H (H (I lK))) (Z (F (G (G lS))) wd)
lemma vq:X mG ar 8:=O (F (H (I lK))) (E (Z (I (H (I lK))) rl) (E (Z (I (H (I lK))) sp) (E (Z (I (H (I lK))) vp) (E (Z (I (H (I lK))) so) (E (Z (G (F (I lK))) wt) J))))) (by decide +kernel)
lemma CG:X tD ar 8:=U _ (H (F (I lK))) (Z (F (F (I lK))) vq)
lemma CJ:X nZ aD 8:=U _ (I (F (I lK))) (Z (G (I (I lK))) CG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:((((((((((checkNodeS qt 8877637688 53297123329 jo jB 37086709862 11 fw)&&(aD.all (fun a=>af.contains a)))&&(chkKill qt 11 14 aD))&&(checkNodeS jA lC lD jq 32 33 9 c3))&&((((chkTr (unpackSw 0x19848600c7a461e3121d44c22155032565442d75c514b8e375d451) 46182170667 n0 aB bh)&&(checkNodeS jA lC lD jq 32 32 9 fx))&&(chkTr (unpackSw 0x4da5de41010428a59c7168a249951b) mm mm aH a8))&&(chkTr (unpackSw 0x5a45df5235604a14e228c2c720724889e8d981d85a79b7dc71274d6916ce60f6501061410810c2) qu mm ay a4)))&&((((a4.all (fun a=>aH.contains a))&&(checkNodeS jA lC lD jq 32 33 9 c8))&&(checkNodeS lx 10739777536 1074266112 255 0 0 4 []))&&(chkTr (unpackSw 0x4db7c36551e104934f49978118180920359e8867182a410c4125dc8c47562e214a45055c) pc lx ad a9)))&&((((a9.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x8620c69839e81252461331379310428a71641c8905a27644586e23d66543547d4) q6 pc an bj))&&(bj.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x5815c55035444864c22992dd21b25c19e1da89f8df7067416836c460564210114140d44d) 35987128353 lj af aR)))&&(((((((chkTr (unpackSw 0x3413824464033053c47d38148d88957978564d75130450816596997191c7207287) ql mx af aT)&&(chkTr (unpackSw nA) 698613801 qa af bI))&&(bI.all (fun a=>af.contains a)))&&(checkNodeS qv 8609071144 36112957441 js mC 562968803 8 fy))&&((((chkTr (unpackSw 0x4865855c15444c25037a461271174d6d064e68f18c) nZ qv aq co)&&(co.all (fun a=>aD.contains a)))&&(checkNodeS jA lC lD jq 32 32 9 dM))&&(chkTr (unpackSw 0x3d34564173183953540c714a10b00c0890485585d36cc74770b60a68964885f8df) nJ m7 INP_ALL dC)))&&((((chkTr (unpackSw 0x5e42e440d59f10171929388756226248719f4e01e0521221) nS nJ INP_ALL bY)&&(chkTr (unpackSw 0x59449471a61a2622a02e41a31df22140e30e0e211f1640200630a1) nW nJ INP_ALL bY))&&(chkTr (unpackSw 0x5982922d120f25018d1ce8a471175268f6d060d64e11215108f0d000d04e) 35442266112 lj ac aR))&&(checkNodeS jA lC lD jq k8 2513169430754 9 fz)))&&((((ld.all (fun r=>[jB,j9,jG].contains r))&&(mH.all (fun r=>[jG,j9].contains r)))&&(chkTr (unpackSw 0x4de51854658c4925e47dd80c84588b7918cb1db20b24318f35a39e3c241b31a45d05c08610601c65969d71e) me jA an a3))&&(a3.all (fun a=>ac.contains a)))))&&(((((((chkTr (unpackSw 0x44f1432c95d575b8e130f00318949561b7a1) mI me ad cp)&&(cp.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x8b82350521769139d0ca54a6d00484c864e11758b00748760d14c5cc752) ku mI ai cp))&&(cp.all (fun a=>ad.contains a)))&&((((checkNodeS ko qw qx jo nB 2144 10 fA)&&(aH.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x3117a318b61d49700544f8e12c975b5d5143) 30534647808 tv ap dN))&&(dN.all (fun a=>ap.contains a))))&&((((checkNodeS lz 8861532160 ty ke 32 32 8 fB)&&(checkNodeS ko qw qx jo 32 33 10 ch))&&(chkTr (unpackSw li) ku jA ad a3))&&(checkNodeS ko qw qx jo 32 32 10 dO)))&&((((aI.all (fun a=>ad.contains a))&&(chkTr (unpackSw mQ) nm my ae cg))&&(chkTr (unpackSw 0x8d189084e7d278f80d15010e0d205100d08f45d41c3da35e31b3992d72962541d81952135d6594) rF nm ag bL))&&(bL.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x3d841e30c3863640d314c11900708705f59c48a50a4e260b68b6631891e17a1) m1 rF an cq)&&(cq.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x5de15e76441059c11672228a8845620dc49901961f4da05a66051b09b6a1) qy m1 an dP))&&(dP.all (fun a=>an.contains a)))&&((((checkNodeS tE 8861665024 56585455616 jo nB A0 10 fC)&&(chkTr (unpackSw mR) ko tE ah dQ))&&(dQ.all (fun a=>an.contains a)))&&(aZ.all (fun a=>ah.contains a))))&&((((checkNodeS pS 2490408 8957955 ke 32 32 7 fD)&&(chkTr (unpackSw 0x4e351f5625a44a05e17cb80784a88c7888c91c52012442861822c335138d41231204108610100665d69971e61e) nn pS ae dR))&&(dR.all (fun a=>ac.contains a)))&&(checkNodeS kB oS oT kf 32 32 8 fE)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yH:X qt aD 11:=O (G (G (G lT))) (E (Z (G (I (H lS))) sU) (E (Z (H (G (G lT))) wu) (E (Z (G (I (H lS))) CH) (E (Z (H (G (G lT))) wv) (E CI (E CJ J)))))) (by decide +kernel)
lemma L3:T js aD 14 [oH,lH,kG,mf,kd,jL,j9,jV,jG,jO]:=killP (F (G (G lT))) yH
lemma CT:T jA aF 9 []:=N (I (G (G lT))) (E xZ J) (by decide +kernel)
lemma CK:X 46182170667 aB 8:=U _ (G (H (G lT))) (Z (F (G (F lS))) vm)
lemma CR:T jA aB 9 lE:=N (H (H (G lT))) (E CK J) (by decide +kernel)
lemma yI:X mm aH 7:=U _ (F (H (G lT))) (Z (G (G (F lQ))) vb)
lemma yJ:X qu ay 7:=U _ (I (H (G lT))) (Z (G (F (G lT))) yI)
lemma CP:T jA ay 9 mH:=N (H (F (G lT))) (E yJ J) (by decide +kernel)
lemma yK:X lx ah 4:=O (F (F (G lT))) J (by decide +kernel)
lemma yL:X pc ad 4:=U _ (I (F (G lT))) (Z (G (I (G lT))) yK)
lemma yM:X q6 an 4:=U _ (H (I (G lT))) (Z (F (I (G lT))) yL)
lemma CL:X 35987128353 af 4:=U _ (I (I (G lT))) (Z (I (G (I lP))) ri)
lemma yN:X ql af 4:=U _ (G (G (H lT))) (Z (F (H (G lP))) sO)
lemma CM:X 698613801 af 6:=U _ (H (G (H lT))) (Z (F (G (H lT))) yG)
lemma yO:X qv aD 8:=O (I (G (H lT))) (E (Z (G (I (H lS))) yM) (E (Z (H (G (G lT))) CL) (E (Z (H (G (G lT))) yN) (E (Z (H (G (G lT))) xX) (E (Z (H (G (G lT))) CM) J))))) (by decide +kernel)
lemma yP:X nZ aq 8:=U _ (G (H (H lT))) (Z (H (H (H lT))) yO)
lemma CN:T jA aq 9 ld:=N (F (H (H lT))) (E yP J) (by decide +kernel)
lemma rf:X nJ INP_ALL 5:=U _ (I (H (H lT))) (Y 3149 wh)
lemma rZ:X nS INP_ALL 5:=U _ (G (F (H lT))) (Y 3598 rf)
lemma r3:X nW INP_ALL 5:=U _ (H (F (H lT))) (Y 3598 rf)
lemma ww:X 35442266112 ac 4:=U _ (F (F (H lT))) (Z (I (G (I lP))) ri)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CO:T jA ac 9 oe:=N (I (F (H lT))) (E sX (E (Y 4087 rZ) (E (Y 4087 r3) (E u3 (E sT (E un (E ww J))))))) (by decide +kernel)
lemma CQ:T jA ac 9 ld:=B jL (I (H (I lP))) CN CO
lemma CS:T jA ac 9 mH:=B jB (I (I (F lQ))) CP (rootFree_reqMono (G (I (H lT))) CQ)
lemma CU:T jA ac 9 lE:=B jG (F (F (I lS))) CR (rootFree_reqMono (H (I (H lT))) CS)
lemma CV:T jA ac 9 []:=B j9 (F (I (F lQ))) CT CU
lemma ur:X jA ac 9:=subRefuteFrom_of_rootFree CV
lemma yQ:X me an 9:=U _ (F (I (H lT))) (Z (I (I (H lT))) ur)
lemma yR:X mI ad 9:=U _ (G (G (F lT))) (Z (H (G (F lT))) yQ)
lemma wx:X ku ai 9:=U _ (F (G (F lT))) (Z (I (G (F lT))) yR)
lemma wy:X ko ai 10:=O (G (H (F lT))) (E wx (E wm J)) (by decide +kernel)
lemma Dn:T ko aH 10 []:=rootFree_of_subRefuteFrom _ (Z (H (H (F lT))) wy)
lemma CW:X 30534647808 ap 7:=U _ (F (H (F lT))) (Z (I (H (F lT))) ym)
lemma CX:X lz ap 8:=O (G (F (F lT))) (E CW J) (by decide +kernel)
lemma Dl:T ko ap 10 rn:=N (H (F (F lT))) (E CX J) (by decide +kernel)
lemma wz:X ku ad 9:=U _ (F (F (F lT))) (Z (I (I (H lT))) ur)
lemma Dj:T ko aI 10 og:=N (I (F (F lT))) (E (Z (G (I (F lT))) wz) J) (by decide +kernel)
lemma sq:X nm ae 8:=U _ (H (I (F lT))) (Z (H (F (F lS))) vn)
lemma wB:X rF ag 8:=U _ (F (I (F lT))) (Z (I (I (F lT))) sq)
lemma wC:X m1 an 8:=U _ (G (G (I lT))) (Z (H (G (I lT))) wB)
lemma wD:X qy an 8:=U _ (F (G (I lT))) (Z (I (G (I lT))) wC)
lemma yS:X tE an 10:=O (G (H (I lT))) (E wD (E wC J)) (by decide +kernel)
lemma yT:X ko ah 10:=U _ (H (H (I lT))) (Z (F (H (I lT))) yS)
lemma Dh:T ko aZ 10 pt:=rootFree_of_subRefuteFrom _ (Z (I (H (I lT))) yT)
lemma yU:X pS ac 7:=O (G (F (I lT))) (E sX J) (by decide +kernel)
lemma wE:X nn ae 7:=U _ (H (F (I lT))) (Z (F (F (I lT))) yU)
lemma C5:T kB ae 8 []:=N (I (F (I lT))) (E wE J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:((((((((((chkTr (unpackSw 0x968172146933988452426c13c60417dd4d31da65935e29d71f4240067a449819e60d3122d2) lz nP aj a7)&&(checkNodeS kB oS oT kf 32 31 8 ch))&&(chkTr (unpackSw 0x64e1ce04e4957a160f19b00930368320f7112911117522d21526d02500d0) q8 oC INP_ALL b6))&&(checkNodeS rG 18087940 101187587 m3 0 0 4 []))&&((((chkTr (unpackSw 0x1018430a49662279c0511c534b4d76637dd08f20f6a10ca25010b2911522d2764) 30072225792 rG INP_ALL dS)&&(checkNodeS oU 1196032 55847223296 pA 0 0 3 []))&&(chkTr (unpackSw 0x3a24604233613e431f8247e269c75a65c5165d44d620a2c81ca084142044) 27924209664 oU INP_ALL c9))&&(checkNodeS nn 10740580352 21479661568 ke nz 141408 6 fF)))&&((((chkTr (unpackSw 0x40e81b8de89a7dd85c799594288102) 6543138816 oI ag aK)&&(chkTr (unpackSw 0x41035081b8de89c7dd85a79971a65c5964d628a1ca104044) qz oI ag aK))&&(checkNodeS kB oS oT kf k8 2443358648610 8 fG))&&(chkTr (unpackSw 0x5625204a15a34df5e469a61a81f7a020818838e30e082002) qm n2 INP_ALL dT)))&&((((checkNodeS kB oS oT kf nz 133346 8 fH)&&(chkTr (unpackSw 0x4d052259c48a5c47cf89b7898c31d121b25c29d19d2c541a31a44205a09b0dc11901d15d71e) 15270993920 nn INP_ALL da))&&(checkNodeS kB oS oT kf mC 562702498 8 fI))&&(INP_ALL.all (fun a=>a==kG||ac.contains a))))&&(((((((lG.all (fun r=>[kG,lH,mf,kd].contains r))&&(INP_ALL.all (fun a=>a==lH||ag.contains a)))&&(INP_ALL.all (fun a=>a==mf||aj.contains a)))&&(INP_ALL.all (fun a=>a==kd||ae.contains a)))&&((((chkTr (unpackSw 0x4ce50f55059148d5d2) np l8 INP_ALL bW)&&(chkTr (unpackSw jR) tF nn INP_ALL da))&&(chkTr (unpackSw 0x7dd88579180584b8d735a40231a39d3c84541dc28419c2042d66597016827531031554d3595) 28353603200 tF INP_ALL fJ))&&(chkTr (unpackSw 0x5625a35e449f4e05216e272376461f6606a10e212316401f0600a1) 60129775104 nJ INP_ALL bY)))&&((((chkTr (unpackSw 0x38944b40c3483ca3078e368974c70b6486ca6075d72cb145) 55848209664 oU INP_ALL c9)&&(chkTr (unpackSw 0xd18d04e1ce08f20f0d02501112911522d2) rH rG INP_ALL dS))&&(chkTr (unpackSw 0x69e7195065c35814854c254439240d20c28782489f) qb rH INP_ALL dU))&&(chkTr (unpackSw 0x6ca74c68964860770b) se qb INP_ALL db)))&&((((chkTr (unpackSw 0x35804c1de4d26467e445614a2dc5d07448e241710b29d3d631300719939508921b) qc se INP_ALL cr)&&(chkTr (unpackSw 0x45d5dc1592db8da59010d28f88e0d325585418378234f4d504365b1c97c9221) rI qc INP_ALL bq))&&(chkTr (unpackSw 0x38944b40c3483c730a8098cc88b7c884a78768974b70c6486c760a5d75531450c1) oV rI INP_ALL dV))&&(chkTr (unpackSw pT) tG oU INP_ALL c9))))&&(((((((chkTr (unpackSw 0x4c864848b7a361719d00531150968959d70b5cc74c54a6ca) 22548665664 tG INP_ALL fK)&&(checkNodeS mJ 1328384 22552842304 ke nz 141473 6 fL))&&(chkTr (unpackSw mQ) 55848422656 mJ ae aV))&&(aV.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw mQ) 55834791168 oV INP_ALL dc)&&(chkTr (unpackSw oq) tH nn INP_ALL da))&&(chkTr (unpackSw nL) pS tH INP_ALL a3))&&(chkTr (unpackSw 0x180540960d51171531931d42152562972d831e35a39c3db41d4594994da51b55c59d5de61e69c7a4822) A7 pS INP_ALL fM)))&&((((chkTr (unpackSw 0x6a176471f6226636e05934964d640d3103500a116412202005f0e32212e42a01a31e225f) 64440483840 A7 INP_ALL fN)&&(chkTr (unpackSw 0x79c7dd85981a89b8de00404508518a1cb20b4964d751765b69d310351391) qA nh INP_ALL fO))&&(chkTr (unpackSw 0x58c5cb50754a4894c88a481f71275168d6d060f64e11115208f0d000d04e41238d) oW qA INP_ALL dW))&&(checkNodeS qB 8593229568 55847258112 jz k8 2372492204322 8 fP)))&&((((chkTr (unpackSw mR) mK qB ag cs)&&(cs.all (fun a=>ae.contains a)))&&(checkNodeS jA lC lD jq 32 32 8 fQ))&&(chkTr (unpackSw 0x4a05a35e45624df52161a30e002188) lx lx ae b8))))&&(((((((chkTr (unpackSw 0x8243921c22851812062442c36427056016836c4746086518) oX lc ae aY)&&(checkNodeS jA lC lD jq nz 137442 8 fR))&&(checkNodeS jA lC lD jq nz 137314 8 fS))&&(chkTr (unpackSw 0x4c25055445834815c68231c22032442851812c63423853c440330144669d) qC ni af bA))&&((((chkTr (unpackSw 0x1068a428c41259871e) 45097156650 qC af ct)&&(ct.all (fun a=>af.contains a)))&&(chkTr (unpackSw tI) qh mx af aT))&&(checkNodeS jA lC lD jq mC 596523105 8 fT)))&&((((chkTr (unpackSw 0x54b5a35d14a34dd5056c872074e6206822a22d01a22044243243860e211f1640230600a38a1) tJ qc INP_ALL bq)&&(chkTr (unpackSw 0x89f40d1d42931972152562d86547176136956d67580541130170950d6158) 11814088704 tJ INP_ALL fU))&&(checkNodeS jA lC lD jq nz 145570 8 fV))&&(INP_ALL.all (fun a=>a==63||af.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wF:X lz aj 8:=U _ (G (G (G lU))) (Z (I (F (I lP))) ui)
lemma C3:T kB aj 8 ro:=N (H (G (G lU))) (E wF J) (by decide +kernel)
lemma CY:X q8 INP_ALL 3:=U _ (F (G (G lU))) (Y 248 sR)
lemma yV:X rG INP_ALL 4:=O (I (G (G lU))) J (by decide +kernel)
lemma r4:X 30072225792 INP_ALL 4:=U _ (G (H (G lU))) (Y 473 yV)
lemma ut:X oU INP_ALL 3:=O (H (H (G lU))) J (by decide +kernel)
lemma wG:X 27924209664 INP_ALL 3:=U _ (F (H (G lU))) (Y 3372 ut)
lemma p3:X nn INP_ALL 6:=O (I (H (G lU))) (E rW (E r4 (E wG J))) (by decide +kernel)
lemma yW:X 6543138816 ag 4:=U _ (G (F (G lU))) (Z (F (G (H lP))) u4)
lemma yX:X qz ag 4:=U _ (H (F (G lU))) (Z (F (G (H lP))) u4)
lemma C1:T kB ag 8 oh:=N (F (F (G lU))) (E (Y 4091 rY) (E (Y 4091 CY) (E sn (E (Y 4091 p3) (E yW (E yX (E u4 J))))))) (by decide +kernel)
lemma vr:X qm INP_ALL 5:=U _ (I (F (G lU))) (Y 1848 rj)
lemma CZ:T kB ac 8 mX:=N (G (I (G lU))) (E (Y 4087 vr) (E sS (E sl J))) (by decide +kernel)
lemma uu:X 15270993920 INP_ALL 6:=U _ (H (I (G lU))) (Y 1964 p3)
lemma C0:T kB INP_ALL 8 lG:=N (F (I (G lU))) (E rj (E rW (E vr (E rY (E uu J))))) (by decide +kernel)
lemma C2:T kB INP_ALL 8 mX:=B kG (I (I (G lU))) CZ (rootFree_reqMono (G (G (H lU))) C0)
lemma C4:T kB INP_ALL 8 oh:=B lH (H (G (H lU))) C1 C2
lemma C6:T kB INP_ALL 8 ro:=B mf (F (G (H lU))) C3 C4
lemma C7:T kB INP_ALL 8 []:=B kd (I (G (H lU))) C5 C6
lemma r6:X kB INP_ALL 8:=subRefuteFrom_of_rootFree C7
lemma qX:X np INP_ALL 5:=U _ (G (H (H lU))) (Y 1450 p6)
lemma rq:X tF INP_ALL 6:=U _ (H (H (H lU))) (Y 1964 p3)
lemma wL:X 28353603200 INP_ALL 6:=U _ (F (H (H lU))) (Y 998 rq)
lemma su:X 60129775104 INP_ALL 5:=U _ (I (H (H lU))) (Y 3598 rf)
lemma yZ:X 55848209664 INP_ALL 3:=U _ (G (F (H lU))) (Y 3372 ut)
lemma wH:X rH INP_ALL 4:=U _ (H (F (H lU))) (Y 473 yV)
lemma vs:X qb INP_ALL 4:=U _ (F (F (H lU))) (Y 476 wH)
lemma sr:X se INP_ALL 4:=U _ (I (F (H lU))) (Y 3221 vs)
lemma vt:X qc INP_ALL 4:=U _ (G (I (H lU))) (Y 3207 sr)
lemma wI:X rI INP_ALL 4:=U _ (H (I (H lU))) (Y 3610 vt)
lemma rg:X oV INP_ALL 4:=U _ (F (I (H lU))) (Y 2844 wI)
lemma vu:X tG INP_ALL 3:=U _ (I (I (H lU))) (Y 3372 ut)
lemma yY:X 22548665664 INP_ALL 3:=U _ (G (G (F lU))) (Y 1388 vu)
lemma ss:X mJ ae 6:=O (H (G (F lU))) (E (Y 4063 rg) (E (Y 4063 vu) (E (Y 4063 yY) J))) (by decide +kernel)
lemma wJ:X 55848422656 ae 6:=U _ (F (G (F lU))) (Z (I (G (F lU))) ss)
lemma r5:X 55834791168 INP_ALL 4:=U _ (G (H (F lU))) (Y 1386 rg)
lemma uv:X tH INP_ALL 6:=U _ (H (H (F lU))) (Y 1964 p3)
lemma uw:X pS INP_ALL 6:=U _ (F (H (F lU))) (Y 2789 uv)
lemma vv:X A7 INP_ALL 6:=U _ (I (H (F lU))) (Y 2765 uw)
lemma sv:X 64440483840 INP_ALL 6:=U _ (G (F (F lU))) (Y 2524 vv)
lemma sZ:X qA INP_ALL 5:=U _ (H (F (F lU))) (Y 760 yh)
lemma sw:X oW INP_ALL 5:=U _ (F (F (F lU))) (Y 1656 sZ)
lemma wK:X qB ae 8:=O (I (F (F lU))) (E (Y 4063 su) (E (Y 4063 yZ) (E wJ (E (Y 4063 r5) (E sp (E (Y 4063 sv) (E (Y 4063 sw) J))))))) (by decide +kernel)
lemma vx:X mK ag 8:=U _ (G (I (F lU))) (Z (H (I (F lU))) wK)
lemma De:T jA ac 8 []:=N (F (I (F lU))) (E yU J) (by decide +kernel)
lemma y0:X lx ae 4:=U _ (I (I (F lU))) (Z (F (H (H lR))) sT)
lemma y1:X oX ae 6:=U _ (G (G (I lU))) (Z (I (F (G lK))) rl)
lemma Dc:T jA ae 8 oE:=N (H (G (I lU))) (E (Y 4063 rZ) (E y0 (E y1 J))) (by decide +kernel)
lemma Da:T jA ag 8 mS:=N (F (G (I lU))) (E (Y 4091 rZ) (E (Y 4091 uv) (E vd J))) (by decide +kernel)
lemma ux:X qC af 4:=U _ (I (G (I lU))) (Z (G (H (H lR))) sS)
lemma vw:X 45097156650 af 4:=U _ (G (H (I lU))) (Z (H (H (I lU))) ux)
lemma y2:X qh af 4:=U _ (F (H (I lU))) (Z (F (H (G lP))) sO)
lemma C8:T jA af 8 nq:=N (I (H (I lU))) (E (Y 4094 uv) (E (Y 4094 uw) (E vw (E yN (E y2 J))))) (by decide +kernel)
lemma rr:X tJ INP_ALL 4:=U _ (G (F (I lU))) (Y 3610 vt)
lemma sx:X 11814088704 INP_ALL 4:=U _ (H (F (I lU))) (Y 1702 rr)
lemma C9:T jA INP_ALL 8 pU:=N (F (F (I lU))) (E r3 (E rZ (E sx J))) (by decide +kernel)
lemma Db:T jA INP_ALL 8 nq:=B 63 (I (F (I lU))) C8 C9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:((((((((((mS.all (fun r=>[kd,kG].contains r))&&(chkTr (unpackSw li) ku jA INP_ALL fW))&&(checkNodeS ko qw qx jo mn 9436254233319713 10 fX))&&(ag.all (fun a=>a==j9||aZ.contains a)))&&((((ag.all (fun a=>a==jV||aI.contains a))&&(ag.all (fun a=>a==jG||ap.contains a)))&&(ag.all (fun a=>a==jO||aH.contains a)))&&(chkTr (unpackSw 0x4db5035435a14895cf7d980184989f7878cd1dc2042432841832d035e3863c640d30605d0850c169d6dd719) 51266715695 ko an cu)))&&((((cu.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x7947d38568178958d800208518820b61a69d30e391) l7 nO INP_ALL dA))&&(chkTr (unpackSw 0x3cf5550c36db24986134f4d504365b1c97e1) qZ q6 an dX))&&(dX.all (fun a=>an.contains a))))&&((((chkTr (unpackSw 0x74c70b6ca607648689) 199728 o9 an bd)&&(checkNodeS 216372 148788 67584 16383 32 32 5 fY))&&(chkTr (unpackSw 0x59349889f7a41ce20f25028d1922d135a39b3dc41931e45d05a09b0dc11d01915e71961e) ot oN ac bf))&&(chkTr (unpackSw 0x2442852c61811c22033c4405446301342383) 408944664 ot ac bM)))&&(((((((bM.all (fun a=>ac.contains a))&&(checkNodeS ou A8 717856770 kf nz 145507 8 fZ))&&(chkTr (unpackSw 0x4df50155358d4995c780285f88e79a8c81da20425929019c2d93853cd31d45d0c101b15b61e) le ou ax cv))&&(cv.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x3d63953180064927a461e18c417354) le le an cw)&&(cw.all (fun a=>ax.contains a)))&&(checkNodeS j5 pg mL jo lI 8534307 9 f0))&&(checkNodeS tK 10740826880 5369233600 ke 32 32 7 f1)))&&((((chkTr (unpackSw 0x4c17d365f1c705934d48679862418c01e3125058176a320b09d3915a489e70628c1184125c48d67622ca15c45055c844) nr tK ax dY)&&(dY.all (fun a=>ah.contains a)))&&(checkNodeS j5 pg mL jo nB 2144 9 f2))&&(chkTr (unpackSw 0x3541da4561442dc5d074a8e241729d31319939521b) 443023386 se INP_ALL cr)))&&((((checkNodeS ns v3 22552875008 ke 32 32 5 f3)&&(chkTr (unpackSw 0x4c35055465824845c17cf81185288e7908cd1c52022412831862c435b39d3de41a31c45905a09b0dc11d01915e) A9 ns af cx))&&(cx.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x7586547166136d76954108d87d48977938568151042d81d4296193257215) 15441978 A9 af b3))))&&(((((((b3.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x39240d7d48188d58937978564c25065c358148554408610169e71920c287) m0 ly af cy))&&(cy.all (fun a=>ac.contains a)))&&(checkNodeS ou A8 717856770 kf lI 8530147 8 f4))&&((((chkTr (unpackSw 0x68174d65f6c771314f0610c91158ce8488943cc418296) le ou ad dZ)&&(dZ.all (fun a=>af.contains a)))&&(checkNodeS oY 8610120448 5570035776 ke 32 33 6 f5))&&(chkTr (unpackSw jS) rJ oY ac bN)))&&((((bN.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x2442852c61811c2203) Ba rJ ac cz))&&(cz.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x40d89f4c25035c6581485544719287) Bb Ba af bX)))&&((((bX.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0xca14c10b007089048) rK Bb ak bO))&&(bO.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x71375960d6c765f6812952c118f2491e120341844d3c13643861160c30628948df8615d3555) nr rK ad bO))))&&(((((((bO.all (fun a=>ak.contains a))&&(checkNodeS j5 pg mL jo nB 2208 9 f6))&&(chkTr (unpackSw 0x4d65535937dc81b85989a79d8de1ca2472873503cd40d0440c11016596dd) q9 lz ac cA))&&(cA.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw 0x3543954584133173d689f4c25035c6581485544101719287) nR q9 af cB)&&(cB.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8e114374964868c60770b6ca5cf4ce51248d591550) nt nR af cC))&&(cC.all (fun a=>af.contains a))))&&((((checkNodeS tL 2147615792 51552790658 0x3ffffffffffff 32 32 8 f7)&&(chkTr (unpackSw 0x4df5205615a34a25e47e281f1c720724734d38d3cd0410810c16596996d9) 52626398321 tL af d0))&&(d0.all (fun a=>af.contains a)))&&(checkNodeS j5 pg mL jo 32 32 9 f8)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Dd:T jA INP_ALL 8 mS:=B lH (H (G (H lU))) Da Db
lemma Df:T jA INP_ALL 8 oE:=B kd (I (G (H lU))) Dc (rootFree_reqMono (G (G (G lV))) Dd)
lemma Dg:T jA INP_ALL 8 []:=B kG (I (I (G lU))) De Df
lemma uy:X jA INP_ALL 8:=subRefuteFrom_of_rootFree Dg
lemma rs:X ku INP_ALL 8:=U _ (H (G (G lV))) (Y 2797 uy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Di:T ko ag 10 oi:=N (F (G (G lV))) (E (Y 4091 r6) (E (Y 4091 rY) (E uq (E yW (E yX (E (Y 4091 qX) (E (Y 4091 wL) (E vx (E (Y 4091 rs) J))))))))) (by decide +kernel)
lemma Dk:T ko ag 10 pt:=B j9 (I (G (G lV))) Dh Di
lemma Dm:T ko ag 10 og:=B jV (G (H (G lV))) Dj Dk
lemma Do:T ko ag 10 rn:=B jG (H (H (G lV))) Dl Dm
lemma Dp:T ko ag 10 []:=B jO (F (H (G lV))) Dn Do
lemma y3:X ko ag 10:=subRefuteFrom_of_rootFree Dp
lemma E2:X 51266715695 an 10:=U _ (I (H (G lV))) (Z (G (F (G lV))) y3)
lemma wP:X l7 INP_ALL 5:=U _ (H (F (G lV))) (Y 2467 vh)
lemma Ds:X qZ an 4:=U _ (F (F (G lV))) (Z (I (F (G lV))) yM)
lemma Dq:X 199728 an 4:=U _ (G (I (G lV))) (Z (G (I (H lR))) sU)
lemma Dt:X 216372 an 5:=O (H (I (G lV))) (E Dq J) (by decide +kernel)
lemma wM:X ot ac 4:=U _ (F (I (G lV))) (Z (G (F (F lR))) sj)
lemma Dr:X 408944664 ac 4:=U _ (I (I (G lV))) (Z (G (G (H lV))) wM)
lemma wN:X ou ac 8:=O (H (G (H lV))) (E Dr (E wc (E sj J))) (by decide +kernel)
lemma wO:X le ax 8:=U _ (F (G (H lV))) (Z (I (G (H lV))) wN)
lemma Du:X le an 8:=U _ (G (H (H lV))) (Z (H (H (H lV))) wO)
lemma DQ:T j5 an 9 []:=N (F (H (H lV))) (E (Y 2047 wP) (E Ds (E Dt (E Du J)))) (by decide +kernel)
lemma Dv:X tK ah 7:=O (I (H (H lV))) (E yr J) (by decide +kernel)
lemma Dw:X nr ax 7:=U _ (G (F (H lV))) (Z (H (F (H lV))) Dv)
lemma DO:T j5 ax 9 jK:=N (F (F (H lV))) (E wO (E Dw J)) (by decide +kernel)
lemma Dy:X 443023386 INP_ALL 4:=U _ (I (F (H lV))) (Y 3207 sr)
lemma wQ:X ns ac 5:=O (G (I (H lV))) (E sV J) (by decide +kernel)
lemma Dx:X A9 af 5:=U _ (H (I (H lV))) (Z (F (I (H lV))) wQ)
lemma wR:X 15441978 af 5:=U _ (I (I (H lV))) (Z (G (G (F lV))) Dx)
lemma y4:X m0 af 7:=U _ (H (G (F lV))) (Z (F (G (F lV))) vo)
lemma y5:X ou af 8:=O (I (G (F lV))) (E (Y 4094 Dy) (E (Y 4094 vs) (E wR (E y4 J)))) (by decide +kernel)
lemma s3:X le ad 8:=U _ (G (H (F lV))) (Z (H (H (F lV))) y5)
lemma wS:X oY ac 6:=O (F (H (F lV))) (E yx J) (by decide +kernel)
lemma wT:X rJ ac 6:=U _ (I (H (F lV))) (Z (G (F (F lV))) wS)
lemma y6:X Ba ac 6:=U _ (H (F (F lV))) (Z (F (F (F lV))) wT)
lemma wU:X Bb af 6:=U _ (I (F (F lV))) (Z (G (I (F lV))) y6)
lemma wV:X rK ak 6:=U _ (H (I (F lV))) (Z (F (I (F lV))) wU)
lemma y7:X nr ad 6:=U _ (I (I (F lV))) (Z (G (G (I lV))) wV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DM:T j5 ad 9 jQ:=N (H (G (I lV))) (E s3 (E y7 J)) (by decide +kernel)
lemma vy:X q9 ac 7:=U _ (F (G (I lV))) (Z (I (G (I lV))) sl)
lemma vz:X nR af 7:=U _ (G (H (I lV))) (Z (H (H (I lV))) vy)
lemma s4:X nt af 7:=U _ (F (H (I lV))) (Z (I (H (I lV))) vz)
lemma wW:X tL af 8:=O (G (F (I lV))) (E s4 J) (by decide +kernel)
lemma y8:X 52626398321 af 8:=U _ (H (F (I lV))) (Z (F (F (I lV))) wW)
lemma DK:T j5 af 9 jD:=N (I (F (I lV))) (E y8 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:((((((((((chkTr (unpackSw pV) le le ai cw)&&(checkNodeS j5 pg mL jo 32 32 9 f9))&&(chkTr (unpackSw 0x4c950a54758848b5cc7cf81084d88e7918d21d020d25128f18e2d23513913d140d0430840c110165b69c6d9719) 27924211328 mJ ag aV))&&(chkTr (unpackSw 0x4d55165577cf81085188e78d8d21d021124e28f18d2d23513913d10430840c565b69c6dd) 11814089408 mJ ag aV))&&((((checkNodeS mh 10739779072 18258440384 kf nB nB 7 ga)&&(checkNodeS mh 10739779072 18258440384 kf 0 0 7 []))&&(chkTr (unpackSw lw) le mh INP_ALL gb))&&(checkNodeS j5 pg mL jo 32 33 9 gc)))&&((((chkTr (unpackSw 0x417df1c734d4d3659) 203889 se INP_ALL cr)&&(chkTr (unpackSw tM) tN mJ ae aV))&&(chkTr (unpackSw pP) 39738149221 tN ae d1))&&(d1.all (fun a=>ae.contains a))))&&((((checkNodeS j5 pg mL jo lv 0x9628a2923925 9 ge)&&(checkNodeS mM 10740565760 ts ke 32 32 6 gf))&&(chkTr (unpackSw 0x5875cb50a5494884cc2882c788d8d181084f78e7d270e74d68f6d061265111214e0900cf01104d) ra mM INP_ALL gg))&&(chkTr (unpackSw 0x190530990c711f14d19c1d621c2a22d031e35839e42449d4d751f5625a35e461a66369d6e27207647a0823) Bc ra INP_ALL gh)))&&(((((((chkTr (unpackSw 0x1040100ca09c05616241630e3c839a3544607226206cc69e6587648887948478207d38d428a1962161d72d7498514) tO Bc INP_ALL gi)&&(chkTr (unpackSw 0x410847d37948978d88168551c720a3543134174583953d64d351665969c) nr tO INP_ALL gj))&&(checkNodeS j5 pg mL jo lI 8792292 9 gk))&&(kE.all (fun r=>[kd,63,lH,jL,jV,jO,jB].contains r)))&&((((kn.all (fun r=>[lH,63,jL,jV,jO,jB].contains r))&&(INP_ALL.all (fun a=>a==jO||ai.contains a)))&&(jT.all (fun r=>[jO,63,jL,jV,jB].contains r)))&&(INP_ALL.all (fun a=>a==jV||ad.contains a))))&&((((jD.all (fun r=>pu.contains r))&&(INP_ALL.all (fun a=>a==jL||ax.contains a)))&&(INP_ALL.all (fun a=>a==jB||an.contains a)))&&(checkNodeS 15175737 2490424 12685313 js 32 32 8 ds)))&&((((checkNodeS kv ph pj jz 32 32 9 gl)&&(chkTr (unpackSw 0x50a49c5904e25c46c468c61e7126647468087a488e8c218c28f2c33c4383306406342441106) 174720 m9 ao aK))&&(chkTr (unpackSw 0x38a46241c35630480c89e7d878668b6576055095cc58b4c954a483208182082) oW md ao cl))&&(chkTr (unpackSw 0x4c00810b14708a0c97d278e8918cd81084f1c718c34d3124d849851665e61e69c) 216320 qC ak ct))))&&(((((((chkTr (unpackSw 0x2c71c728945935e41b31a39d3dc75a6598df7df8a11410411035d34d3595) pk 216320 ak cD)&&(cD.all (fun a=>ak.contains a)))&&(checkNodeS nE 285230336 67178560 m3 32 33 6 gm))&&(aA.all (fun a=>ak.contains a)))&&((((chkTr (unpackSw 0x65f6a16207647226e334d4100411041c728a4d3596) lc nE aE bP)&&(bP.all (fun a=>aA.contains a)))&&(checkNodeS nu 10737566464 38654748800 js nz 137315 8 gn))&&(aE.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x35e3d838632440c7d98538018876d46827082d81d42562041932960d5115557) nD nu aB cE)&&(cE.all (fun a=>aE.contains a)))&&(checkNodeS kv ph pj jz 32 32 9 cF))&&(chkTr (unpackSw 0x4565d014475c2ca8e2417313354395) mm mm ay a8)))&&((((checkNodeS kv ph pj jz 32 33 9 dd)&&(checkNodeS m0 A8 683769856 js 32 32 8 dd))&&(chkTr (unpackSw 0x5915d050f55248d4ce2ca8e275c144) m0 m0 aG d2))&&(d2.all (fun a=>aH.contains a)))))&&(((((((checkNodeS kv ph pj jz 32 32 9 gp)&&(chkTr (unpackSw 0x170540960d511315818b20a31139061d69c7a3822) xV m4 ac aO))&&(chkTr (unpackSw 0x5536c770b74c60a6486893cd0c185f) pa nJ INP_ALL bY))&&(checkNodeS kv ph pj jz jB 38160976036 9 gq))&&((((ll.all (fun r=>[jO,jL,jG,jB].contains r))&&(jw.all (fun r=>[jB,jL,jG].contains r)))&&(mN.all (fun r=>[jG,jL].contains r)))&&(chkTr (unpackSw 0x4cd5015535874995df7cf80384188979b8c31d220625b28c19e2c33823cd41231a44205a0840d911b01c15c6de719) jv kv ax cG)))&&((((cG.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x19748b0057a361d3111d42152562d8) jv jv ai d3))&&(d3.all (fun a=>ax.contains a)))&&(checkNodeS kv ph pj jz 32 32 9 gr)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma y9:X le ai 8:=U _ (G (G (G lW))) (Z (H (H (H lV))) wO)
lemma DI:T j5 ai 9 mg:=N (H (G (G lW))) (E y9 J) (by decide +kernel)
lemma zd:X 27924211328 ag 6:=U _ (F (G (G lW))) (Z (I (G (F lU))) ss)
lemma ze:X 11814089408 ag 6:=U _ (I (G (G lW))) (Z (I (G (F lU))) ss)
lemma Dz:T mh ag 7 []:=N (G (H (G lW))) (E zd (E ze J)) (by decide +kernel)
lemma DA:T mh INP_ALL 7 oZ:=N (H (H (G lW))) J (by decide +kernel)
lemma DB:T mh INP_ALL 7 []:=B lH (H (G (H lU))) Dz DA
lemma q1:X mh INP_ALL 7:=subRefuteFrom_of_rootFree DB
lemma s5:X le INP_ALL 7:=U _ (F (H (G lW))) (Y 1774 q1)
lemma DG:T j5 ag 9 jT:=N (I (H (G lW))) (E (Y 4091 s5) J) (by decide +kernel)
lemma zg:X 203889 INP_ALL 4:=U _ (G (F (G lW))) (Y 3207 sr)
lemma zf:X tN ae 6:=U _ (H (F (G lW))) (Z (I (G (F lU))) ss)
lemma DC:X 39738149221 ae 6:=U _ (F (F (G lW))) (Z (I (F (G lW))) zf)
lemma DE:T j5 ae 9 kn:=N (G (I (G lW))) (E (Y 4063 yZ) (E (Y 4063 r5) (E (Y 4063 wP) (E (Y 4063 zg) (E DC (E wJ (E zf (E (Y 4063 ut) J)))))))) (by decide +kernel)
lemma s6:X mM INP_ALL 6:=O (H (I (G lW))) (E p6 J) (by decide +kernel)
lemma wX:X ra INP_ALL 6:=U _ (F (I (G lW))) (Y 1962 s6)
lemma DD:X Bc INP_ALL 6:=U _ (I (I (G lW))) (Y 2894 wX)
lemma wY:X tO INP_ALL 6:=U _ (G (G (H lW))) (Y 3607 DD)
lemma uz:X nr INP_ALL 6:=U _ (H (G (H lW))) (Y 3747 wY)
lemma DF:T j5 INP_ALL 9 kE:=N (F (G (H lW))) (E zg (E wh (E uz (E s5 J)))) (by decide +kernel)
lemma DH:T j5 INP_ALL 9 kn:=B kd (I (G (H lU))) DE (rootFree_reqMono (I (G (H lW))) DF)
lemma DJ:T j5 INP_ALL 9 jT:=B lH (H (G (H lU))) DG (rootFree_reqMono (G (H (H lW))) DH)
lemma DL:T j5 INP_ALL 9 mg:=B jO (H (H (H lW))) DI (rootFree_reqMono (F (H (H lW))) DJ)
lemma DN:T j5 INP_ALL 9 jD:=B 63 (I (F (I lU))) DK DL
lemma DP:T j5 INP_ALL 9 jQ:=B jV (I (H (H lW))) DM (rootFree_reqMono (G (F (H lW))) DN)
lemma DR:T j5 INP_ALL 9 jK:=B jL (H (F (H lW))) DO DP
lemma DS:T j5 INP_ALL 9 []:=B jB (F (F (H lW))) DQ DR
lemma r8:X j5 INP_ALL 9:=subRefuteFrom_of_rootFree DS
lemma zh:X 15175737 aq 8:=O (I (F (H lW))) (E u7 J) (by decide +kernel)
lemma D4:T kv aq 9 []:=N (G (I (H lW))) (E zh J) (by decide +kernel)
lemma DT:X 174720 ao 4:=U _ (H (I (H lW))) (Z (H (G (I lP))) sQ)
lemma DU:X oW ao 6:=U _ (F (I (H lW))) (Z (G (H (F lK))) yC)
lemma wZ:X 216320 ak 4:=U _ (I (I (H lW))) (Z (H (H (I lU))) ux)
lemma w1:X pk ak 4:=U _ (G (G (F lW))) (Z (H (G (F lW))) wZ)
lemma w2:X nE aA 6:=O (F (G (F lW))) (E (Z (I (G (F lW))) w1) J) (by decide +kernel)
lemma zi:X lc aE 6:=U _ (G (H (F lW))) (Z (H (H (F lW))) w2)
lemma w3:X nu aE 8:=O (F (H (F lW))) (E (Z (I (H (F lW))) DT) (E (Z (I (H (F lW))) DU) (E zi J))) (by decide +kernel)
lemma w4:X nD aB 8:=U _ (G (F (F lW))) (Z (H (F (F lW))) w3)
lemma D2:T kv aB 9 lk:=N (F (F (F lW))) (E w4 J) (by decide +kernel)
lemma zj:X mm ay 7:=U _ (I (F (F lW))) (Z (G (G (F lQ))) vb)
lemma D0:T kv ay 9 mN:=N (G (I (F lW))) (E zj J) (by decide +kernel)
lemma DV:X m0 aH 8:=O (H (I (F lW))) (E yI J) (by decide +kernel)
lemma DW:X m0 aG 8:=U _ (F (I (F lW))) (Z (I (I (F lW))) DV)
lemma DY:T kv aG 9 jw:=N (G (G (I lW))) (E DW J) (by decide +kernel)
lemma DX:X xV ac 4:=U _ (H (G (I lW))) (Z (F (H (G lK))) rk)
lemma zk:X pa INP_ALL 5:=U _ (F (G (I lW))) (Y 3598 rf)
lemma DZ:T kv ac 9 ll:=N (I (G (I lW))) (E sj (E sX (E un (E DX (E v8 (E (Y 4087 zk) J)))))) (by decide +kernel)
lemma D1:T kv ac 9 jw:=B jO (G (I (F lQ))) DY (rootFree_reqMono (G (H (I lW))) DZ)
lemma D3:T kv ac 9 mN:=B jB (I (I (F lQ))) D0 (rootFree_reqMono (H (H (I lW))) D1)
lemma D5:T kv ac 9 lk:=B jG (F (F (I lS))) D2 (rootFree_reqMono (F (H (I lW))) D3)
lemma D6:T kv ac 9 []:=B jL (I (H (I lP))) D4 D5
lemma w5:X kv ac 9:=subRefuteFrom_of_rootFree D6
lemma w6:X jv ax 9:=U _ (I (H (I lW))) (Z (G (F (I lW))) w5)
lemma EH:T jv ax 9 []:=rootFree_of_subRefuteFrom _ w6
lemma w7:X jv ai 9:=U _ (H (F (I lW))) (Z (F (F (I lW))) w6)
lemma EF:T jv ai 9 lk:=rootFree_of_subRefuteFrom _ w7
lemma zl:X kv af 9:=O (I (F (I lW))) (E wv J) (by decide +kernel)
abbrev xh:List St:=(Rq jv n5 gD INP_ALL kp jz tS 0x8a49248e38e18e38e1 9).flatMap (kidsL jv jz tS 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ep:(Rq jv n5 gD INP_ALL kp jz tS 0x8a49248e38e18e38e1 9).all (fun s=>!isGoalW n5 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eo:(xh.take 28).all (Fn jv n5 n6 jz tS 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma En:(xh.drop 28).all (Fn jv n5 n6 jz tS 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:((((((((((chkTr (unpackSw 0x4603c838231a41484c80679e8986c76817132c61c22492031812950c3116555) jv kv ao d4)&&(d4.all (fun a=>af.contains a)))&&(chkTr (unpackSw mP) n4 mb ah cf))&&(checkNodeS jv n5 n6 jz 32 32 9 gt))&&((((chkTr (unpackSw 0x55b51d49959c4de5da6dd69d84f81178d8907d28ce24920b1cc3c3385301404346442046) qD l7 aj aQ)&&(chkTr (unpackSw 0x34838944c40b3073ca04808914c10b0070ca) mb q9 ac cB))&&(chkTr (unpackSw 0x59e5db51d55c4994da28c2c98a48e171b75b10614341244f) n4 mb aj bl))&&(bl.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0xca14c08904800710b) qd mF aj cj)&&(chkTr (unpackSw 0x6db65b2491c93cf34f0c30438617e15554d5) pk qd aj d5))&&(d5.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x9d21e39c81a51901719831679428640488244a8c884e) rE mq aj aU)))&&((((chkTr (unpackSw 0x38944c40b3073483ca08914c10b0070480ca) tP q7 aj bH)&&(chkTr (unpackSw 0x7da89979c81b85d8de40d31028718a71c61c101004593496) 335627520 lB aj d6))&&(d6.all (fun a=>ae.contains a)))&&(chkTr (unpackSw mT) nF q7 aj bH)))&&(((((((chkTr (unpackSw ov) 357912576 pe aj bI)&&(checkNodeS pl 286541056 71372864 ke lv 0x8618e38e38e3 8 gu))&&(chkTr (unpackSw jS) 27269531200 pl aj aV))&&(aV.all (fun a=>aj.contains a)))&&((((checkNodeS jv n5 n6 jz lI 8525986 9 gv)&&(aF.all (fun a=>ah.contains a)))&&(aq.all (fun a=>ax.contains a)))&&(aB.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x2d81d42562151932971580540d6095013117) md oW INP_ALL gw)&&(chkTr (unpackSw 0x5984988a47a41ce20f2502921912cd40d31210600671e61e) nv l8 INP_ALL bW))&&(checkNodeS n7 10740711424 38663659520 js lI 8788065 7 gx))&&(chkTr (unpackSw o0) nu n7 INP_ALL d7)))&&((((chkTr (unpackSw 0x8a17a435a41b31e39d3dc4591c22831862052442c1595498) o1 nu INP_ALL gy)&&(chkTr (unpackSw 0x950d605411389f58128771940d158) 29451091968 o1 INP_ALL de))&&(chkTr (unpackSw 0x51620a82269c084390) 6555200 oD ac bK))&&(chkTr (unpackSw 0x51355329d2de21925b19c1da81f85f69c6d90810c138d3cd) qn l8 INP_ALL bW))))&&(((((((chkTr (unpackSw 0x710b14c0ca048089) 289670208 pd ac bj)&&(checkNodeS mo 286524672 71303232 pA 0 0 5 []))&&(checkNodeS qE 286524672 22619881536 js 32 32 6 gz))&&(chkTr (unpackSw 0x4e250a55059c4905c480884e89a78e8c21da20b25129d19c2c535a39d3dd41b31b4430850c511e01e69c719) 460064448 qE INP_ALL d8))&&((((checkNodeS jv n5 n6 jz lv 0x8a4923924921 9 gA)&&(j1.all (fun r=>[jG,jL,j9,jO].contains r)))&&(ol.all (fun r=>[jO,j9].contains r)))&&(chkTr (unpackSw jR) jv jv ak d9)))&&((((d9.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x89f7a135a41931b39d3dc45e28718971b61b101003593495) 28353496704 lc ae aY))&&(chkTr (unpackSw 0x4e251f5645a14a05e37e482486389f1d020d25228f18e2d135c3993de41b31a45d05d09c0db11a01e15965b69e6d9719) tQ m8 ae a6))&&(chkTr (unpackSw 0x7a13544173153933d64581da29d19b21925c2de0541170130950d6158495) n4 tQ ae df)))&&((((df.all (fun a=>ae.contains a))&&(checkNodeS jv n5 n6 jz mC 545925412 9 gB))&&(checkNodeS qk 2147746816 18258329792 pA 0 0 5 []))&&(checkNodeS jv n5 n6 jz lv 0x9249239228e1 9 gC))))&&(((((((chkTr (unpackSw v4) 29444015808 o1 INP_ALL de)&&(chkTr (unpackSw pW) qF qA INP_ALL dW))&&(chkTr (unpackSw 0x12301f0e00a206116440b3073c838a34944c6da69a861820249208554514) qD p7 INP_ALL bX))&&(chkTr (unpackSw tB) m2 mo INP_ALL ea))&&((((chkTr (unpackSw 0x75b61d3ca44938c34830b4070d61550980540171138e17a3) qe qb INP_ALL db)&&(chkTr (unpackSw 0x4994da20b51d08582369739124b5570c58636dd3d12cb5dd1458e3757451) 323749056 qe INP_ALL dg))&&(chkTr (unpackSw tR) 187433664 qe INP_ALL dg))&&(chkTr (unpackSw 0x5d449475a61a2c818844e30e1420028e07a0) 443025024 qc INP_ALL bq)))&&((((checkNodeS jv n5 n6 jz tS 0x8a49248e38e18e38e1 9 gD)&&(kp.all (fun r=>[kG,oH,mf,kd,jL,j9,jG,jO].contains r)))&&(j6.all (fun r=>[kd,oH,mf,jL,j9,jG,jO].contains r)))&&(INP_ALL.all (fun a=>a==oH||ak.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma w8:X jv ao 9:=U _ (G (G (G lX))) (Z (H (G (G lX))) zl)
lemma ED:T jv ao 9 oj:=rootFree_of_subRefuteFrom _ w8
lemma D7:X n4 ah 8:=U _ (F (G (G lX))) (Z (I (H (F lS))) yv)
lemma zm:X jv ah 9:=O (I (G (G lX))) (E D7 J) (by decide +kernel)
lemma EB:T jv ah 9 mr:=rootFree_of_subRefuteFrom _ zm
lemma D9:X qD aj 6:=U _ (G (H (G lX))) (Z (G (H (F lP))) re)
lemma s7:X mb ac 7:=U _ (H (H (G lX))) (Z (H (H (I lV))) vy)
lemma Ea:X n4 aj 7:=U _ (F (H (G lX))) (Z (I (H (G lX))) s7)
lemma zn:X qd aj 4:=U _ (G (F (G lX))) (Z (G (H (H lK))) yB)
lemma zo:X pk aj 4:=U _ (H (F (G lX))) (Z (F (F (G lX))) zn)
lemma zp:X rE aj 4:=U _ (I (F (G lX))) (Z (F (G (H lR))) rX)
lemma zq:X tP aj 4:=U _ (G (I (G lX))) (Z (G (I (H lK))) uo)
lemma zr:X 335627520 aj 4:=U _ (H (I (G lX))) (Z (F (I (G lX))) sp)
lemma zt:X nF aj 4:=U _ (I (I (G lX))) (Z (G (I (H lK))) uo)
lemma D8:X 357912576 aj 6:=U _ (G (G (H lX))) (Z (F (H (F lK))) wr)
lemma w9:X pl aj 8:=O (H (G (H lX))) (E zo (E zp (E uo (E zq (E zr (E zt (E yz (E D8 J)))))))) (by decide +kernel)
lemma zu:X 27269531200 aj 8:=U _ (F (G (H lX))) (Z (I (G (H lX))) w9)
lemma Eb:X jv aj 9:=O (G (H (H lX))) (E D9 (E yg (E Ea (E zu J)))) (by decide +kernel)
lemma Ez:T jv aj 9 j1:=rootFree_of_subRefuteFrom _ Eb
lemma Ei:T jv aF 9 []:=rootFree_of_subRefuteFrom _ (Z (H (H (H lX))) zm)
lemma Eg:T jv aG 9 lE:=rootFree_of_subRefuteFrom _ (Z (I (F (F lS))) w7)
lemma Ee:T jv aq 9 ol:=rootFree_of_subRefuteFrom _ (Z (F (H (H lX))) w6)
lemma Ec:T jv aB 9 pv:=rootFree_of_subRefuteFrom _ (Z (I (H (H lX))) w8)
lemma uA:X md INP_ALL 5:=U _ (G (F (H lX))) (Y 2854 sw)
lemma rt:X nv INP_ALL 5:=U _ (H (F (H lX))) (Y 1450 p6)
lemma qg:X n7 INP_ALL 7:=O (F (F (H lX))) (E uA (E rW (E r3 (E rt J)))) (by decide +kernel)
lemma qV:X nu INP_ALL 7:=U _ (I (F (H lX))) (Y 2988 qg)
lemma ru:X o1 INP_ALL 7:=U _ (G (I (H lX))) (Y 2982 qV)
lemma rv:X 29451091968 INP_ALL 7:=U _ (H (I (H lX))) (Y 1777 ru)
lemma xc:X 6555200 ac 4:=U _ (F (I (H lX))) (Z (F (G (I lK))) rm)
lemma xd:X qn INP_ALL 5:=U _ (I (I (H lX))) (Y 1450 p6)
lemma xe:X 289670208 ac 4:=U _ (G (G (F lX))) (Z (F (I (H lK))) wp)
lemma vA:X mo INP_ALL 5:=O (H (G (F lX))) J (by decide +kernel)
lemma sy:X qE INP_ALL 6:=O (F (G (F lX))) (E vA J) (by decide +kernel)
lemma sB:X 460064448 INP_ALL 6:=U _ (I (G (F lX))) (Y 1402 sy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:T jv ac 9 j1:=N (G (H (F lX))) (E (Y 4087 rv) (E xc (E sT (E sk (E (Y 4087 xd) (E xe (E ri (E (Y 4087 sB) J)))))))) (by decide +kernel)
lemma Ef:T jv ac 9 pv:=B jG (F (F (I lS))) Ec (rootFree_reqMono (H (H (F lX))) Ed)
lemma Eh:T jv ac 9 ol:=B jL (I (H (I lP))) Ee Ef
lemma Ej:T jv ac 9 lE:=B jO (G (I (F lQ))) Eg (rootFree_reqMono (F (H (F lX))) Eh)
lemma Ek:T jv ac 9 []:=B j9 (F (I (F lQ))) Ei Ej
lemma zv:X jv ac 9:=subRefuteFrom_of_rootFree Ek
lemma zw:X jv ak 9:=U _ (I (H (F lX))) (Z (G (F (F lX))) zv)
lemma Ex:T jv ak 9 m5:=rootFree_of_subRefuteFrom _ zw
lemma xg:X 28353496704 ae 6:=U _ (H (F (F lX))) (Z (I (F (G lK))) rl)
lemma xf:X tQ ae 8:=U _ (F (F (F lX))) (Z (H (F (I lP))) uh)
lemma El:X n4 ae 8:=U _ (I (F (F lX))) (Z (G (I (F lX))) xf)
lemma Em:X jv ae 9:=O (H (I (F lX))) (E so (E y0 (E xg (E wq (E El J))))) (by decide +kernel)
lemma Ev:T jv ae 9 mU:=rootFree_of_subRefuteFrom _ Em
lemma zx:X qk ac 5:=O (F (I (F lX))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Et:T jv ac 9 j6:=N (I (I (F lX))) (E (Y 4087 rv) (E (Y 4087 xd) (E (Y 4087 sB) (E sk (E zx (E xc (E sT (E xe J)))))))) (by decide +kernel)
lemma sC:X 29444015808 INP_ALL 7:=U _ (G (G (I lX))) (Y 1777 ru)
lemma xi:X qF INP_ALL 5:=U _ (H (G (I lX))) (Y 1656 sZ)
lemma Er:X qD INP_ALL 5:=U _ (F (G (I lX))) (Y 853 sW)
lemma vC:X m2 INP_ALL 5:=U _ (I (G (I lX))) (Y 1370 vA)
lemma vB:X qe INP_ALL 4:=U _ (G (H (I lX))) (Y 3221 vs)
lemma Es:X 323749056 INP_ALL 4:=U _ (H (H (I lX))) (Y 474 vB)
lemma zy:X 187433664 INP_ALL 4:=U _ (F (H (I lX))) (Y 474 vB)
lemma zz:X 443025024 INP_ALL 4:=U _ (I (H (I lX))) (Y 3610 vt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Eu:T jv INP_ALL 9 kp:=N (G (F (I lX))) (E sC (E xi (E sZ (E vr (E rv (E Er (E xd (E vC (E Es (E zy (E zz (E sB J)))))))))))) (expandR jv n5 n6 jz tS 6 (Rq jv n5 gD INP_ALL kp jz tS 0x8a49248e38e18e38e1 9) Ep (all_first xh (Fn jv n5 n6 jz tS 8) 28 Eo En))
lemma Ew:T jv INP_ALL 9 j6:=B kG (I (I (G lU))) Et (rootFree_reqMono (H (F (I lX))) Eu)
lemma Ey:T jv INP_ALL 9 mU:=B kd (I (G (H lU))) Ev (rootFree_reqMono (F (F (I lX))) Ew)
lemma EA:T jv INP_ALL 9 m5:=B oH (I (F (I lX))) Ex Ey
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lL:((((((((((INP_ALL.all (fun a=>a==j9||ah.contains a))&&(j1.all (fun r=>[j9,jL,jG,jO].contains r)))&&(INP_ALL.all (fun a=>a==jG||ao.contains a)))&&(mr.all (fun r=>[jG,jL,jO].contains r)))&&((((oj.all (fun r=>[jO,jL].contains r))&&(chkTr (unpackSw lw) qf jv INP_ALL eb))&&(chkTr (unpackSw 0x6c37416826456067043c24463853443014030d51530940570181162492c72081cb8618df8207e3) rL 15175737 az ec))&&(ec.all (fun a=>aq.contains a))))&&((((checkNodeS j3 ow nG jq 32 32 9 ed)&&(chkTr (unpackSw 0x4643603e13a231f4236db2c61c2243204181285555) o2 lB ae bJ))&&(chkTr (unpackSw 0x3a34604223643e131f8228a269d75a71c5175d459620b2c828a085142104) nv nW ae b5))&&(chkTr (unpackSw 0x1c22851812032442c66427056016836c4746) 15032442894 lc ae aY)))&&((((chkTr (unpackSw 0x180540950d611315718c28c31241249759861e71e7a48a4) qZ m4 ac aO)&&(checkNodeS nr 1312052 12585025 ke nz 141472 7 gE))&&(chkTr (unpackSw 0x4e352255f5a14a05e47cb80a8478897888cc1ca20a24b2873513903cd40d0450840c110165d69c6d9719) 49404182574 nr ae cH))&&(cH.all (fun a=>ac.contains a))))&&(((((((checkNodeS tT 10740711468 38663659522 jq k8 2304829442337 9 gF)&&(chkTr (unpackSw 0x4dc5045a248a5d07d980184a89f7878cd1da20225c29919a2ce35e38640d31e05b10101b65d) j3 tT ax ee))&&(ee.all (fun a=>ae.contains a)))&&(br.all (fun a=>ax.contains a)))&&((((checkNodeS j3 ow nG jq 32 32 9 cF)&&(chkTr (unpackSw 0x4e451f5615a24a05e37d280d84f89078e8d11d021224e28d1912cf35e3993db41c31a45d05909c0dd11e01b15a) rL mG aI bk))&&(checkNodeS j3 ow nG jq jB 39268006050 9 gG))&&(j2.all (fun r=>om.contains r))))&&((((jw.all (fun r=>[jG,jL,jB].contains r))&&(ag.all (fun a=>a==jL||br.contains a)))&&(ag.all (fun a=>a==jB||az.contains a)))&&(chkTr (unpackSw 0x2d11dd2971a320525735e4183243863d87146206826d48938018531150d5596) qG j3 an ef)))&&((((ef.all (fun a=>ag.contains a))&&(chkTr (unpackSw nx) 29451091995 jv INP_ALL eb))&&(chkTr (unpackSw 0x4d85164987d281084f89178e8cd1cc20a18c34d31204608400665e69c61e) qH kB INP_ALL gH))&&(chkTr (unpackSw pV) tU qH INP_ALL eg))))&&(((((((chkTr (unpackSw 0x6db75a3e14603a236431f4230c914808a04c00710b5555d4) tV tU INP_ALL gI)&&(chkTr (unpackSw 0x6206a476165f6e37220020860c530e3923d118820c24b494518557) 55616679987 tV INP_ALL gJ))&&(chkTr (unpackSw 0x4e450655e58c49280285a88878e20525d1913813d905a0840dc11d01915e69c) rb m8 an a6))&&(chkTr (unpackSw 0x3a440c3463de3188897c385b79570a6446165874c11c5) 698784320 rF an cq))&&((((chkTr (unpackSw 0x1c19a31b49d79e0501ce34f4d165b7d208a20f50b80c2505458462918982d2) nD o1 INP_ALL de)&&(checkNodeS tW 285344768 53150292032 q4 32 32 7 gK))&&(chkTr (unpackSw 0x2d11dd19722324535e3183a43c674665c7056166a26c48c67c48857948048421580561170130940d34d6495) 15445632 tW an eh))&&(eh.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x10140d71989f2931972562151d42d8) pa rA ag bZ)&&(checkNodeS tX A4 53162872832 q4 32 32 7 gL))&&(chkTr (unpackSw 0x36438640c3183de80288879485a5015875591090db70a) 11451072 tX an ei))&&(ei.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x40e3cd81b8de89a7dd85979c5945532882471020c1) rM n7 INP_ALL d7)&&(chkTr (unpackSw p5) 835129393 nD INP_ALL gM))&&(checkNodeS js mi mj jr 0x820820820820820820820820820820820820820820820 0x9e79e79e79e69a69a69a69a69a6965965965924924923 14 gN))&&(chkKill nV 11 14 bQ))))&&(((((((bQ.all (fun a=>ae.contains a))&&(chkTr (unpackSw mV) mE mE aj aN))&&(chkTr (unpackSw 0x59c5dd51e55b4994da28a2ca20a8908d181284f78d7ce71b75c10f1500910d200d04e41244f390) 151032384 lj aj aR))&&(chkTr (unpackSw 0x45e35a3dc39931b41d81f2d81d42562131952971580540d6095013117513) 9817030656 lB aj bJ))&&((((chkTr (unpackSw mV) mw mw aj aS)&&(chkTr (unpackSw 0x55d51b49959c4da5de6e36a161f72266076486324b3d10c5) qI ot aj bM))&&(chkTr (unpackSw 0x4da51d55e59b4995dc7da81b85c89d7998de1ce21125228f18d2d035a39d3de41b31945c05a09d0de11b01915c) 218157888 l7 aj aQ))&&(chkTr (unpackSw 0x55d59c5db4994de51a75a65b2632a22e119f1e42203d144f34f0e212316001f0610a4863) qJ l7 aj aQ)))&&((((chkTr (unpackSw ov) rD rB aj b2)&&(chkTr (unpackSw 0x968172146933988452426c13c60417dd4d31da65935e29d71f42419930c2de) n2 nN aj a5))&&(chkTr (unpackSw 0x8a80c50b6883878465456c23c10417d24d11c764e34d89871141379e60d752) m1 nP ag a7))&&(chkTr (unpackSw 0x3dc45941b31e39d35a1411035625df5a14a45234e02c7289) 14176801600 m1 aj bq)))&&((((bq.all (fun a=>ag.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma EC:T jv INP_ALL 9 j1:=B mf (F (G (H lU))) Ez EA
lemma EE:T jv INP_ALL 9 mr:=B j9 (G (G (G lL))) EB (rootFree_reqMono (H (G (G lL))) EC)
lemma EG:T jv INP_ALL 9 oj:=B jG (F (G (G lL))) ED (rootFree_reqMono (I (G (G lL))) EE)
lemma EI:T jv INP_ALL 9 lk:=B jO (H (H (H lW))) EF (rootFree_reqMono (G (H (G lL))) EG)
lemma EJ:T jv INP_ALL 9 []:=B jL (H (F (H lW))) EH EI
lemma uB:X jv INP_ALL 9:=subRefuteFrom_of_rootFree EJ
lemma rx:X qf INP_ALL 9:=U _ (H (H (G lL))) (Y 1786 uB)
lemma EK:X rL az 8:=U _ (F (H (G lL))) (Z (I (H (G lL))) zh)
lemma EW:T j3 az 9 []:=N (G (F (G lL))) (E EK J) (by decide +kernel)
lemma EL:X o2 ae 4:=U _ (H (F (G lL))) (Z (I (I (F lK))) uq)
lemma zA:X nv ae 6:=U _ (F (F (G lL))) (Z (H (G (G lR))) vd)
lemma EM:X 15032442894 ae 6:=U _ (I (F (G lL))) (Z (I (F (G lK))) rl)
lemma vD:X qZ ac 4:=U _ (G (I (G lL))) (Z (F (H (G lK))) rk)
lemma vE:X nr ac 7:=O (H (I (G lL))) (E re (E vD (E rm J))) (by decide +kernel)
lemma EN:X 49404182574 ae 7:=U _ (F (I (G lL))) (Z (I (I (G lL))) vE)
lemma EO:X tT ae 9:=O (G (G (H lL))) (E (Y 4063 qg) (E EL (E yj (E zA (E EM (E y1 (E EN J))))))) (by decide +kernel)
lemma zB:X j3 ax 9:=U _ (H (G (H lL))) (Z (F (G (H lL))) EO)
lemma EU:T j3 br 9 jK:=rootFree_of_subRefuteFrom _ (Z (I (G (H lL))) zB)
lemma ES:T j3 ap 9 jQ:=N (G (H (H lL))) (E wi J) (by decide +kernel)
lemma EP:X rL aI 8:=U _ (H (H (H lL))) (Z (F (F (I lK))) vq)
lemma EQ:T j3 aI 9 jw:=N (G (F (G lL))) (E EP J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ER:T j3 ag 9 j2:=N (F (H (H lL))) (E u6 (E wr (E (Y 4091 vk) (E (Y 4091 sW) (E vf (E vg J)))))) (by decide +kernel)
lemma ET:T j3 ag 9 jw:=B jV (G (H (G lV))) EQ (rootFree_reqMono (I (H (H lL))) ER)
lemma EV:T j3 ag 9 jQ:=B jG (H (H (G lV))) ES (rootFree_reqMono (G (F (H lL))) ET)
lemma EX:T j3 ag 9 jK:=B jL (H (F (H lL))) EU EV
lemma EY:T j3 ag 9 []:=B jB (F (F (H lL))) EW EX
lemma zC:X j3 ag 9:=subRefuteFrom_of_rootFree EY
lemma E3:X qG an 9:=U _ (I (F (H lL))) (Z (G (I (H lL))) zC)
lemma s9:X 29451091995 INP_ALL 9:=U _ (H (I (H lL))) (Y 1786 uB)
lemma r7:X qH INP_ALL 8:=U _ (F (I (H lL))) (Y 1980 r6)
lemma s8:X tU INP_ALL 8:=U _ (I (I (H lL))) (Y 3900 r7)
lemma sD:X tV INP_ALL 8:=U _ (G (G (F lL))) (Y 2934 s8)
lemma ta:X 55616679987 INP_ALL 8:=U _ (H (G (F lL))) (Y 1013 sD)
lemma E4:X rb an 8:=U _ (F (G (F lL))) (Z (H (F (I lP))) uh)
lemma E5:X 698784320 an 8:=U _ (I (G (F lL))) (Z (H (G (I lT))) wB)
lemma sE:X nD INP_ALL 7:=U _ (G (H (F lL))) (Y 1777 ru)
lemma EZ:X tW ag 7:=O (H (H (F lL))) (E v6 J) (by decide +kernel)
lemma E6:X 15445632 an 7:=U _ (F (H (F lL))) (Z (I (H (F lL))) EZ)
lemma E0:X pa ag 6:=U _ (G (F (F lL))) (Z (G (G (F lP))) v6)
lemma E1:X tX ag 7:=O (H (F (F lL))) (E E0 J) (by decide +kernel)
lemma E7:X 11451072 an 7:=U _ (F (F (F lL))) (Z (I (F (F lL))) E1)
lemma uC:X rM INP_ALL 7:=U _ (G (I (F lL))) (Y 2988 qg)
lemma vF:X 835129393 INP_ALL 7:=U _ (H (I (F lL))) (Y 2653 sE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L4:T js an 14 k5:=N (F (I (F lL))) (E E2 (E (Y 2047 r8) (E (Y 2047 uB) (E (Y 2047 rx) (E E3 (E (Y 2047 s9) (E (Y 2047 sD) (E (Y 2047 ta) (E E4 (E wC (E wD (E E5 (E (Y 2047 q1) (E (Y 2047 sE) (E E6 (E E7 (E (Y 2047 qV) (E (Y 2047 qg) (E (Y 2047 ru) (E (Y 2047 rv) (E (Y 2047 sC) (E (Y 2047 uC) (E (Y 2047 vF) (E (Y 2047 sy) (E (Y 2047 sB) (E (Y 2047 uz) (E (Y 2047 p3) (E (Y 2047 uu) (E (Y 2047 uw) (E (Y 2047 rq) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma L5:T js bQ 14 [63,oH,lH,kG,mf,jL,j9,jV,jG,jB]:=killP (I (I (F lL))) (Z (G (G (I lL))) vc)
lemma Fe:X mE aj 4:=U _ (H (G (I lL))) (Z (G (F (I lS))) sk)
lemma Ff:X 151032384 aj 4:=U _ (F (G (I lL))) (Z (I (G (I lP))) ri)
lemma Fg:X 9817030656 aj 4:=U _ (I (G (I lL))) (Z (I (I (F lK))) uq)
lemma Fh:X mw aj 4:=U _ (G (H (I lL))) (Z (F (G (G lP))) sg)
lemma Fi:X qI aj 4:=U _ (H (H (I lL))) (Z (G (G (H lV))) wM)
lemma Fj:X 218157888 aj 6:=U _ (F (H (I lL))) (Z (G (H (F lP))) re)
lemma Fk:X qJ aj 6:=U _ (I (H (I lL))) (Z (G (H (F lP))) re)
lemma Fl:X rD aj 6:=U _ (G (F (I lL))) (Z (F (G (F lP))) u6)
lemma Fm:X n2 aj 6:=U _ (H (F (I lL))) (Z (G (F (F lP))) sP)
lemma xj:X m1 ag 8:=U _ (F (F (I lL))) (Z (I (F (I lP))) ui)
lemma Fo:X 14176801600 aj 8:=U _ (I (F (I lL))) (Z (G (I (I lL))) xj)
abbrev xk:List St:=(Rt kT 8878573312 gQ aj q0 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11).flatMap (kidsL kT q0 0x820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fd:(Rt kT 8878573312 gQ aj q0 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11).all (fun s=>!isGoalW 8878573312 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fc:(xk.take 16).all (Fn kT 8878573312 22754201664 q0 0x820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fb:(xk.drop 16).all (Fn kT 8878573312 22754201664 q0 0x820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:((((((((((chkTr (unpackSw 0x4a259f5e45614e352079c8998de85b7dd81a61a71b6db65b3104103cf34f0041040c304318a28a2491c9) 28353495040 pC INP_ALL c5)&&(chkTr (unpackSw 0x3231a46214a202045d8e12de75b5dc15a29d70f59010e21b50a0883507e21dc64a4d6056544) 26172555264 oQ ae bC))&&(chkTr (unpackSw 0x49f5a15e35644e052279989b8dd85e7da81c60d70f7516d264e6901031430c32892c9249) qz m9 ae aK))&&(checkNodeS ku 11005871872 21709824128 jq nX 0x8209249249628a4 9 gO))&&((((checkNodeS ku 11005871872 21709824128 jq mn 9168042098829476 9 gP)&&(ae.all (fun a=>a==jG||ar.contains a)))&&(chkTr (unpackSw ox) 31625172800 ku aj cI))&&(cI.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x4cb50954758a4885cc7dd81b85989c79a8de1ca2873513cd40d0450c110165c719) kt ku aj cI)&&(checkNodeS kT 8878573312 22754201664 q0 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11 gQ))&&(chkKill kT 11 14 dh))&&(dh.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x7a30051971d42562152932d861d311) ma mD aG bF)&&(chkKill ma 10 14 aG))&&(chkKill mZ 10 14 aH))&&(chkTr (unpackSw nA) 153354249 mq af bG)))&&(((((((chkTr (unpackSw nA) xV m4 af aO)&&(checkNodeS Bd 287571992 138412033 pA nz 141474 7 gR))&&(a1.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x70ca10b14c048089) m2 Bd aE bn))&&((((bn.all (fun a=>a1.contains a))&&(chkTr (unpackSw 0x55d51c49959b4da5de6db69d86382324b20b3d13910c5085) mo m2 aA bn))&&(bn.all (fun a=>aE.contains a)))&&(chkTr (unpackSw 0x20a46436042331f3a23e169c084516) qF nE aA bP)))&&((((chkTr (unpackSw tz) nF ot ac bM)&&(chkTr (unpackSw 0x5e350b55d4854d12e125b1831cf85e7867d27057466836d960164d0c10503cd) oD nF ai cJ))&&(cJ.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8c77cb80c78888984a1530570980141150d674864968760b70c6ca2d41d521319729825644d35138d311) lj l9 ak aW)))&&((((chkTr (unpackSw 0x82208469c20a516390) m2 mo aA bG)&&(bG.all (fun a=>aA.contains a)))&&(checkNodeS 30072111104 8593080320 21479030784 511 0 0 3 []))&&(chkTr (unpackSw 0x4e15205625a349f5e41c934f04365b) ni ni ae bA))))&&(((((((checkNodeS mM 10740565760 ts ke lI 9324771 8 gS)&&(chkTr (unpackSw lJ) qK mM aA ej))&&(ej.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x55d52348b4d15c56a260a6507447897cf8c31cd2c1442) ot mE ai aN))&&((((checkNodeS ka rc qL jq lv 0x9618a59658e2 10 gT)&&(aA.all (fun a=>ai.contains a)))&&(chkKill ka 10 14 aA))&&(chkTr (unpackSw 0x4800710b14c0890ca) lf ka cK cL)))&&((((cL.all (fun a=>aA.contains a))&&(chkKill lf 10 14 cK))&&(checkNodeS jE lm ln jx nB 2209 11 gU))&&(chkTr (unpackSw 0x54551749d58b4d15e36c169d70764d75f84380b7878897cf8cb24628c1d23c2391412085106) mI jA ai a3)))&&((((checkNodeS jE lm ln jx nB A0 11 ek)&&(chkTr (unpackSw 0x5965d050454a4a24dc2a22cd20124719f1d989f8d18057dd71c74e6826d910414f0c14103cd) n8 jA ao a3))&&(checkNodeS md 8593227776 38663127040 m3 nz 141474 7 gV))&&(chkTr (unpackSw 0x7595c115f4538cd2c76d955f0cd3c185324769950d09339f8012074c2060360585123423) os md ay el))))&&(((((((el.all (fun a=>ap.contains a))&&(checkNodeS j3 ow nG jq 32 33 9 em))&&(chkTr (unpackSw 0x45a35e3db39931c41d8c27c68438017848856d96992d41d82552131962970c1081553513) qa lc al en))&&(en.all (fun a=>aE.contains a)))&&((((chkTr (unpackSw 0x39945d41b35a3dc31e81f8e389f69e7195075cb5894c854a48c20c287081145101) pe nE al bP)&&(chkTr (unpackSw pT) pO pO ac bB))&&(chkTr (unpackSw 0x3d84564173133953540c66de24c864) pN pN ac b9))&&(checkNodeS 11980845 3555372 8425473 q4 lI 9054368 7 gW)))&&((((checkNodeS j3 ow nG jq lI 9050274 9 gX)&&(al.all (fun a=>ac.contains a)))&&(checkNodeS j3 ow nG jq nB 2340 9 gY))&&(chkTr (unpackSw 0x8cd7d980189384714f05b1150c974e7146c82d11d42151932972575d0596410) qG j3 ao eo)))&&((((eo.all (fun a=>ac.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma zD:X 28353495040 INP_ALL 3:=U _ (G (G (G lM))) (Y 488 wg)
lemma zE:X 26172555264 ae 4:=U _ (H (G (G lM))) (Z (G (H (G lS))) wk)
lemma zF:X qz ae 4:=U _ (F (G (G lM))) (Z (H (G (I lP))) sQ)
lemma E8:T ku ar 9 []:=N (I (G (G lM))) (E (Z (I (H (I lK))) so) (E (Z (I (H (I lK))) xg) (E (Z (I (H (I lK))) rl) (E (Y 3551 zD) (E (Z (I (H (I lK))) vp) (E (Z (I (H (I lK))) sp) (E (Z (I (H (I lK))) zE) (E (Z (I (H (I lK))) zF) (E (Z (I (H (I lK))) xf) (E vq J)))))))))) (by decide +kernel)
lemma E9:T ku ae 9 kJ:=N (G (H (G lM))) (E so (E xg (E rl (E (Y 4063 zD) (E vp (E sp (E zE (E zF (E xf J))))))))) (by decide +kernel)
lemma Fa:T ku ae 9 []:=B jG (H (H (G lM))) E8 E9
lemma zG:X ku ae 9:=subRefuteFrom_of_rootFree Fa
lemma Fp:X 31625172800 aj 9:=U _ (F (H (G lM))) (Z (I (H (G lM))) zG)
lemma Fq:X kt aj 9:=U _ (G (F (G lM))) (Z (I (H (G lM))) zG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uD:X kT aj 11:=O (H (F (G lM))) (E zr (E w9 (E wF (E zq (E uo (E zp (E zo (E zu (E zt (E zn (E Fe (E Ff (E Fg (E Fh (E Fi (E Fj (E Fk (E Fl (E Fm (E Fo (E Fp (E Fq J)))))))))))))))))))))) (expandR kT 8878573312 22754201664 q0 0x820820820820820820820820820820820 8 (Rt kT 8878573312 gQ aj q0 0x820820820820820820820820820820820 0x8618a49249269a69a69a68a69a69a28a6 11) Fd (all_first xk (Fn kT 8878573312 22754201664 q0 0x820820820820820820820820820820820 10) 16 Fc Fb))
lemma L6:T js dh 14 [63,oH,lH,kG,kd,jL,j9,jV,jG,jB]:=killP (F (F (G lM))) (Z (I (F (G lM))) uD)
lemma Fr:X ma aG 10:=U _ (G (I (G lM))) (Z (G (F (H lS))) wl)
lemma L7:T js aG 14 [63,oH,lH,mf,kd,jL,j9,jV,jG,jB]:=killP (H (I (G lM))) Fr
lemma L8:T js aH 14 [63,oH,kG,mf,kd,jL,j9,jV,jG,jB]:=killP (F (I (G lM))) yp
lemma zH:X 153354249 af 4:=U _ (I (I (G lM))) (Z (G (F (H lK))) wo)
lemma zI:X xV af 4:=U _ (G (G (H lM))) (Z (F (H (G lK))) rk)
lemma Fs:X Bd a1 7:=O (H (G (H lM))) (E (Z (F (G (H lM))) sY) (E (Z (F (G (H lM))) zH) (E (Z (F (G (H lM))) zI) J))) (by decide +kernel)
lemma xl:X m2 aE 7:=U _ (I (G (H lM))) (Z (G (H (H lM))) Fs)
lemma zJ:X mo aA 7:=U _ (H (H (H lM))) (Z (F (H (H lM))) xl)
lemma zM:X qF aA 6:=U _ (I (H (H lM))) (Z (H (H (F lW))) w2)
lemma xm:X nF ac 4:=U _ (G (F (H lM))) (Z (G (G (H lV))) wM)
lemma xn:X oD ai 4:=U _ (H (F (H lM))) (Z (F (F (H lM))) xm)
lemma zN:X lj ak 4:=U _ (I (F (H lM))) (Z (F (G (G lQ))) sh)
lemma Fu:X m2 aA 7:=U _ (G (I (H lM))) (Z (H (I (H lM))) zJ)
lemma zK:X 30072111104 ar 3:=O (F (I (H lM))) J (by decide +kernel)
lemma Ft:X ni ae 4:=U _ (I (I (H lM))) (Z (G (H (H lR))) sS)
lemma zL:X mM ar 8:=O (G (G (F lM))) (E (Z (I (H (I lK))) so) (E (Z (I (H (I lK))) vp) (E zK (E (Z (I (H (I lK))) Ft) J)))) (by decide +kernel)
lemma Fv:X qK aA 8:=U _ (H (G (F lM))) (Z (F (G (F lM))) zL)
lemma Fw:X ot ai 4:=U _ (I (G (F lM))) (Z (G (F (I lS))) sk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xo:X ka aA 10:=O (G (H (F lM))) (E zJ (E zM (E (Z (H (H (F lM))) xn) (E (Z (I (G (F lW))) zN) (E (Z (I (G (F lW))) w1) (E Fu (E Fv (E (Z (H (H (F lM))) Fw) J)))))))) (by decide +kernel)
lemma L9:T js aA 14 [63,lH,kG,mf,kd,jL,j9,jV,jG,jB]:=killP (F (H (F lM))) xo
lemma Fx:X lf cK 10:=U _ (I (H (F lM))) (Z (G (F (F lM))) xo)
lemma Ma:T js cK 14 [oH,lH,kG,mf,kd,jL,j9,jV,jG,jB]:=killP (H (F (F lM))) Fx
lemma Ga:T jE an 11 []:=N (F (F (F lM))) (E yQ (E wD J)) (by decide +kernel)
lemma zO:X mI ai 9:=U _ (I (F (F lM))) (Z (I (I (H lT))) ur)
lemma F8:T jE ai 11 jK:=N (G (I (F lM))) (E zO (E wx J)) (by decide +kernel)
lemma xq:X n8 ao 9:=U _ (H (I (F lM))) (Z (I (I (H lT))) ur)
lemma Fy:X md ap 7:=O (F (I (F lM))) (E (Z (H (H (F lR))) vf) (E (Z (H (H (F lR))) yl) (E (Z (H (H (F lR))) sn) J))) (by decide +kernel)
lemma zP:X os ay 7:=U _ (I (I (F lM))) (Z (G (G (I lM))) Fy)
lemma FI:T j3 ay 9 []:=N (H (G (I lM))) (E zP J) (by decide +kernel)
lemma FG:T j3 aB 9 jK:=N (G (H (H lL))) (E w4 J) (by decide +kernel)
lemma FE:T j3 aq 9 kR:=rootFree_of_subRefuteFrom _ (Z (F (H (H lX))) zB)
lemma Fz:X qa al 6:=U _ (F (G (I lM))) (Z (I (G (I lM))) zi)
lemma FA:X pe al 6:=U _ (G (H (I lM))) (Z (H (H (F lW))) w2)
lemma vG:X pO ac 4:=U _ (H (H (I lM))) (Z (F (F (H lR))) vg)
lemma xp:X pN ac 4:=U _ (F (H (I lM))) (Z (G (F (H lR))) vf)
lemma FB:X 11980845 ac 7:=O (I (H (I lM))) (E sX (E vD (E vG (E xp J)))) (by decide +kernel)
lemma FC:T j3 al 9 jw:=N (G (F (I lM))) (E Fz (E FA (E (Z (H (F (I lM))) FB) (E (Z (H (F (I lM))) y6) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FD:T j3 ac 9 j2:=N (F (F (I lM))) (E vG (E un J)) (by decide +kernel)
lemma FF:T j3 ac 9 jw:=B jV (H (G (G lK))) FC (rootFree_reqMono (I (H (H lL))) FD)
lemma FH:T j3 ac 9 kR:=B jL (I (H (I lP))) FE FF
lemma FJ:T j3 ac 9 jK:=B jG (F (F (I lS))) FG FH
lemma FK:T j3 ac 9 []:=B jB (I (I (F lQ))) FI FJ
lemma zQ:X j3 ac 9:=subRefuteFrom_of_rootFree FK
lemma zR:X qG ao 9:=U _ (I (F (I lM))) (Z (G (I (I lM))) zQ)
abbrev xt:List St:=(Rq jE lm g8 INP_ALL jH jx 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11).flatMap (kidsL jE jx 0x820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FP:(Rq jE lm g8 INP_ALL jH jx 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11).all (fun s=>!isGoalW lm s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FO:(xt.take 39).all (Fn jE lm ln jx 0x820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FN:(xt.drop 39).all (Fn jE lm ln jx 0x820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lN:((((((((((checkNodeS jE lm ln jx nB A0 11 gZ)&&(chkTr (unpackSw 0x3de45d41c31a39935b0c61450020825585d74945146e476372262069f66124c2cb188208) me tA af ep))&&(ep.all (fun a=>af.contains a)))&&(checkNodeS jE lm ln jx 32 33 11 g0))&&((((chkTr (unpackSw 0x8a482435a41e31939d3dc45b1c22861812052442c371b69e0541180130970d6155) 63250345658 ko aj cu)&&(checkNodeS jE lm ln jx 32 32 11 g1))&&(chkTr (unpackSw pX) ku me ak cM))&&(cM.all (fun a=>af.contains a))))&&((((checkNodeS jE lm ln jx 32 33 11 dO)&&(chkTr (unpackSw 0x88e79a8028548c831d3853d744b19e2062586816d30d5) nt nm ah bL))&&(chkTr (unpackSw 0x1da4da2de5de29d59d25c55c19949921b51b) 54526156850 nt ah er))&&(er.all (fun a=>ah.contains a))))&&((((checkNodeS jE lm ln jx 32 34 11 g2)&&(chkTr (unpackSw 0x461060847d278d88e8d181084f1d118d2922ce20f2503904d859851665e71e69c) 62277267072 nm ag bL))&&(checkNodeS jE lm ln jx 32 34 11 es))&&(checkNodeS jE lm ln jx 32 34 11 di)))&&(((((((chkTr (unpackSw nx) mI ku INP_ALL et)&&(chkTr (unpackSw 0x8243921c22851812062442c369e518) me ku INP_ALL et))&&(chkTr (unpackSw 0x81b0c585d55724b6e33d10417d94d31c765f34d8de) tY mI INP_ALL g3))&&(chkTr (unpackSw 0x8b20569139d82351700c18661231e7a44980ca6d004864e) n8 tY INP_ALL g4))&&((((chkTr (unpackSw 0x3c10cd5538596df24738381b40210e59489a7202884468de) tZ qH INP_ALL eg)&&(chkTr (unpackSw 0x15204e08f00d1110d02d21ce20f18d291250) o3 tZ INP_ALL g5))&&(chkTr (unpackSw 0x40d89f4c85095cc58748b54a04808914c10b0070ca719287) t0 o3 INP_ALL g6))&&(chkTr (unpackSw pX) Be qb INP_ALL db)))&&((((chkTr (unpackSw oy) 61069069824 Be INP_ALL df)&&(chkTr (unpackSw mV) 939757056 nJ INP_ALL bY))&&(chkTr (unpackSw 0x41010428a59671c8a2) 174762 se INP_ALL cr))&&(chkTr (unpackSw tC) Bf rI INP_ALL dV)))&&((((chkTr (unpackSw oy) 63250345600 t0 INP_ALL g7)&&(checkNodeS jE lm ln jx 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11 g8))&&(jH.all (fun r=>[kd,63,oH,lH,mf,j9,jV,jG,jO,jB].contains r)))&&(jN.all (fun r=>[lH,63,oH,mf,j9,jV,jG,jO,jB].contains r)))))&&(((((((jZ.all (fun r=>[j9,63,oH,mf,jV,jG,jO,jB].contains r))&&(kc.all (fun r=>[oH,63,mf,jV,jG,jO,jB].contains r)))&&(kg.all (fun r=>[mf,63,jV,jG,jO,jB].contains r)))&&(chkTr (unpackSw ox) 66521915261 jE INP_ALL aq))&&((((checkNodeS jF lp lq jy 32 32 11 g9)&&(checkNodeS jF lp lq jy 32 32 11 eu))&&(checkNodeS jX pE oO kO 32 32 9 cF))&&(checkNodeS jX pE oO kO 32 33 9 em)))&&((((checkNodeS jX pE oO kO 32 32 9 dM)&&(chkTr (unpackSw 0x5554d86db65e84f81078d8917d28ce25020f18d2911ce2d23cf3520c3046) t1 mb ac bl))&&(chkTr (unpackSw 0x19f01f1e44d804c7c665e35222251608a80469c3902465580e484c6de3d22e41642a3123) 44722028544 qe INP_ALL dg))&&(checkNodeS jX pE oO kO k8 2509947685156 9 hk)))&&((((kR.all (fun r=>[jB,jG].contains r))&&(chkTr (unpackSw 0x54948f59b4c35e16cc6a161271e64676484b7918a47c524720f18d2921c12d13c138330e4063424450c2106) k9 jX ad bR))&&(bR.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x6987557136166546d75065c35814844c254539240d31008620c28718a82489f7a2) rd A5 af ev))))&&(((((((ev.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x8410620a28c31935a39c3db41e45d5165988228a4) 886046772 rd af bS))&&(bS.all (fun a=>af.contains a)))&&(chkTr (unpackSw tI) nQ nv INP_ALL dj))&&((((chkTr (unpackSw 0x8c27c680378188584475a2c85d444e) l9 l9 af aW)&&(checkNodeS mz 2416967732 56485216258 kf lI 8534179 8 hB))&&(chkTr (unpackSw 0x1090030db08f06115540730f3d935f45370b6096cb6876637578887a18488d428a2d6596495) 57996438912 mz ad bT))&&(bT.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x46335d3d738b3058e07da85480878289d75a6d868c6062c82551831420d35d4) 15978240 rK ad bO)&&(chkTr (unpackSw 0x7a17cf8558038898db00304d0d31071591891d12572dd4954d05dc60f64e6d068d71174e352) ng nh ad ck))&&(chkTr (unpackSw 0x1030210cf09b04915541b3233db39d34b4576226db64a7568a18617c78d32892492d4595555) o2 mF ad aN))&&(chkTr (unpackSw 0x950d6054117013158) lA o2 ad ew)))&&((((ew.all (fun a=>ad.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma F6:T jE ao 11 kM:=N (G (G (G lN))) (E xq (E zR J)) (by decide +kernel)
lemma F4:T jE ad 11 km:=N (G (I (F lM))) (E yR (E wz J)) (by decide +kernel)
lemma vH:X me af 9:=U _ (H (G (G lN))) (Z (F (G (G lN))) wu)
lemma F2:T jE af 11 jY:=N (I (G (G lN))) (E vH J) (by decide +kernel)
lemma FL:X 63250345658 aj 10:=U _ (G (H (G lN))) (Z (G (F (G lV))) y3)
lemma F0:T jE aj 11 lh:=N (H (H (G lN))) (E FL J) (by decide +kernel)
lemma zS:X ku ak 9:=U _ (F (H (G lN))) (Z (I (H (G lN))) vH)
lemma FY:T jE ak 11 kg:=N (G (F (G lN))) (E zS J) (by decide +kernel)
lemma zT:X nt ah 8:=U _ (H (F (G lN))) (Z (I (I (F lT))) sq)
lemma FM:X 54526156850 ah 8:=U _ (F (F (G lN))) (Z (I (F (G lN))) zT)
lemma FW:T jE ah 11 kc:=N (G (I (G lN))) (E FM J) (by decide +kernel)
lemma xr:X 62277267072 ag 8:=U _ (H (I (G lN))) (Z (I (I (F lT))) sq)
lemma FU:T jE ag 11 jZ:=N (F (I (G lN))) (E xr J) (by decide +kernel)
lemma FR:T jE ae 11 jN:=N (I (I (G lN))) (E sq J) (by decide +kernel)
lemma tb:X mI INP_ALL 8:=U _ (G (G (H lN))) (Y 1974 rs)
lemma uE:X me INP_ALL 8:=U _ (H (G (H lN))) (Y 1974 rs)
lemma sF:X tY INP_ALL 8:=U _ (F (G (H lN))) (Y 1973 tb)
lemma te:X n8 INP_ALL 8:=U _ (I (G (H lN))) (Y 1909 sF)
lemma tc:X tZ INP_ALL 8:=U _ (G (H (H lN))) (Y 3900 r7)
lemma td:X o3 INP_ALL 8:=U _ (H (H (H lN))) (Y 2553 tc)
lemma r9:X t0 INP_ALL 8:=U _ (F (H (H lN))) (Y 2556 td)
lemma zU:X Be INP_ALL 4:=U _ (I (H (H lN))) (Y 3221 vs)
lemma FQ:X 61069069824 INP_ALL 4:=U _ (G (F (H lN))) (Y 1430 zU)
lemma zV:X 939757056 INP_ALL 5:=U _ (H (F (H lN))) (Y 3598 rf)
lemma zW:X 174762 INP_ALL 4:=U _ (F (F (H lN))) (Y 3207 sr)
lemma zX:X Bf INP_ALL 4:=U _ (I (F (H lN))) (Y 2844 wI)
lemma sG:X 63250345600 INP_ALL 8:=U _ (G (I (H lN))) (Y 3510 r9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FT:T jE INP_ALL 11 jH:=N (H (I (H lN))) (E qX (E tb (E uE (E rs (E te (E qV (E r9 (E zU (E FQ (E sw (E zV (E zW (E r5 (E vh (E zX (E vi (E sr (E sG J)))))))))))))))))) (expandR jE lm ln jx 0x820820820820820820820820820 8 (Rq jE lm g8 INP_ALL jH jx 0x820820820820820820820820820 0x8a69669669a59669a28e28a28a5 11) FP (all_first xt (Fn jE lm ln jx 0x820820820820820820820820820 10) 39 FO FN))
lemma FV:T jE INP_ALL 11 jN:=B kd (I (G (H lU))) FR (rootFree_reqMono (F (I (H lN))) FT)
lemma FX:T jE INP_ALL 11 jZ:=B lH (H (G (H lU))) FU (rootFree_reqMono (I (I (H lN))) FV)
lemma FZ:T jE INP_ALL 11 kc:=B j9 (G (G (G lL))) FW (rootFree_reqMono (G (G (F lN))) FX)
lemma F1:T jE INP_ALL 11 kg:=B oH (I (F (I lX))) FY (rootFree_reqMono (H (G (F lN))) FZ)
lemma F3:T jE INP_ALL 11 lh:=B mf (F (G (H lU))) F0 (rootFree_reqMono (F (G (F lN))) F1)
lemma F5:T jE INP_ALL 11 jY:=B 63 (I (F (I lU))) F2 F3
lemma F7:T jE INP_ALL 11 km:=B jV (I (H (H lW))) F4 F5
lemma F9:T jE INP_ALL 11 kM:=B jG (F (G (G lL))) F6 F7
lemma Gb:T jE INP_ALL 11 jK:=B jO (H (H (H lW))) F8 F9
lemma Gc:T jE INP_ALL 11 []:=B jB (F (F (H lW))) Ga Gb
lemma tf:X jE INP_ALL 11:=subRefuteFrom_of_rootFree Gc
lemma sK:X 66521915261 INP_ALL 11:=U _ (I (G (F lN))) (Y 4023 tf)
lemma GZ:T jF an 11 []:=N (G (H (F lN))) (E yS J) (by decide +kernel)
lemma GX:T jF ai 11 jK:=N (H (H (F lN))) (E wy J) (by decide +kernel)
lemma Gi:T jX aB 9 []:=N (F (H (F lN))) (E w4 J) (by decide +kernel)
lemma Gg:T jX ay 9 kJ:=N (I (H (F lN))) (E zP J) (by decide +kernel)
lemma Ge:T jX aq 9 kR:=N (G (F (F lN))) (E yP J) (by decide +kernel)
lemma zY:X t1 ac 7:=U _ (H (F (F lN))) (Z (I (H (G lX))) s7)
lemma Gd:X 44722028544 INP_ALL 4:=U _ (F (F (F lN))) (Y 474 vB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gf:T jX ac 9 jw:=N (I (F (F lN))) (E un (E sj (E ww (E sX (E u3 (E zY (E (Y 4087 Gd) J))))))) (by decide +kernel)
lemma Gh:T jX ac 9 kR:=B jL (I (H (I lP))) Ge Gf
lemma Gj:T jX ac 9 kJ:=B jB (I (I (F lQ))) Gg (rootFree_reqMono (G (I (F lN))) Gh)
lemma Gk:T jX ac 9 []:=B jG (F (F (I lS))) Gi Gj
lemma vI:X jX ac 9:=subRefuteFrom_of_rootFree Gk
lemma uF:X k9 ad 9:=U _ (H (I (F lN))) (Z (F (I (F lN))) vI)
lemma vJ:X rd af 4:=U _ (I (I (F lN))) (Z (G (G (I lN))) yw)
lemma Gl:X 886046772 af 4:=U _ (H (G (I lN))) (Z (F (G (I lN))) vJ)
lemma zZ:X nQ INP_ALL 5:=U _ (I (G (I lN))) (Y 2476 rt)
lemma Gm:X l9 af 4:=U _ (G (H (I lN))) (Z (F (G (G lQ))) sh)
lemma vK:X mz af 8:=O (H (H (I lN))) (E Gl (E (Y 4094 zZ) (E Gm (E vz J)))) (by decide +kernel)
lemma tg:X 57996438912 ad 8:=U _ (F (H (I lN))) (Z (I (H (I lN))) vK)
lemma uG:X 15978240 ad 6:=U _ (G (F (I lN))) (Z (G (G (I lV))) wV)
lemma th:X ng ad 6:=U _ (H (F (I lN))) (Z (F (G (F lK))) wq)
lemma z3:X o2 ad 4:=U _ (F (F (I lN))) (Z (F (G (H lK))) sY)
lemma vL:X lA ad 4:=U _ (I (F (I lN))) (Z (G (I (I lN))) z3)
abbrev xx:List St:=(Rt jt kK h8 aH jo jB 38143408417 10).flatMap (kidsL jt jo jB 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G8:(Rt jt kK h8 aH jo jB 38143408417 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G7:(xx.take 20).all (Fn jt kK kL jo jB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G6:(xx.drop 20).all (Fn jt kK kL jo jB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lO:((((((((((checkNodeS n9 10740713216 55847790720 jo k8 2582962387040 10 hC)&&(chkTr (unpackSw oz) n9 n9 ao bU))&&(bU.all (fun a=>ad.contains a)))&&(checkNodeS jF lp lq jy nB 2081 11 hE))&&((((checkNodeS jF lp lq jy nB 2081 11 hG)&&(checkNodeS jF lp lq jy 32 34 11 ch))&&(chkTr (unpackSw 0x8988467d278c81e11605000a09c41430839a2d82972561d419721d7587136d6654617697595) jA me ao cM))&&(chkTr (unpackSw 0x1818c31e4866127a405435a09539b0d63dc11741d) t4 jA ao ex)))&&((((ex.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x4e17e26641e206335f48f7906121900118166982160978847062848dc2dc84a) n8 t4 ak ey))&&(ey.all (fun a=>ao.contains a)))&&(checkNodeS jF lp lq jy 32 33 11 hH)))&&((((checkNodeS kq oa ob jJ 32 34 10 dd)&&(chkTr (unpackSw 0x54850948b58a4c75cc6da61d71a8607a38a024e20f1912901cd2d23d130e40e0c2005102) oM nd aF aL))&&(checkNodeS kq oa ob jJ 32 34 10 hI))&&(chkTr (unpackSw oc) 32723435520 m8 ai a6)))&&(((((((checkNodeS kq oa ob jJ 32 33 10 hJ)&&(checkNodeS t5 10737566464 39728494784 0x3fffffffffffff 32 32 9 hO))&&(chkTr (unpackSw 0x4cc50a54958748b5c87d281084f88d7918ce04608410165e69c719) 66588499968 t5 al ez))&&(ez.all (fun a=>aE.contains a)))&&((((checkNodeS kq oa ob jJ 32 32 10 hQ)&&(chkTr (unpackSw o0) n7 nu aB cE))&&(checkNodeS kq oa ob jJ 32 33 10 hU))&&(chkTr (unpackSw 0x3517dd81b8de89a79985c4d705a09b15e11d0190dc65d1cb) 886259712 nv INP_ALL dj)))&&((((checkNodeS kq oa ob jJ nX 0x8e39249249658a2 10 hV)&&(jI.all (fun r=>[jG,j9,jV,jO,jB].contains r)))&&(kC.all (fun r=>[jV,j9,jO,jB].contains r)))&&(checkNodeS jF lp lq jy 32 32 11 hW)))&&((((checkNodeS jF lp lq jy 32 34 11 es)&&(checkNodeS jF lp lq jy 32 34 11 di))&&(chkTr (unpackSw mT) 374867328 rH INP_ALL dU))&&(chkTr (unpackSw 0x5a15e35225644a04df2a22e122426319f1e089b8dd81c85e79a7d910314308400240f44f39030e) 15270936576 oV INP_ALL dc))))&&(((((((checkNodeS jF lp lq jy 0x20820820820820820820820820820 0x269a69669669a59638a28a28a28e6 11 hX)&&(jC.all (fun r=>[kd,oH,lH,kG,mf,j9,jV,jG,jO,jB].contains r)))&&(jM.all (fun r=>[lH,oH,kG,mf,j9,jV,jG,jO,jB].contains r)))&&(jP.all (fun r=>[kG,oH,mf,j9,jV,jG,jO,jB].contains r)))&&((((chkTr (unpackSw jR) 51266911168 jF INP_ALL bD)&&(chkTr (unpackSw 0x4d150554b49d5e37cf80384988579b8c31d220624c28519e2c33823d231a44208401c69c6de) mh ou ai cv))&&(checkNodeS qM 10739778048 1074266304 m3 32 32 5 hY))&&(chkTr (unpackSw 0x4d050a5844a25dc7cf80984a8837898db1cd2072812d938d40245a08115d699) n1 qM ao cN)))&&((((cN.all (fun a=>ac.contains a))&&(checkNodeS ns v3 22552875008 ke nz 145506 7 hZ))&&(checkNodeS ju mv mk jz 32 32 8 h5))&&(checkNodeS o4 8593344256 22552772672 ke 32 32 5 h6)))&&((((chkTr (unpackSw 0x3a24644233603e131f69c51620a084) lA lA ae bi)&&(checkNodeS ju mv mk jz jB 39217670435 8 h7))&&(chkTr (unpackSw 0x7d988d8078538c135d38b3d74451db2552c36d47420d8) ju ju ax cO))&&(cO.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x4c848b7a361d1970053115095cc54a) ju ju ai eA)&&(eA.all (fun a=>ax.contains a)))&&(chkTr (unpackSw 0x55d50b4854e35d16d968760170565f74d85f8087828ce2412011842851c22d03c43813034053424410c3006) 20406154432 nc ai bx))&&(checkNodeS jt kK kL jo jB 38143408417 10 h8))&&((((aH.all (fun a=>ag.contains a))&&(checkNodeS jt kK kL jo 32 32 10 dk))&&(chkTr (unpackSw 0x1ce20f25029118d2d2) 3222024192 pw ac bs))&&(checkNodeS mB 2148812032 22553374912 kf mC 579746019 8 h9)))&&((((checkNodeS ju mv mk jz 0 0 8 [])&&(chkTr (unpackSw 0x5875cc50954a48b4c889f71910140d) oD oD ak bK))&&(checkNodeS t6 8593082112 21479030784 pA 0 0 4 []))&&(chkTr (unpackSw 0x5556db84f81078d8917ce8d22490c3) 7456512 t6 au cP)))&&((((cP.all (fun a=>aE.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sH:X n9 ad 10:=O (G (G (G lO))) (E uF (E tg (E uG (E th (E (Y 3839 rt) (E rU (E vL J))))))) (by decide +kernel)
lemma z4:X n9 ao 10:=U _ (H (G (G lO))) (Z (F (G (G lO))) sH)
lemma GV:T jF ao 11 kM:=N (I (G (G lO))) (E xq (E z4 J)) (by decide +kernel)
lemma GT:T jF ad 11 km:=N (G (H (G lO))) (E wz (E sH J)) (by decide +kernel)
lemma GR:T jF ah 11 jY:=N (H (H (F lN))) (E yT J) (by decide +kernel)
lemma GP:T jF aj 11 jI:=N (H (H (G lO))) (E wF J) (by decide +kernel)
lemma z5:X jA ao 9:=U _ (F (H (G lO))) (Z (I (H (G lN))) vH)
lemma z6:X t4 ao 9:=U _ (I (H (G lO))) (Z (G (F (G lO))) z5)
lemma Gn:X n8 ak 9:=U _ (H (F (G lO))) (Z (F (F (G lO))) z6)
lemma GM:T jF ak 11 kF:=N (I (F (G lO))) (E Gn J) (by decide +kernel)
lemma GA:T kq ay 10 []:=N (G (I (G lO))) (E zj J) (by decide +kernel)
lemma Go:X oM aF 7:=U _ (H (I (G lO))) (Z (G (I (H lQ))) uj)
lemma Gy:T kq aF 10 jK:=N (F (I (G lO))) (E Go J) (by decide +kernel)
lemma z7:X 32723435520 ai 8:=U _ (I (I (G lO))) (Z (H (F (I lP))) uh)
lemma Gw:T kq aG 10 kQ:=N (G (G (H lO))) (E (Z (I (F (F lS))) z7) J) (by decide +kernel)
lemma Gp:X t5 aE 9:=O (H (G (H lO))) (E w3 J) (by decide +kernel)
lemma z8:X 66588499968 al 9:=U _ (F (G (H lO))) (Z (I (G (H lO))) Gp)
lemma Gu:T kq al 10 jU:=N (G (H (H lO))) (E z8 J) (by decide +kernel)
lemma Gq:X n7 aB 8:=U _ (H (H (H lO))) (Z (H (F (F lW))) w3)
lemma Gs:T kq aB 10 kC:=N (F (H (H lO))) (E Gq J) (by decide +kernel)
lemma Gr:X 886259712 INP_ALL 5:=U _ (I (H (H lO))) (Y 2476 rt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gt:T kq ac 10 jI:=N (G (F (H lO))) (E (Y 4087 qg) (E sl (E xp (E sS (E (Y 4087 rY) (E (Y 4087 rj) (E (Y 4087 vr) (E (Y 4087 Gr) (E wc (E u9 J)))))))))) (by decide +kernel)
lemma Gv:T kq ac 10 kC:=B jG (F (F (I lS))) Gs (rootFree_reqMono (H (F (H lO))) Gt)
lemma Gx:T kq ac 10 jU:=B jV (H (G (G lK))) Gu (rootFree_reqMono (F (F (H lO))) Gv)
lemma Gz:T kq ac 10 kQ:=B jO (G (I (F lQ))) Gw (rootFree_reqMono (H (I (F lQ))) Gx)
lemma GB:T kq ac 10 jK:=B j9 (F (I (F lQ))) Gy Gz
lemma GC:T kq ac 10 []:=B jB (I (I (F lQ))) GA GB
lemma xu:X kq ac 10:=subRefuteFrom_of_rootFree GC
lemma GJ:T jF ac 11 kw:=N (I (F (H lO))) (E xu J) (by decide +kernel)
lemma GH:T jF ag 11 jP:=N (G (I (H lO))) (E xr J) (by decide +kernel)
lemma GF:T jF ae 11 jM:=N (H (I (H lO))) (E sq J) (by decide +kernel)
lemma GD:X 374867328 INP_ALL 4:=U _ (F (I (H lO))) (Y 476 wH)
lemma GE:X 15270936576 INP_ALL 4:=U _ (I (I (H lO))) (Y 1386 rg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GG:T jF INP_ALL 11 jC:=N (G (G (F lO))) (E r5 (E qg (E te (E r7 (E sG (E r9 (E rs (E r6 (E qV (E rY (E rj (E wI (E zz (E p6 (E rr (E rf (E vt (E GD (E GE J))))))))))))))))))) (by decide +kernel)
lemma GI:T jF INP_ALL 11 jM:=B kd (I (G (H lU))) GF (rootFree_reqMono (H (G (F lO))) GG)
lemma GK:T jF INP_ALL 11 jP:=B lH (H (G (H lU))) GH (rootFree_reqMono (F (G (F lO))) GI)
lemma GN:T jF INP_ALL 11 kw:=B kG (I (I (G lU))) GJ (rootFree_reqMono (I (G (F lO))) GK)
lemma GQ:T jF INP_ALL 11 kF:=B oH (I (F (I lX))) GM GN
lemma GS:T jF INP_ALL 11 jI:=B mf (F (G (H lU))) GP GQ
lemma GU:T jF INP_ALL 11 jY:=B j9 (G (G (G lL))) GR GS
lemma GW:T jF INP_ALL 11 km:=B jV (I (H (H lW))) GT GU
lemma GY:T jF INP_ALL 11 kM:=B jG (F (G (G lL))) GV GW
lemma G0:T jF INP_ALL 11 jK:=B jO (H (H (H lW))) GX GY
lemma G1:T jF INP_ALL 11 []:=B jB (F (F (H lW))) GZ G0
lemma ti:X jF INP_ALL 11:=subRefuteFrom_of_rootFree G1
lemma tq:X 51266911168 INP_ALL 11:=U _ (G (H (F lO))) (Y 4030 ti)
lemma uH:X mh ai 8:=U _ (H (H (F lO))) (Z (I (G (H lV))) wN)
lemma xv:X qM ac 5:=O (F (H (F lO))) (E sN J) (by decide +kernel)
lemma z9:X n1 ao 5:=U _ (I (H (F lO))) (Z (G (F (F lO))) xv)
lemma Aa:X ns ar 7:=O (H (F (F lO))) (E (Z (G (F (I lK))) wt) (E (Z (G (F (I lK))) z9) (E zK J))) (by decide +kernel)
lemma G3:T ju ar 8 []:=N (F (F (F lO))) (E Aa J) (by decide +kernel)
lemma tj:X o4 INP_ALL 5:=O (I (F (F lO))) (E rg J) (by decide +kernel)
lemma G2:X lA ae 4:=U _ (G (I (F lO))) (Z (F (F (H lK))) sn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G4:T ju ae 8 kJ:=N (H (I (F lO))) (E sp (E (Y 4063 yY) (E (Y 4063 tj) (E G2 (E ss (E (Y 4063 vu) J)))))) (by decide +kernel)
lemma G5:T ju ae 8 []:=B jG (H (H (G lM))) G3 G4
lemma xw:X ju ae 8:=subRefuteFrom_of_rootFree G5
lemma Ab:X ju ax 8:=U _ (F (I (F lO))) (Z (I (I (F lO))) xw)
lemma tk:X ju ai 8:=U _ (G (G (I lO))) (Z (H (G (I lO))) Ab)
lemma Ac:X 20406154432 ai 6:=U _ (F (G (I lO))) (Z (F (G (H lQ))) u9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HF:T jt aH 10 []:=N (I (G (I lO))) (E (Z (G (H (I lO))) vx) (E (Y 3067 qX) (E (Y 3067 p3) (E (Z (H (H (F lT))) uH) (E (Z (H (H (F lT))) tk) (E (Z (H (H (F lT))) Ac) J)))))) (expandR jt kK kL jo jB 7 (Rt jt kK h8 aH jo jB 38143408417 10) G8 (all_first xx (Fn jt kK kL jo jB 9) 20 G7 G6))
lemma Hq:T jt aF 10 []:=N (H (H (I lO))) (E (Z (H (H (H lX))) va) J) (by decide +kernel)
lemma Ad:X 3222024192 ac 4:=U _ (F (H (I lO))) (Z (G (H (G lP))) sN)
lemma vO:X mB ac 8:=O (I (H (I lO))) (E Ad (E rm (E ri (E sN (E (Y 4087 p6) J))))) (by decide +kernel)
lemma Hh:T ju aI 8 []:=N (G (F (I lO))) J (by decide +kernel)
lemma Ae:X oD ak 4:=U _ (H (F (I lO))) (Z (F (G (I lK))) rm)
lemma G9:X t6 aE 4:=O (F (F (I lO))) J (by decide +kernel)
lemma Af:X 7456512 au 4:=U _ (I (F (I lO))) (Z (G (I (I lO))) G9)
abbrev rz:List St:=(Rq jt kK ii ac lE jo pp 0x259659659248e3861 10).flatMap (kidsL jt jo pp 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:(Rq jt kK ii ac lE jo pp 0x259659659248e3861 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:(rz.take 34).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:((rz.drop 34).take 38).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:((rz.drop 72).take 28).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:((rz.drop 100).take 33).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:(rz.drop 133).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
abbrev oG:List St:=(Rt jt kK ip ao jo pp 0x259659659249238a1 10).flatMap (kidsL jt jo pp 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX:(Rt jt kK ip ao jo pp 0x259659659249238a1 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HW:(oG.take 40).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HV:((oG.drop 40).take 10).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HU:((oG.drop 50).take 11).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HT:((oG.drop 61).take 27).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HS:((oG.drop 88).take 17).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HR:((oG.drop 105).take 27).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HQ:((oG.drop 132).take 9).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HP:((oG.drop 141).take 10).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HO:((oG.drop 151).take 22).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HN:((oG.drop 173).take 5).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HM:((oG.drop 178).take 14).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HL:((oG.drop 192).take 9).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HK:((oG.drop 201).take 10).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HJ:(oG.drop 211).all (Fn jt kK kL jo pp 9)=true:=by decide +kernel
abbrev xE:List St:=(Rq jt kK iq aH kz jo jB 38143936609 10).flatMap (kidsL jt jo jB 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H0:(Rq jt kK iq aH kz jo jB 38143936609 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HZ:(xE.take 20).all (Fn jt kK kL jo jB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY:(xE.drop 20).all (Fn jt kK kL jo jB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:((((((((((checkNodeS ju mv mk jz nB 2275 8 ia)&&(au.all (fun a=>ak.contains a)))&&(checkNodeS ju mv mk jz 32 33 8 ib))&&(aw.all (fun a=>ae.contains a)))&&((((checkNodeS ju mv mk jz nB 2275 8 ic)&&(al.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x49f4e05215625a35e461f6606a16e2723764) t7 rd af bS))&&(chkTr (unpackSw 0x8e314545d41e3dc35a31939b2de29d25c1da19921b75d5d7) 61069066296 t7 af eB)))&&((((eB.all (fun a=>af.contains a))&&(checkNodeS qN 8858371640 52210698240 ke 32 33 6 ie))&&(chkTr (unpackSw 0x75f6647226206e16a346035f4213243e33a21530581160140d50972c71c728a2495d44d3595555) qO qN ac cQ))&&(cQ.all (fun a=>af.contains a))))&&((((chkTr (unpackSw od) pY qO ad cR)&&(cR.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x3d744531d38b3630d514310b01b0890615535db59d4995074df6d974768a6622c91e485f8e1) xW rd ad bS))&&(chkTr (unpackSw v4) 5592384 xW ad cS)))&&(((((((cS.all (fun a=>ad.contains a))&&(checkNodeS ju mv mk jz nB 2273 8 ig))&&(ad.all (fun a=>a==kG||al.contains a)))&&(ks.all (fun r=>pG.contains r)))&&((((ad.all (fun a=>a==kd||aw.contains a))&&(kA.all (fun r=>rh.contains r)))&&(ad.all (fun a=>a==oH||au.contains a)))&&(ad.all (fun a=>a==lH||aI.contains a))))&&((((chkTr (unpackSw 0x4c35495a148f5db7c584b7918dd1c41902dc34145915a) ju ju ac bV)&&(bV.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x4ce50f55058d4915d289f1ce20f25029118d2d240d101719) 7518056448 l8 INP_ALL bW))&&(checkNodeS jt kK kL jo pp 0x259659659248e3861 10 ii)))&&((((chkTr (unpackSw jR) jt jt ak eC)&&(eC.all (fun a=>ac.contains a)))&&(checkNodeS mK 10740582144 21479661696 jz 32 32 9 ij))&&(chkTr (unpackSw 0x5a35e45215624a04df18861a00230e) 19332072576 lj ae aR))))&&(((((((chkTr (unpackSw 0x4e252355f5a14a05e47ca80b8478897888cc20b3443853c14033024460410c165c69d6d9) q8 oB ae aP)&&(chkTr (unpackSw 0x4e252355f5a14a05e47d081184d88f78e8d21ce21125028f18d2d23443853c14033024460410850c165c69d6d9) q5 oB ae aP))&&(chkTr (unpackSw 0x4e251f5645a14a05e37e482486389f1d020d25228f18e2d13443813c640330244504508400665c6996de71961e) np l7 ae aQ))&&(chkTr (unpackSw 0x4df5225645a14a05e37cd81085288f78e8d11cd21124f29218e2d03413843c64033024450410840c610665969c6de71e) mM nr ae cH))&&((((checkNodeS mK 10740582144 21479661696 jz lv 0x8618a4924922 9 ik)&&(checkNodeS jt kK kL jo nB 2081 10 il))&&(aG.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8d77cb82378589d8511530470851190cd75464868b6077086ce2d81d82171932942525d54d754f44f34f391) 4981952 l9 ai aW)))&&((((checkNodeS jt kK kL jo k8 2582962640995 10 im)&&(ai.all (fun a=>a==kG||aG.contains a)))&&(ai.all (fun a=>a==kd||bQ.contains a)))&&(ai.all (fun a=>a==oH||aA.contains a))))&&((((ai.all (fun a=>a==lH||aH.contains a))&&(chkTr (unpackSw jR) jt jt ax eD))&&(eD.all (fun a=>ai.contains a)))&&(chkTr (unpackSw jS) ju ju ao bV))))&&(((((((chkTr (unpackSw o0) lc ng INP_ALL c6)&&(checkNodeS 15036056448 10740564736 4295491712 pA 32 32 4 io))&&(chkTr (unpackSw jS) 6657600 oV INP_ALL dc))&&(checkNodeS jt kK kL jo pp 0x259659659249238a1 10 ip))&&((((checkNodeS jt kK kL jo jB 38143936609 10 iq)&&(chkTr (unpackSw mA) mB mz ad bT))&&(chkTr (unpackSw 0x4c850a54958748b5cc7ce81084f88d7918d208410169c719) qP ns aI eE))&&(eE.all (fun a=>ar.contains a))))&&((((checkNodeS jt kK kL jo nz 145569 10 ir)&&(chkTr (unpackSw jS) ju ju ag cO))&&(chkTr (unpackSw 0x4cb50a54958748c5c87d181084f88d7928ce1c728c34d41204508410100665d69c71961e) 16110121920 qB ag cs))&&(chkTr (unpackSw jS) pY o4 INP_ALL it)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Hf:T ju au 8 oZ:=N (G (G (G lY))) (E (Z (H (G (G lY))) Ae) (E Af J)) (by decide +kernel)
lemma Hd:T ju aw 8 on:=N (F (G (G lY))) (E (Z (I (G (G lY))) ss) J) (by decide +kernel)
lemma Hb:T ju al 8 kA:=N (G (H (G lY))) (E (Z (H (H (G lY))) vL) (E (Z (H (F (I lM))) rm) J)) (by decide +kernel)
lemma vM:X t7 af 4:=U _ (F (H (G lY))) (Z (F (G (I lN))) vJ)
lemma Ha:X 61069066296 af 4:=U _ (I (H (G lY))) (Z (G (F (G lY))) vM)
lemma Ag:X qN af 6:=O (H (F (G lY))) (E Ha J) (by decide +kernel)
lemma vN:X qO ac 6:=U _ (F (F (G lY))) (Z (I (F (G lY))) Ag)
lemma sI:X pY ad 6:=U _ (G (I (G lY))) (Z (H (I (G lY))) vN)
lemma xy:X xW ad 4:=U _ (F (I (G lY))) (Z (F (G (I lN))) vJ)
lemma tm:X 5592384 ad 4:=U _ (I (I (G lY))) (Z (G (G (H lY))) xy)
lemma Hc:T ju ad 8 ks:=N (H (G (H lY))) (E sI (E tm J)) (by decide +kernel)
lemma He:T ju ad 8 kA:=B kG (F (G (H lY))) Hb (rootFree_reqMono (I (G (H lY))) Hc)
lemma Hg:T ju ad 8 on:=B kd (G (H (H lY))) Hd (rootFree_reqMono (H (H (H lY))) He)
lemma Hi:T ju ad 8 oZ:=B oH (F (H (H lY))) Hf Hg
lemma Hj:T ju ad 8 []:=B lH (I (H (H lY))) Hh Hi
lemma ry:X ju ad 8:=subRefuteFrom_of_rootFree Hj
lemma xz:X ju ac 8:=U _ (G (F (H lY))) (Z (H (F (H lY))) ry)
lemma sc:X 7518056448 INP_ALL 5:=U _ (F (F (H lY))) (Y 1450 p6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:T jt ac 10 lE:=N (I (F (H lY))) (E vO (E xz (E (Y 4087 p3) (E vN (E (Y 4087 p6) (E (Y 4087 sc) (E sV (E sS (E sT (E rm (E xc J))))))))))) (expandR jt kK kL jo pp 7 (Rq jt kK ii ac lE jo pp 0x259659659248e3861 10) Hp (all_first rz (Fn jt kK kL jo pp 9) 34 Ho (all_next rz (Fn jt kK kL jo pp 9) 34 38 Hn (all_next rz (Fn jt kK kL jo pp 9) 72 28 Hm (all_next rz (Fn jt kK kL jo pp 9) 100 33 Hl Hk)))))
lemma Hs:T jt ac 10 []:=B j9 (F (I (F lQ))) Hq Hr
lemma uI:X jt ac 10:=subRefuteFrom_of_rootFree Hs
lemma vQ:X jt ak 10:=U _ (G (I (H lY))) (Z (H (I (H lY))) uI)
lemma HD:T jt aA 10 oZ:=rootFree_of_subRefuteFrom _ (Z (I (G (F lW))) vQ)
lemma Hw:T mK ar 9 []:=N (F (I (H lY))) (E zL J) (by decide +kernel)
lemma Ht:X 19332072576 ae 4:=U _ (I (I (H lY))) (Z (I (G (I lP))) ri)
lemma Hu:X q8 ae 4:=U _ (G (G (F lY))) (Z (I (F (G lP))) rV)
lemma Hv:X q5 ae 4:=U _ (H (G (F lY))) (Z (I (F (G lP))) rV)
lemma xA:X np ae 6:=U _ (F (G (F lY))) (Z (G (H (F lP))) re)
lemma Ah:X mM ae 7:=U _ (I (G (F lY))) (Z (I (I (G lL))) vE)
lemma Hx:T mK ae 9 kJ:=N (G (H (F lY))) (E rl (E Ht (E sp (E Hu (E Hv (E xA (E Ah (E wE J)))))))) (by decide +kernel)
lemma Hy:T mK ae 9 []:=B jG (H (H (G lM))) Hw Hx
lemma Ai:X mK ae 9:=subRefuteFrom_of_rootFree Hy
lemma xB:X jt ae 10:=O (H (H (F lY))) (E vn (E Ai J)) (by decide +kernel)
lemma HB:T jt bQ 10 on:=rootFree_of_subRefuteFrom _ (Z (G (G (I lL))) xB)
lemma Hz:T jt aG 10 kA:=rootFree_of_subRefuteFrom _ (Z (F (H (F lY))) uI)
lemma Aj:X 4981952 ai 4:=U _ (I (H (F lY))) (Z (F (G (G lQ))) sh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HA:T jt ai 10 ks:=N (G (F (F lY))) (E (Y 3071 p3) (E uH (E tk (E (Y 3071 qX) (E (Y 3071 p6) (E xn (E Aj J))))))) (by decide +kernel)
lemma HC:T jt ai 10 kA:=B kG (H (F (F lY))) Hz (rootFree_reqMono (I (G (H lY))) HA)
lemma HE:T jt ai 10 on:=B kd (F (F (F lY))) HB (rootFree_reqMono (H (H (H lY))) HC)
lemma HG:T jt ai 10 oZ:=B oH (I (F (F lY))) HD HE
lemma HH:T jt ai 10 []:=B lH (G (I (F lY))) HF HG
lemma Ak:X jt ai 10:=subRefuteFrom_of_rootFree HH
lemma I2:T jt ak 10 []:=rootFree_of_subRefuteFrom _ vQ
lemma I0:T jt ae 10 v5:=rootFree_of_subRefuteFrom _ xB
lemma IY:T jt ac 10 pH:=rootFree_of_subRefuteFrom _ uI
lemma HI:X jt ax 10:=U _ (H (I (F lY))) (Z (F (I (F lY))) Ak)
lemma IW:T jt ax 10 kI:=rootFree_of_subRefuteFrom _ HI
lemma xC:X ju ao 8:=U _ (I (I (F lY))) (Z (H (F (H lY))) ry)
lemma uJ:X lc INP_ALL 5:=U _ (G (G (I lY))) (Y 940 rW)
lemma uK:X 15036056448 INP_ALL 4:=O (H (G (I lY))) (E yu J) (by decide +kernel)
lemma sd:X 6657600 INP_ALL 4:=U _ (F (G (I lY))) (Y 1386 rg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xD:X jt ao 10:=O (I (G (I lY))) (E xC (E (Y 3583 q1) (E (Y 3583 s6) (E (Y 3583 rW) (E z9 (E (Y 3583 uJ) (E (Y 3583 rr) (E (Y 3583 sx) (E (Y 3583 uK) (E (Y 3583 sd) (E wt J))))))))))) (expandR jt kK kL jo pp 7 (Rt jt kK ip ao jo pp 0x259659659249238a1 10) HX (all_first oG (Fn jt kK kL jo pp 9) 40 HW (all_next oG (Fn jt kK kL jo pp 9) 40 10 HV (all_next oG (Fn jt kK kL jo pp 9) 50 11 HU (all_next oG (Fn jt kK kL jo pp 9) 61 27 HT (all_next oG (Fn jt kK kL jo pp 9) 88 17 HS (all_next oG (Fn jt kK kL jo pp 9) 105 27 HR (all_next oG (Fn jt kK kL jo pp 9) 132 9 HQ (all_next oG (Fn jt kK kL jo pp 9) 141 10 HP (all_next oG (Fn jt kK kL jo pp 9) 151 22 HO (all_next oG (Fn jt kK kL jo pp 9) 173 5 HN (all_next oG (Fn jt kK kL jo pp 9) 178 14 HM (all_next oG (Fn jt kK kL jo pp 9) 192 9 HL (all_next oG (Fn jt kK kL jo pp 9) 201 10 HK HJ))))))))))))))
lemma Ig:T jt ap 10 kU:=rootFree_of_subRefuteFrom _ (Z (F (F (H lQ))) xD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:T jt aH 10 kz:=N (G (H (I lY))) (E (Z (H (H (F lT))) tk) (E (Z (H (H (F lT))) uH) (E (Y 3067 qX) (E (Y 3067 p3) (E (Z (G (H (I lO))) vx) (E (Z (H (H (F lT))) Ac) J)))))) (expandR jt kK kL jo jB 7 (Rq jt kK iq aH kz jo jB 38143936609 10) H0 (all_first xE (Fn jt kK kL jo jB 9) 20 HZ HY))
lemma Ib:T jt aZ 10 kh:=N (H (H (I lO))) (E (Z (I (H (I lT))) va) J) (by decide +kernel)
lemma tn:X mB ad 8:=U _ (H (H (I lY))) (Z (I (H (I lN))) vK)
lemma H1:X qP aI 7:=U _ (F (H (I lY))) (Z (I (H (I lY))) Aa)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H9:T jt aI 10 j8:=N (G (F (I lY))) (E (Z (G (I (F lT))) tn) (E H1 (E (Z (G (I (F lT))) sI) J))) (by decide +kernel)
lemma Al:X ju ag 8:=U _ (H (F (I lY))) (Z (I (I (F lO))) xw)
lemma H6:X 16110121920 ag 8:=U _ (F (F (I lY))) (Z (H (I (F lU))) wK)
lemma H7:X pY INP_ALL 5:=U _ (I (F (I lY))) (Y 1898 tj)
abbrev uL:List St:=(Rq jt kK iu ag kr jo oF 0x269a59659249238e1861 10).flatMap (kidsL jt jo oF 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H5:(Rq jt kK iu ag kr jo oF 0x269a59659249238e1861 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H4:(uL.take 20).all (Fn jt kK kL jo oF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H3:((uL.drop 20).take 24).all (Fn jt kK kL jo oF 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H2:(uL.drop 44).all (Fn jt kK kL jo oF 9)=true:=by decide +kernel
abbrev pK:List St:=(Rq jt kK iB INP_ALL kk jo qW 0x218e59649248a59659648e3924 10).flatMap (kidsL jt jo qW 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IK:(Rq jt kK iB INP_ALL kk jo qW 0x218e59649248a59659648e3924 10).all (fun s=>!isGoalW kK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IJ:(pK.take 7).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma II:((pK.drop 7).take 2).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IH:((pK.drop 9).take 3).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IG:((pK.drop 12).take 17).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IF:((pK.drop 29).take 3).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IE:((pK.drop 32).take 8).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IC:((pK.drop 40).take 12).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IB:((pK.drop 52).take 1).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IA:((pK.drop 53).take 33).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:(pK.drop 86).all (Fn jt kK kL jo qW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:((((((((((checkNodeS 2929344 2359808 569536 pA 0 0 3 [])&&(checkNodeS 6923904 2098688 4825216 pA 0 0 3 []))&&(checkNodeS jt kK kL jo oF 0x269a59659249238e1861 10 iu))&&(kr.all (fun r=>[jV,oH,kG,kd,jL,j9,jG,jO].contains r)))&&((((j8.all (fun r=>[j9,oH,kG,kd,jL,jG,jO].contains r))&&(kh.all (fun r=>[jO,oH,kG,kd,jL,jG].contains r)))&&(kz.all (fun r=>[jG,oH,kG,kd,jL].contains r)))&&(chkTr (unpackSw 0x4cf5495a14835db7d184b7858dd1d01842dc34d3833c440530145905909b0dc11d00615e65e) my lz ad cA)))&&((((chkTr (unpackSw 0x50954a4c810189f58729371940d5cc) q3 m6 ad bt)&&(chkTr (unpackSw 0x50f20f68f5502506d04ce1ce64e59129171148d18d60d5d22d2752) qo m6 ad bt))&&(checkNodeS jt kK kL jo mn 0x259649238e2861 10 iv))&&(checkNodeS jt kK kL jo k8 2578650909025 10 iw)))&&((((chkTr (unpackSw 0x46235c38a3044167de80c7868987466596c46876017131c71832950411144d3) qQ Bf INP_ALL ix)&&(checkNodeS qP 8589952768 22548680768 ke 32 32 5 iy))&&(checkNodeS ju mv mk jz 32 34 8 iz))&&(checkNodeS ju mv mk jz lI 9320675 8 iA)))&&(((((((j7.all (fun r=>[jO,lH,kG,kd,jL,jV,jG].contains r))&&(kX.all (fun r=>[kd,kG,jL,jV,jG].contains r)))&&(checkNodeS jt kK kL jo qW 0x218e59649248a59659648e3924 10 iB))&&(kk.all (fun r=>[jO,oH,lH,kG,kd,jL,j9,jV,jG].contains r)))&&((((jW.all (fun r=>[j9,oH,lH,kG,kd,jL,jV,jG].contains r))&&(kb.all (fun r=>[jV,oH,lH,kG,kd,jL,jG].contains r)))&&(kV.all (fun r=>[jG,oH,lH,kG,kd,jL].contains r)))&&(lu.all (fun r=>[lH,oH,kG,kd,jL].contains r))))&&((((kU.all (fun r=>[jL,oH,kG,kd].contains r))&&(kI.all (fun r=>[kG,oH,kd].contains r)))&&(pH.all (fun r=>[kd,oH].contains r)))&&(chkTr (unpackSw oz) 65514495808 jt INP_ALL eF)))&&((((chkTr (unpackSw 0x35438246041a3143c87d78058e389d79a84b4d55035c559b48254904908414b11c0080ca65c68b75d60b6cc1c918a) 64424759040 qv ar co)&&(checkNodeS k9 10737567488 55834683520 kO 32 32 9 iC))&&(checkNodeS k9 10737567488 55834683520 kO 32 32 9 di))&&(chkTr (unpackSw 0x50255a5884a05ce8018598878cd20525d2d13863de0db) mZ k9 ax eG))))&&(((((((eG.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x9b39501e18c6063187a449211d4170dc3d605a354) mZ mZ an eH))&&(eH.all (fun a=>ax.contains a)))&&(checkNodeS kH pm pn jo 32 32 10 eI))&&((((chkTr (unpackSw j0) qf kv ai cG)&&(chkTr (unpackSw j0) rO pf ad cm))&&(checkNodeS lg rP rQ jq 32 32 9 iD))&&(chkTr (unpackSw 0x3d80d55538536d725438650180168520231e00549979761d19a42489d2a05de8de2ce4da7da) rM nD ay eJ)))&&((((eJ.all (fun a=>ap.contains a))&&(checkNodeS lg rP rQ jq 32 32 9 iE))&&(chkTr (unpackSw 0x54b5d149d4e35056c774d65f6812492852cf1811e12033cf3643860c3062861) pf pl ax aV))&&(checkNodeS lg rP rQ jq 32 32 9 cT)))&&((((chkTr (unpackSw 0x3928244c25065c358548154469e20c) oX ng INP_ALL c6)&&(chkTr (unpackSw nL) os oX INP_ALL iF))&&(chkTr (unpackSw p5) p8 os INP_ALL iG))&&(chkTr (unpackSw 0x6c47416836426067053d64533953543184172562d82151d41932975d38df) p9 p8 INP_ALL iH))))&&(((((((chkTr (unpackSw 0x170540950d611315818b31161d7a3) m4 m4 ac aO)&&(chkTr (unpackSw 0x2852c62032441811c28858c68038447817c2) rR nF ac cJ))&&(checkNodeS lg rP rQ jq mn 9999272889170210 9 iI))&&(ms.all (fun r=>[jB,jV].contains r)))&&((((chkTr (unpackSw j0) lg lg ai eK)&&(eK.all (fun a=>ac.contains a)))&&(checkNodeS kH pm pn jo nB nB 10 iJ))&&(chkTr (unpackSw ps) pl rO ad cU)))&&((((cU.all (fun a=>ad.contains a))&&(checkNodeS kH pm pn jo nB A0 10 iK))&&(checkNodeS kH pm pn jo 32 33 10 cT))&&(checkNodeS kH pm pn jo 32 32 10 iL)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma H8:X 2929344 INP_ALL 3:=O (G (G (G lZ))) J (by decide +kernel)
lemma Am:X 6923904 INP_ALL 3:=O (H (G (G lZ))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:T jt ag 10 kr:=N (F (G (G lZ))) (E vx (E Al (E H6 (E zd (E ze (E (Y 4091 H7) (E (Y 4091 qX) (E (Y 4091 sc) (E (Y 4091 sd) (E sn (E uq (E (Y 4091 H8) (E (Y 4091 Am) J))))))))))))) (expandR jt kK kL jo oF 7 (Rq jt kK iu ag kr jo oF 0x269a59659249238e1861 10) H5 (all_first uL (Fn jt kK kL jo oF 9) 20 H4 (all_next uL (Fn jt kK kL jo oF 9) 20 24 H3 H2)))
lemma Ic:T jt ag 10 j8:=B jV (G (H (G lV))) H9 (rootFree_reqMono (I (G (G lZ))) Ia)
lemma If:T jt ag 10 kh:=B j9 (I (G (G lV))) Ib (rootFree_reqMono (G (H (G lZ))) Ic)
lemma Ih:T jt ag 10 kz:=B jO (F (H (G lV))) Ie (rootFree_reqMono (H (H (G lZ))) If)
lemma IU:T jt ag 10 kU:=B jG (H (H (G lV))) Ig (rootFree_reqMono (F (H (G lZ))) Ih)
lemma IS:T jt ao 10 lu:=rootFree_of_subRefuteFrom _ xD
lemma uM:X my ad 7:=U _ (I (H (G lZ))) (Z (I (G (I lV))) sl)
lemma vR:X q3 ad 4:=U _ (G (F (G lZ))) (Z (G (F (G lP))) rU)
lemma An:X qo ad 4:=U _ (H (F (G lZ))) (Z (G (F (G lP))) rU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ao:X jt ad 10:=O (F (F (G lZ))) (E tn (E ry (E uM (E sI (E th (E (Y 3839 qX) (E (Y 3839 sc) (E vR (E An J))))))))) (by decide +kernel)
lemma IQ:T jt ad 10 kV:=rootFree_of_subRefuteFrom _ Ao
lemma IN:T jt ah 10 kb:=N (H (H (I lO))) (E va J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IL:T jt ai 10 jW:=N (I (F (G lZ))) (E uH (E Aj (E (Y 3071 qX) (E (Y 3071 p6) (E (Y 3071 p3) (E tk (E xn J))))))) (by decide +kernel)
lemma xF:X qQ INP_ALL 4:=U _ (G (I (G lZ))) (Y 2838 zX)
lemma Iw:T ju ao 8 []:=rootFree_of_subRefuteFrom _ xC
lemma Iu:T ju ad 8 kJ:=rootFree_of_subRefuteFrom _ ry
lemma Is:T ju ax 8 rN:=rootFree_of_subRefuteFrom _ Ab
lemma Iq:T ju ac 8 pI:=rootFree_of_subRefuteFrom _ xz
lemma Io:T ju ae 8 oA:=rootFree_of_subRefuteFrom _ xw
lemma Im:T ju ag 8 kX:=rootFree_of_subRefuteFrom _ Al
lemma Ik:T ju ai 8 mW:=rootFree_of_subRefuteFrom _ tk
lemma uN:X qP INP_ALL 5:=O (H (I (G lZ))) (E xF J) (by decide +kernel)
lemma Ii:T ju ak 8 j7:=N (F (I (G lZ))) (E (Y 4093 uN) J) (by decide +kernel)
lemma Ij:T ju INP_ALL 8 lF:=N (I (I (G lZ))) (E sd (E rg (E xF (E r4 J)))) (by decide +kernel)
lemma Il:T ju INP_ALL 8 j7:=B oH (I (F (I lX))) Ii Ij
lemma In:T ju INP_ALL 8 mW:=B jO (H (H (H lW))) Ik (rootFree_reqMono (G (G (H lZ))) Il)
lemma Ip:T ju INP_ALL 8 kX:=B lH (H (G (H lU))) Im In
lemma Ir:T ju INP_ALL 8 oA:=B kd (I (G (H lU))) Io (rootFree_reqMono (H (G (H lZ))) Ip)
lemma It:T ju INP_ALL 8 pI:=B kG (I (I (G lU))) Iq Ir
lemma Iv:T ju INP_ALL 8 rN:=B jL (H (F (H lW))) Is It
lemma Ix:T ju INP_ALL 8 kJ:=B jV (I (H (H lW))) Iu Iv
lemma Iy:T ju INP_ALL 8 []:=B jG (F (G (G lL))) Iw Ix
lemma xG:X ju INP_ALL 8:=subRefuteFrom_of_rootFree Iy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IM:T jt INP_ALL 10 kk:=N (F (G (H lZ))) (E rW (E p6 (E p3 (E s6 (E qX (E rg (E rr (E sx (E sd (E q1 (E sc (E uJ (E si (E xF (E r4 (E rq (E xG J))))))))))))))))) (expandR jt kK kL jo qW 7 (Rq jt kK iB INP_ALL kk jo qW 0x218e59649248a59659648e3924 10) IK (all_first pK (Fn jt kK kL jo qW 9) 7 IJ (all_next pK (Fn jt kK kL jo qW 9) 7 2 II (all_next pK (Fn jt kK kL jo qW 9) 9 3 IH (all_next pK (Fn jt kK kL jo qW 9) 12 17 IG (all_next pK (Fn jt kK kL jo qW 9) 29 3 IF (all_next pK (Fn jt kK kL jo qW 9) 32 8 IE (all_next pK (Fn jt kK kL jo qW 9) 40 12 IC (all_next pK (Fn jt kK kL jo qW 9) 52 1 IB (all_next pK (Fn jt kK kL jo qW 9) 53 33 IA Iz))))))))))
lemma IP:T jt INP_ALL 10 jW:=B jO (H (H (H lW))) IL (rootFree_reqMono (I (G (H lZ))) IM)
lemma IR:T jt INP_ALL 10 kb:=B j9 (G (G (G lL))) IN (rootFree_reqMono (G (H (H lZ))) IP)
lemma IT:T jt INP_ALL 10 kV:=B jV (I (H (H lW))) IQ (rootFree_reqMono (H (H (H lZ))) IR)
lemma IV:T jt INP_ALL 10 lu:=B jG (F (G (G lL))) IS (rootFree_reqMono (F (H (H lZ))) IT)
lemma IX:T jt INP_ALL 10 kU:=B lH (H (G (H lU))) IU (rootFree_reqMono (I (H (H lZ))) IV)
lemma IZ:T jt INP_ALL 10 kI:=B jL (H (F (H lW))) IW (rootFree_reqMono (G (F (H lZ))) IX)
lemma I1:T jt INP_ALL 10 pH:=B kG (I (I (G lU))) IY (rootFree_reqMono (H (F (H lZ))) IZ)
lemma I3:T jt INP_ALL 10 v5:=B kd (I (G (H lU))) I0 (rootFree_reqMono (F (F (H lZ))) I1)
lemma I4:T jt INP_ALL 10 []:=B oH (I (F (I lX))) I2 I3
lemma uO:X jt INP_ALL 10:=subRefuteFrom_of_rootFree I4
lemma q2:X 65514495808 INP_ALL 10:=U _ (I (F (H lZ))) (Y 2030 uO)
lemma I5:X 64424759040 ar 8:=U _ (G (I (H lZ))) (Z (H (H (H lT))) yO)
lemma I6:T k9 ar 9 []:=N (H (I (H lZ))) (E I5 J) (by decide +kernel)
lemma I7:T k9 ae 9 kJ:=N (F (I (H lZ))) (E sq J) (by decide +kernel)
lemma I8:T k9 ae 9 []:=B jG (H (H (G lM))) I6 I7
lemma I9:X k9 ae 9:=subRefuteFrom_of_rootFree I8
lemma Ap:X mZ ax 9:=U _ (I (I (H lZ))) (Z (G (G (F lZ))) I9)
lemma Ja:X mZ an 9:=U _ (H (G (F lZ))) (Z (F (G (F lZ))) Ap)
lemma Jv:T kH an 10 []:=N (I (G (F lZ))) (E Ja J) (by decide +kernel)
lemma Jt:T kH ax 10 jK:=N (I (G (F lZ))) (E Ap J) (by decide +kernel)
lemma Jl:X qf ai 9:=U _ (G (H (F lZ))) (Z (G (F (I lW))) w5)
lemma uQ:X rO ad 8:=U _ (H (H (F lZ))) (Z (I (F (F lK))) up)
lemma Ji:T lg al 9 []:=N (F (H (F lZ))) (E (Z (H (H (G lY))) uQ) J) (by decide +kernel)
lemma Jb:X rM ay 8:=U _ (I (H (F lZ))) (Z (G (F (F lZ))) wi)
lemma Jg:T lg ay 9 nC:=N (H (F (F lZ))) (E Jb J) (by decide +kernel)
lemma xH:X pf ax 8:=U _ (F (F (F lZ))) (Z (I (G (H lX))) w9)
lemma Je:T lg aq 9 ms:=N (I (F (F lZ))) (E (Z (F (H (H lX))) xH) J) (by decide +kernel)
lemma xI:X oX INP_ALL 5:=U _ (G (I (F lZ))) (Y 940 rW)
lemma Jc:X os INP_ALL 5:=U _ (H (I (F lZ))) (Y 2725 xI)
lemma Jd:X p8 INP_ALL 5:=U _ (F (I (F lZ))) (Y 2637 Jc)
lemma Aq:X p9 INP_ALL 5:=U _ (I (I (F lZ))) (Y 3157 Jd)
lemma Ar:X m4 ac 4:=U _ (G (G (I lZ))) (Z (F (H (G lK))) rk)
lemma As:X rR ac 4:=U _ (H (G (I lZ))) (Z (F (F (H lM))) xm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jf:T lg ac 9 jD:=N (F (G (I lZ))) (E v8 (E vD (E (Y 4087 Aq) (E Ar (E As (E wn (E v7 (E (Y 4087 uC) (E (Y 4087 zk) J))))))))) (by decide +kernel)
lemma Jh:T lg ac 9 ms:=B jL (I (H (I lP))) Je Jf
lemma Jj:T lg ac 9 nC:=B jB (I (I (F lQ))) Jg (rootFree_reqMono (I (G (I lZ))) Jh)
lemma Jk:T lg ac 9 []:=B jV (H (G (G lK))) Ji Jj
lemma At:X lg ac 9:=subRefuteFrom_of_rootFree Jk
lemma Au:X lg ai 9:=U _ (G (H (I lZ))) (Z (H (H (I lZ))) At)
lemma Jr:T kH ai 10 jQ:=N (F (H (I lZ))) (E Jl (E Au J)) (by decide +kernel)
lemma Jm:X pl ad 8:=U _ (I (H (I lZ))) (Z (G (F (I lZ))) uQ)
lemma Jp:T kH ad 10 k6:=N (H (F (I lZ))) (E Jm (E uQ J)) (by decide +kernel)
lemma Jn:T kH af 10 kD:=N (F (F (I lZ))) (E up J) (by decide +kernel)
lemma Jo:T kH INP_ALL 10 jT:=N (I (F (I lZ))) (E rx J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:((((((((((kD.all (fun r=>[jV,jL,jO,jB].contains r))&&(k6.all (fun r=>[jO,jL,jB].contains r)))&&(chkTr (unpackSw j0) 1039650877 kH INP_ALL iM))&&(checkNodeS j4 nH nI jq 32 32 9 cT))&&((((chkTr (unpackSw 0x54950a48b5874c85cc6db61d8617a33cf3110c3005) mo m2 al bn)&&(checkNodeS j4 nH nI jq 32 33 9 dl))&&(chkTr (unpackSw 0x39a44e4143603c230881e8e089884678c75a7156c36095d454548b2c8241142) 903089472 qE INP_ALL d8))&&(checkNodeS j4 nH nI jq oF 0x228e2924924924924921 9 iN)))&&((((kY.all (fun r=>[jV,jL].contains r))&&(chkTr (unpackSw j0) rS j4 ai eL))&&(eL.all (fun a=>ac.contains a)))&&(checkNodeS 528347167 288636956 239710211 jo 32 32 10 iO)))&&((((chkTr (unpackSw tM) 33294250015 jt INP_ALL eF)&&(chkTr (unpackSw j0) 1056694334 j5 INP_ALL iP))&&(chkTr (unpackSw 0x20468138680250519c31e79a49d2964188942d08ce848) kv qf INP_ALL iQ))&&(chkTr (unpackSw 0x3a044e41a3543c83028e089b7d58497836957547146586cc6065095c858c4d654a4842c828a185142102044) qs lA ah bi)))&&(((((((chkTr (unpackSw 0x4c864848b7a361719d00531151d82368b2170853915cc74c54a6ca) n3 lx ah a9)&&(chkTr (unpackSw 0x88e79a8088428d431d38b3c545719b2432d56c1753156) np np ah bk))&&(bk.all (fun a=>ae.contains a)))&&(checkNodeS mG 10737436416 21474943104 js lI 8796387 8 iR))&&((((a2.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x38640c35e3d83248018877d985368574c70b64b6d76075025cc5884cb54b4872032c62831c5242181084102) 630458725 mG bo eM))&&(eM.all (fun a=>a2.contains a)))&&(checkNodeS j4 nH nI jq 32 32 9 iS)))&&((((chkTr (unpackSw tR) mo m2 au bn)&&(aC.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x9501718b61d3117a34851580d6054) rR mq ad aU))&&(chkTr (unpackSw ps) pk pc ad bj)))&&((((chkTr (unpackSw ps) tP mq ad aU)&&(chkTr (unpackSw 0x6de75b3cc44938a34830740b0c61432492c95585d58648e1) 620759397 rC INP_ALL dF))&&(chkTr (unpackSw 0x9521501718561d3117a348b10b2971582d80d62560541d4) nF mq ad aU))&&(checkNodeS j4 nH nI jq k8 2375713704228 9 iT))))&&(((((((ad.all (fun a=>a==63||aC.contains a))&&(nK.all (fun r=>[kG,oH,mf].contains r)))&&(ad.all (fun a=>a==mf||bo.contains a)))&&(chkTr (unpackSw mP) j4 j4 ai cV))&&((((cV.all (fun a=>ad.contains a))&&(chkTr (unpackSw jR) qK oY ak bN))&&(checkNodeS ka rc qL jq mC 562968738 8 iU))&&(checkNodeS ka rc qL jq mC 596519074 8 iV)))&&((((chkTr (unpackSw pW) qJ n2 INP_ALL dT)&&(checkNodeS ka rc qL jq lv 0x8628a28a28a2 8 iW))&&(mu.all (fun r=>[kG,oH].contains r)))&&(chkTr (unpackSw nx) lf ka INP_ALL eN)))&&((((chkTr (unpackSw 0x3d745d30538b3630d315908705f5dc50a4e268c6641e1) 1022607360 m1 ai bq)&&(chkTr (unpackSw 0x8cc89884c7d278681e14a1160cc05000c09c44b4173d835731639d2c72931d62197567146d3657618697595) rb nt ao cW))&&(cW.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x3d10c555d8576e324b51b81b4997995a389d5de8de4da7da) 956538432 rb ai eO))))&&(((((((eO.all (fun a=>ao.contains a))&&(checkNodeS js mi mj jr jp 0x279e79e79e79e79e79a69a69a69a69a59659659659659659659659659659659249249249249249238e38e38e38a28a2 14 iX))&&(chkTr (unpackSw 0x4605e316275f2e14141167132953c26c124331a19b1cf) t8 qt ar bp))&&(bp.all (fun a=>aD.contains a)))&&((((chkKill t8 11 14 ar)&&(chkKill kT 11 14 dm))&&(dm.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x4c17c26451c304434649978561d19b01c31e51d81c69721d09639889670b10a40c5ca8c47562dc1624440d0) ka j4 ac cV)))&&((((chkTr (unpackSw 0x4c25035445814855c689f1c22032442851812c63423833c4401305446719) lf ka af cX)&&(cX.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x55578d8918d284f7ce8106db0c3249) rS lf INP_ALL iY))&&(chkTr (unpackSw 0x4dc7d91db05e35d4a21a102432350482469e2030863855902851125ca2c6244) 31146233885 ju af bV)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Jq:T kH INP_ALL 10 kD:=B 63 (I (F (I lU))) Jn Jo
lemma Js:T kH INP_ALL 10 k6:=B jV (I (H (H lW))) Jp (rootFree_reqMono (G (G (G l3))) Jq)
lemma Ju:T kH INP_ALL 10 jQ:=B jO (H (H (H lW))) Jr (rootFree_reqMono (H (G (G l3))) Js)
lemma Jw:T kH INP_ALL 10 jK:=B jL (H (F (H lW))) Jt Ju
lemma Jx:T kH INP_ALL 10 []:=B jB (F (F (H lW))) Jv Jw
lemma sJ:X kH INP_ALL 10:=subRefuteFrom_of_rootFree Jx
lemma uR:X 1039650877 INP_ALL 10:=U _ (F (G (G l3))) (Y 3423 sJ)
lemma JB:T j4 aq 9 []:=N (I (G (G l3))) (E (Z (F (H (H lX))) xH) J) (by decide +kernel)
lemma Av:X mo al 7:=U _ (G (H (G l3))) (Z (F (H (H lM))) xl)
lemma Jz:T j4 al 9 lk:=N (H (H (G l3))) (E Av J) (by decide +kernel)
lemma Jy:X 903089472 INP_ALL 6:=U _ (F (H (G l3))) (Y 1402 sy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JA:T j4 ac 9 kY:=N (I (H (G l3))) (E vE (E wn (E wp (E xe (E As (E xm (E vD (E v9 (E Ar (E rm (E re (E (Y 4087 Aq) (E (Y 4087 Jy) J))))))))))))) (by decide +kernel)
lemma JC:T j4 ac 9 lk:=B jV (H (G (G lK))) Jz (rootFree_reqMono (G (F (G l3))) JA)
lemma JD:T j4 ac 9 []:=B jL (I (H (I lP))) JB JC
lemma Aw:X j4 ac 9:=subRefuteFrom_of_rootFree JD
lemma Ax:X rS ai 9:=U _ (H (F (G l3))) (Z (F (F (G l3))) Aw)
lemma J2:X 528347167 ai 10:=O (I (F (G l3))) (E Ax J) (by decide +kernel)
lemma uS:X 33294250015 INP_ALL 10:=U _ (G (I (G l3))) (Y 2030 uO)
lemma uT:X 1056694334 INP_ALL 9:=U _ (H (I (G l3))) (Y 3439 r8)
lemma xJ:X kv INP_ALL 9:=U _ (F (I (G l3))) (Y 3422 rx)
lemma JE:X qs ah 4:=U _ (I (I (G l3))) (Z (F (F (H lK))) sn)
lemma JF:X n3 ah 4:=U _ (G (G (H l3))) (Z (G (I (G lT))) yK)
lemma JG:X np ah 6:=U _ (H (G (H l3))) (Z (F (G (H l3))) xA)
lemma JH:X mG a2 8:=O (I (G (H l3))) (E (Z (G (H (H l3))) JE) (E (Z (G (H (H l3))) JF) (E (Z (G (H (H l3))) we) (E (Z (G (H (H l3))) JG) J)))) (by decide +kernel)
lemma JI:X 630458725 bo 8:=U _ (H (H (H l3))) (Z (F (H (H l3))) JH)
lemma JU:T j4 bo 9 []:=N (I (H (H l3))) (E JI J) (by decide +kernel)
lemma JJ:X mo au 7:=U _ (G (F (H l3))) (Z (F (H (H lM))) xl)
lemma JS:T j4 au 9 sf:=N (H (H (G l3))) (E JJ J) (by decide +kernel)
lemma JQ:T j4 al 9 pZ:=N (H (H (G l3))) (E Av J) (by decide +kernel)
lemma Ay:X j4 af 9:=O (I (G (G l3))) (E up J) (by decide +kernel)
lemma JO:T j4 aC 9 nK:=rootFree_of_subRefuteFrom _ (Z (H (F (H l3))) Ay)
lemma Az:X rR ad 4:=U _ (F (F (H l3))) (Z (F (G (H lR))) rX)
lemma JK:X pk ad 4:=U _ (I (F (H l3))) (Z (F (I (G lT))) yL)
lemma JL:X tP ad 4:=U _ (G (I (H l3))) (Z (F (G (H lR))) rX)
lemma JM:X 620759397 INP_ALL 5:=U _ (H (I (H l3))) (Y 2645 vk)
lemma JN:X nF ad 4:=U _ (F (I (H l3))) (Z (F (G (H lR))) rX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JP:T j4 ad 9 qR:=N (I (I (H l3))) (E Az (E JK (E rX (E JL (E (Y 3839 JM) (E JN (E y7 J))))))) (by decide +kernel)
lemma JR:T j4 ad 9 nK:=B 63 (G (G (F l3))) JO JP
lemma JT:T j4 ad 9 pZ:=B kG (F (G (H lY))) JQ (rootFree_reqMono (H (G (F l3))) JR)
lemma JV:T j4 ad 9 sf:=B oH (F (H (H lY))) JS JT
lemma JW:T j4 ad 9 []:=B mf (F (G (F l3))) JU JV
lemma AA:X j4 ad 9:=subRefuteFrom_of_rootFree JW
lemma J3:X j4 ai 9:=U _ (I (G (F l3))) (Z (G (H (F l3))) AA)
lemma AB:X qK ak 6:=U _ (H (H (F l3))) (Z (G (F (F lV))) wS)
lemma JZ:T ka ak 8 []:=N (F (H (F l3))) (E (Y 4093 xi) (E (Y 4093 vC) (E w1 (E zN (E AB J))))) (by decide +kernel)
lemma JX:T ka ac 8 v5:=N (I (H (F l3))) (E (Y 4087 sZ) (E (Y 4087 rj) (E (Y 4087 vC) (E rm (E sQ J))))) (by decide +kernel)
lemma AC:X qJ INP_ALL 5:=U _ (G (F (F l3))) (Y 1848 rj)
lemma JY:T ka INP_ALL 8 mu:=N (H (F (F l3))) (E sZ (E AC (E xi (E rj (E tj (E vA (E vC (E sy J)))))))) (by decide +kernel)
lemma J0:T ka INP_ALL 8 v5:=B kG (I (I (G lU))) JX (rootFree_reqMono (F (F (F l3))) JY)
lemma J1:T ka INP_ALL 8 []:=B oH (I (F (I lX))) JZ J0
lemma tp:X ka INP_ALL 8:=subRefuteFrom_of_rootFree J1
lemma uU:X lf INP_ALL 8:=U _ (I (F (F l3))) (Y 1914 tp)
lemma J4:X 1022607360 ai 8:=U _ (G (I (F l3))) (Z (G (I (I lL))) xj)
lemma AD:X rb ao 7:=U _ (H (I (F l3))) (Z (F (I (F l3))) s4)
lemma AE:X 956538432 ai 7:=U _ (I (I (F l3))) (Z (G (G (I l3))) AD)
lemma Mb:T js ai 14 k7:=N (H (G (I l3))) (E (Y 3071 tf) (E (Y 3071 sK) (E (Y 3071 ti) (E (Y 3071 tq) (E wy (E Ak (E (Y 3071 q2) (E (Y 3071 sJ) (E (Y 3071 uR) (E J2 (E (Y 3071 uS) (E (Y 3071 r8) (E (Y 3071 uT) (E (Y 3071 xJ) (E w7 (E (Y 3071 rx) (E zO (E wx (E (Y 3071 s9) (E Au (E J3 (E Ax (E (Y 3071 uy) (E (Y 3071 uE) (E (Y 3071 r6) (E y9 (E uH (E (Y 3071 tp) (E (Y 3071 uU) (E (Y 3071 te) (E (Y 3071 sF) (E (Y 3071 r7) (E (Y 3071 tc) (E (Y 3071 td) (E (Y 3071 r9) (E (Y 3071 sG) (E tk (E (Y 3071 s8) (E (Y 3071 sD) (E (Y 3071 ta) (E wm (E J4 (E z7 (E (Y 3071 sE) (E (Y 3071 qV) (E (Y 3071 qg) (E (Y 3071 ru) (E (Y 3071 rv) (E (Y 3071 sC) (E (Y 3071 uC) (E (Y 3071 vF) (E AE (E (Y 3071 sy) (E (Y 3071 sB) (E (Y 3071 uz) (E (Y 3071 p3) (E (Y 3071 uu) (E (Y 3071 uw) (E (Y 3071 rq) (E (Y 3071 wL) (E (Y 3071 uv) (E (Y 3071 vv) (E (Y 3071 sv) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma J5:X t8 ar 11:=U _ (F (G (I l3))) (Z (I (G (I l3))) yH)
lemma Mc:T js ar 14 [63,oH,lH,kG,mf,jL,j9,jV,jO,jB]:=killP (G (H (I l3))) J5
lemma Md:T js dm 14 [63,oH,lH,kG,kd,jL,j9,jV,jO,jB]:=killP (H (H (I l3))) (Z (F (H (I l3))) uD)
lemma xK:X ka ac 9:=U _ (I (H (I l3))) (Z (G (H (F l3))) AA)
lemma xL:X lf af 9:=U _ (G (F (I l3))) (Z (H (F (I l3))) xK)
lemma uW:X rS INP_ALL 8:=U _ (F (F (I l3))) (Y 1913 uU)
lemma AG:X 31146233885 af 8:=U _ (I (F (I l3))) (Z (H (F (H lY))) ry)
abbrev uV:List St:=(Rt ml 8878571548 i0 aC q0 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11).flatMap (kidsL ml q0 0x820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J9:(Rt ml 8878571548 i0 aC q0 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11).all (fun s=>!isGoalW 8878571548 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J8:(uV.take 2).all (Fn ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J7:((uV.drop 2).take 5).all (Fn ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J6:(uV.drop 7).all (Fn ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev qY:List St:=(Rq ny 10739648056 i5 af lE jo 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10).flatMap (kidsL ny jo 0x820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:(Rq ny 10739648056 i5 af lE jo 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10).all (fun s=>!isGoalW 10739648056 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:(qY.take 26).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:((qY.drop 26).take 15).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:((qY.drop 41).take 14).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:((qY.drop 55).take 12).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:((qY.drop 67).take 28).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:((qY.drop 95).take 20).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:(qY.drop 115).all (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:((((((((((checkNodeS t9 8861533952 ty kO 32 32 8 iZ)&&(chkTr (unpackSw 0x4c25035445814855c689f1c22032442851812c640d101719) 14180208653 t9 af eP))&&(eP.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x39282469e51820c086) 30534647836 nl aC aX))&&((((chkTr (unpackSw nx) 357826581 mo INP_ALL ea)&&(chkTr (unpackSw 0x8e17cf80379b88985515505008401c10a0d675b64d69c7076d32c91d120a2575d64d244f390) 31138631680 qq ad cc))&&(chkTr (unpackSw 0x5445034855814c25c661d7a32442031812851c22c63c4383305401342446) 5452595205 m9 af aK))&&(chkTr (unpackSw 0x8f3a181501118b61d3237974851234171524648d80d03e285604e3607d4) 335626260 mq ad aU)))&&((((checkNodeS mE 287571968 138412032 255 0 0 3 [])&&(chkTr (unpackSw 0x4d77dd6511e304b34549579b60f1a100930351781168521d0a338b88b70b2851118de7522d215285c6d02500d0) 340869120 oC INP_ALL b6))&&(checkNodeS ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11 i0))&&(aC.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x4c850a54958748b5cc7ce81084f88d7918d21c22042432811852c608410169c719) kT ml aB bp)&&(bp.all (fun a=>aC.contains a)))&&(chkKill kT 11 14 aB))&&(chkKill jX 10 14 ap)))&&(((((((chkTr (unpackSw 0x5167ce81084f89178d8d21c22042432851812c669c) kT ml aE bp)&&(chkKill kT 11 14 aE))&&(chkTr (unpackSw jS) ml ml a1 bp))&&(chkKill ml 11 14 a1))&&((((chkTr (unpackSw 0x3423834454063013c48e35d775d2cb) 19332071442 mx af aT)&&(chkTr (unpackSw 0x8c27c680378188584474864c68960770b6ca5d444e) 36507224226 l9 af aW))&&(chkTr (unpackSw 0x4c25055445834865c18237a420b18c3423833c440530144605a09d0dc11b01e159) 60129775160 oY af bN))&&(checkNodeS Bg 20202240 235450560 jq lI 9054242 7 i1)))&&((((chkTr (unpackSw 0x4c25045455834865c18228637a420a24b18c3423853c340430144605a09c0dd11b01e15969c6dd) 15445690 Bg af eQ)&&(eQ.all (fun a=>ac.contains a)))&&(checkNodeS 62292467770 10739646520 51552821250 jq mC 579741923 8 i2))&&(checkNodeS ny 10739648056 51552823426 jo tS 0x8638628e2965965964 10 i3)))&&((((aJ.all (fun a=>af.contains a))&&(aJ.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x6401f1221600a30e17d278d8908ce81184f1cc28a20a3524d859651665e71c69c) 45097331328 nU INP_ALL dB))&&(chkTr (unpackSw 0x4e451255858c4865de80e8648887828da1ce20f25228f1832db35a3903de41230445c05a09c0db11e01e15d6dd61e) ua pC INP_ALL c5))))&&(((((((chkTr (unpackSw 0x501d14cd64f7d21622e35df7614101042845817038a20ca5476c9007615089) 45097328640 ua INP_ALL i4)&&(checkNodeS ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10 i5))&&(af.all (fun a=>a==j9||aJ.contains a)))&&(chkTr (unpackSw 0x4de50c5465984925e47dd80b8458a47911db24328c18f35a39b3c241e31a45d05c10601c659) 67628433470 ny ao bU))&&((((bU.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x4c25035445854865c17a418c35a39b3dc41d31e459) jX jX af bR))&&(chkTr (unpackSw 0x79e7cc84681889201c04a09611019b1c925621528f2d849d4cf5505175915d265b69d70d351) 64340623419 jX ao eR))&&(eR.all (fun a=>af.contains a))))&&((((chkTr (unpackSw oc) j4 ka INP_ALL eN)&&(chkTr (unpackSw 0x31f36008420a3a251669c810423464) 27269529625 rO ao cU))&&(checkNodeS js mi mj jr jp 0x279e79e79e79e79e79a69a69a69a69a69a59659659659659659659659659659249249249249249238e38e38e38a28a2 14 i6))&&(chkTr (unpackSw 0x5955db50954348f4e12892dd2451911e38a18da84278e71b6c661210301040f) nm mb ad bl)))&&((((chkTr (unpackSw 0x6100311514f0890db7a18948ce80885a1892932cd25930f4183de49555d61b) 41886314496 nt ad cW)&&(chkTr (unpackSw 0x8939500c18661e3187a449210b4170ca3d6048354) 13847808 xW ad cS))&&(chkTr (unpackSw 0x1ce18d20f5988a471e29210640c250) 9853248 5592384 ad eS))&&(eS.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw od) p0 ly ad cy)&&(chkTr (unpackSw 0x30610950db10f14919b1e221625c2902dc30f3633973dd45d4954df5595db6646de7a1864) qS mz ad bT))&&(checkNodeS 59070447040 2148943104 56921503936 jJ pp 0x218629659628618a2 10 i7))&&(chkTr (unpackSw jR) 50478382016 n9 ad bU))&&((((chkTr (unpackSw 0x4c950354359b48f5e17c780184f89978d8cd1cb20525b29d1912d935d3823c541a31d45a05b08411c01c15b65971e) oP jX ad bR)&&(chkTr (unpackSw 0x61e6867586646cc7120061550610c910f79280f8d77e384b8913183954533533c74181972152d41d82582934945d6) p0 nl al aX))&&(chkTr (unpackSw 0x54959b5c348f4e16cc71e74661266468328c2c41901e241244135f1060638a4) ra rJ ad cz))&&(chkTr (unpackSw 0x4c35495a148f5db7c584b7918dd1c220324228518e2da3413c145904415c65c) mJ ns ad cx)))&&((((chkTr (unpackSw 0x54a5875cc48b4c850971940d10189f) qd mE ak aN)&&(checkNodeS Bh 285214208 134320192 m3 32 32 5 i8))&&(chkTr (unpackSw 0x2db1c32891a121524f45934142131f3933df75c6447136226966df8df7c68968181441030040945d3595496) qQ Bh ad eT))&&(eT.all (fun a=>ak.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma AF:X t9 ac 8:=O (G (G (G l5))) (E sl J) (by decide +kernel)
lemma AH:X 14180208653 af 8:=U _ (H (G (G l5))) (Z (F (G (G l5))) AF)
lemma Ka:X 30534647836 aC 8:=U _ (I (G (G l5))) (Z (F (I (H lS))) um)
lemma AI:X 357826581 INP_ALL 5:=U _ (G (H (G l5))) (Y 1370 vA)
lemma uX:X 31138631680 ad 5:=U _ (H (H (G l5))) (Z (F (F (I lR))) yo)
lemma Kb:X 5452595205 af 4:=U _ (F (H (G l5))) (Z (H (G (I lP))) sQ)
lemma Kc:X 335626260 ad 4:=U _ (I (H (G l5))) (Z (F (G (H lR))) rX)
lemma Kd:X mE INP_ALL 3:=O (G (F (G l5))) J (by decide +kernel)
lemma Ke:X 340869120 INP_ALL 3:=U _ (H (F (G l5))) (Y 248 sR)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vS:X ml aC 11:=O (F (F (G l5))) (E (Z (H (F (H l3))) xL) (E (Y 3838 sF) (E (Y 3838 uW) (E (Z (H (F (H l3))) AG) (E (Z (H (F (H l3))) AH) (E (Z (I (F (G l5))) uQ) (E Ka (E (Z (H (F (H l3))) wU) (E (Z (I (F (G l5))) yA) (E (Y 3838 sW) (E (Y 3838 rY) (E (Y 3838 rj) (E (Y 3838 sZ) (E (Y 3838 AI) (E (Z (I (F (G l5))) uX) (E (Y 3838 r4) (E (Z (I (F (G l5))) xy) (E (Z (I (F (G l5))) rX) (E (Z (I (F (G l5))) vL) (E (Z (H (F (H l3))) rk) (E (Z (H (F (H l3))) sY) (E (Z (H (F (H l3))) yE) (E (Z (H (F (H l3))) yF) (E (Z (H (F (H l3))) zI) (E (Z (I (F (G l5))) z3) (E (Z (H (F (H l3))) zH) (E (Z (I (F (G l5))) Az) (E (Z (H (F (H l3))) Kb) (E (Z (I (F (G l5))) Kc) (E (Y 3838 vu) (E (Y 3838 Kd) (E (Y 3838 Ke) J)))))))))))))))))))))))))))))))) (expandR ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 8 (Rt ml 8878571548 i0 aC q0 0x820820820820820820820820820820820820820820820820 0x9e79e69a69a69a69a69a69a69a59659659649228a28a28a1 11) J9 (all_first uV (Fn ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 10) 2 J8 (all_next uV (Fn ml 8878571548 22754201601 q0 0x820820820820820820820820820820820820820820820820 10) 2 5 J7 J6)))
lemma Kf:X kT aB 11:=U _ (G (I (G l5))) (Z (H (I (G l5))) vS)
lemma Me:T js aB 14 [63,oH,lH,mf,kd,jL,j9,jV,jO,jB]:=killP (F (I (G l5))) Kf
lemma Mf:T js ap 14 [63,oH,kG,mf,kd,jL,j9,jV,jO,jB]:=killP (I (I (G l5))) wj
lemma Kg:X kT aE 11:=U _ (G (G (H l5))) (Z (H (I (G l5))) vS)
lemma Mg:T js aE 14 [63,lH,kG,mf,kd,jL,j9,jV,jO,jB]:=killP (H (G (H l5))) Kg
lemma Kh:X ml a1 11:=U _ (F (G (H l5))) (Z (H (I (G l5))) vS)
lemma Mh:T js a1 14 [oH,lH,kG,mf,kd,jL,j9,jV,jO,jB]:=killP (I (G (H l5))) Kh
lemma AK:X 19332071442 af 4:=U _ (G (H (H l5))) (Z (F (H (G lP))) sO)
lemma AL:X 36507224226 af 4:=U _ (H (H (H l5))) (Z (F (G (G lQ))) sh)
lemma AM:X 60129775160 af 6:=U _ (F (H (H l5))) (Z (G (F (F lV))) wS)
lemma AJ:X Bg ac 7:=O (I (H (H l5))) (E (Y 4087 zy) (E wT (E (Y 4087 vB) (E (Y 4087 wH) J)))) (by decide +kernel)
lemma xM:X 15445690 af 7:=U _ (G (F (H l5))) (Z (H (F (H l5))) AJ)
lemma xN:X 62292467770 af 8:=O (F (F (H l5))) (E ux (E vM (E (Y 4094 vj) (E vw (E wR J))))) (by decide +kernel)
lemma Kq:T ny aJ 10 []:=N (I (F (H l5))) (E (Y 3966 vj) (E (Z (G (I (H l5))) AK) (E (Z (G (I (H l5))) vw) (E (Z (G (I (H l5))) AL) (E (Z (G (I (H l5))) ux) (E (Z (G (I (H l5))) vM) (E (Z (G (I (H l5))) s4) (E (Z (G (I (H l5))) AM) (E (Z (G (I (H l5))) xM) (E (Z (G (I (H l5))) xN) (E (Z (H (I (H l5))) yd) (E (Z (H (I (H l5))) zT) J)))))))))))) (by decide +kernel)
lemma uY:X 45097331328 INP_ALL 5:=U _ (F (I (H l5))) (Y 3235 vi)
lemma AN:X ua INP_ALL 3:=U _ (I (I (H l5))) (Y 488 wg)
lemma AO:X 45097328640 INP_ALL 3:=U _ (G (G (F l5))) (Y 2213 AN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:T ny af 10 lE:=N (H (G (F l5))) (E xN (E wW (E xM (E s4 (E (Y 4094 wY) (E AM (E wR (E (Y 4094 vi) (E (Y 4094 r3) (E (Y 4094 vj) (E (Y 4094 rf) (E (Y 4094 xI) (E (Y 4094 su) (E (Y 4094 uY) (E vJ (E vM (E (Y 4094 sr) (E (Y 4094 rr) (E (Y 4094 zW) (E y2 (E ux (E vw (E AK (E AL (E (Y 4094 wG) (E (Y 4094 Am) (E (Y 4094 AN) (E (Y 4094 AO) J)))))))))))))))))))))))))))) (expandR ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 7 (Rq ny 10739648056 i5 af lE jo 0x820820820820820820820820820820820820820820 0x9a69a69659659659659659249249249248e38a2861 10) Kp (all_first qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 26 Ko (all_next qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 26 15 Kn (all_next qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 41 14 Km (all_next qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 55 12 Kl (all_next qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 67 28 Kk (all_next qY (Fn ny 10739648056 51552823426 jo 0x820820820820820820820820820820820820820820 9) 95 20 Kj Ki)))))))
lemma Kt:T ny af 10 []:=B j9 (F (G (F l5))) Kq Kr
lemma AP:X ny af 10:=subRefuteFrom_of_rootFree Kt
lemma Ku:X 67628433470 ao 10:=U _ (I (G (F l5))) (Z (G (H (F l5))) AP)
lemma AQ:X jX af 9:=U _ (H (H (F l5))) (Z (F (I (F lN))) vI)
lemma Kv:X 64340623419 ao 9:=U _ (F (H (F l5))) (Z (I (H (F l5))) AQ)
lemma AR:X j4 INP_ALL 8:=U _ (G (F (F l5))) (Y 1914 tp)
lemma Kw:X 27269529625 ao 8:=U _ (H (F (F l5))) (Z (G (F (I lZ))) uQ)
lemma Mi:T js ao 14 k3:=N (F (F (F l5))) (E (Y 3583 tf) (E (Y 3583 sK) (E (Y 3583 ti) (E (Y 3583 tq) (E xD (E (Y 3583 q2) (E z4 (E (Y 3583 sJ) (E (Y 3583 uR) (E Ku (E (Y 3583 uS) (E (Y 3583 r8) (E (Y 3583 uT) (E (Y 3583 xJ) (E w8 (E (Y 3583 rx) (E zR (E z5 (E (Y 3583 s9) (E xq (E z6 (E Kv (E (Y 3583 uE) (E (Y 3583 tb) (E (Y 3583 rs) (E (Y 3583 r6) (E (Y 3583 tp) (E (Y 3583 uU) (E (Y 3583 sF) (E (Y 3583 r7) (E (Y 3583 tc) (E (Y 3583 td) (E (Y 3583 r9) (E (Y 3583 sG) (E xC (E (Y 3583 AR) (E (Y 3583 uW) (E (Y 3583 s8) (E (Y 3583 sD) (E (Y 3583 ta) (E Kw (E (Y 3583 s5) (E (Y 3583 q1) (E (Y 3583 sE) (E AD (E (Y 3583 qV) (E (Y 3583 qg) (E (Y 3583 ru) (E (Y 3583 rv) (E (Y 3583 sC) (E (Y 3583 uC) (E (Y 3583 vF) (E (Y 3583 sy) (E (Y 3583 sB) (E (Y 3583 uz) (E (Y 3583 p3) (E (Y 3583 uu) (E (Y 3583 uw) (E (Y 3583 rq) (E (Y 3583 wL) (E (Y 3583 uv) (E (Y 3583 vv) (E (Y 3583 sv) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma vT:X nm ad 7:=U _ (I (F (F l5))) (Z (I (H (G lX))) s7)
lemma uZ:X 41886314496 ad 7:=U _ (G (I (F l5))) (Z (F (I (F l3))) s4)
lemma vU:X 13847808 ad 4:=U _ (H (I (F l5))) (Z (G (G (H lY))) xy)
lemma vV:X 9853248 ad 4:=U _ (F (I (F l5))) (Z (I (I (F l5))) tm)
lemma xO:X p0 ad 7:=U _ (G (G (I l5))) (Z (F (G (F lV))) vo)
lemma u0:X qS ad 8:=U _ (H (G (I l5))) (Z (I (H (I lN))) vK)
lemma vW:X 59070447040 ad 10:=O (F (G (I l5))) (E vT (E uM (E s3 (E tg (E uZ (E tm (E vU (E vV (E xO (E tn (E u0 J))))))))))) (by decide +kernel)
lemma vX:X 50478382016 ad 10:=U _ (I (G (I l5))) (Z (F (G (G lO))) sH)
lemma vY:X oP ad 9:=U _ (G (H (I l5))) (Z (F (I (F lN))) vI)
lemma Ky:X p0 al 8:=U _ (H (H (I l5))) (Z (F (I (H lS))) um)
lemma AT:X ra ad 6:=U _ (F (H (I l5))) (Z (F (F (F lV))) wT)
lemma xP:X mJ ad 5:=U _ (I (H (I l5))) (Z (F (I (H lV))) wQ)
lemma Kx:X qd ak 4:=U _ (G (F (I l5))) (Z (G (F (I lS))) sk)
lemma AS:X Bh ak 5:=O (H (F (I l5))) (E Kx J) (by decide +kernel)
lemma vZ:X qQ ad 5:=U _ (F (F (I l5))) (Z (I (F (I l5))) AS)
abbrev p4:List St:=(Rq kx qT jd ad kI kZ jp 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12).flatMap (kidsL kx kZ jp 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KN:(Rq kx qT jd ad kI kZ jp 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12).all (fun s=>!isGoalW qT s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KM:(p4.take 8).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KL:((p4.drop 8).take 2).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KK:((p4.drop 10).take 1).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KJ:((p4.drop 11).take 5).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KI:((p4.drop 16).take 3).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KH:((p4.drop 19).take 1).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KG:((p4.drop 20).take 1).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KF:((p4.drop 21).take 3).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KE:(p4.drop 24).all (Fn kx qT qU kZ jp 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:((((((((((chkTr (unpackSw 0x4e154958348f5db7e280984a8847908dc1c420324b2851912dd3453833c440230545a04410115965c6dd719) 30064887552 qM ad cN)&&(checkNodeS kx qT qU kZ jp 0x279e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69659659659659659249249248e38e38e38a28a1861861 12 i9))&&(chkTr (unpackSw lw) p0 n0 au bh))&&(chkTr (unpackSw jR) 30072227584 qO ak cR))&&((((chkTr (unpackSw 0x28a18a41031071c61c8a27a2104004596496) 183040 216320 ak cD)&&(checkNodeS kx qT qU kZ jp 0x279e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69659659659659649249249238e38e38e28a1861861 12 ja))&&(au.all (fun a=>ad.contains a)))&&(checkNodeS pY 3426048 4296768 ke 0 0 5 [])))&&((((chkTr (unpackSw jS) o4 pY aw eU)&&(eU.all (fun a=>ap.contains a)))&&(checkNodeS 62277263360 10737549312 51539714048 32767 32 32 4 jb))&&(checkNodeS kx qT qU kZ jp 0x279e79e79e79e79e79e79e69a69a69a69a69a69a69a69659659659659659649249249248e38e38e38e38a28a1861861 12 jc)))&&((((aw.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x7cf8a179b8038498d540f31a3823c845428919c2042d66427036036856c4757003153595495) lB n3 ad cn))&&(checkNodeS kx qT qU kZ jp 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12 jd))&&(kI.all (fun r=>[kd,oH,kG].contains r))))&&(((((((chkKill kx 12 14 aw)&&(chkKill kT 11 14 bo))&&(bo.all (fun a=>aj.contains a)))&&(chkKill kx 12 14 al))&&((((chkKill kx 12 14 aI)&&(chkKill kx 12 14 au))&&(chkKill ml 11 14 aC))&&(chkKill kx 12 14 ad)))&&((((chkKill nf 11 14 dn)&&(dn.all (fun a=>ah.contains a)))&&(chkKill ma 10 14 aM))&&(chkKill nf 11 14 aF)))&&((((chkTr (unpackSw nY) o5 nV ah eV)&&(eV.all (fun a=>ae.contains a)))&&(chkKill o5 11 14 aZ))&&(chkKill nf 11 14 a2))))&&(((((((chkKill nf 11 14 aJ)&&(chkKill o5 11 14 ah))&&(chkTr (unpackSw mt) mD ma cY bz))&&(chkKill mD 10 14 cY))&&((((chkKill kT 11 14 dp)&&(dp.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x7a314c04808900b1070ca61d2d81d4215197293256497311) lf ka aq cL))&&(chkKill lf 10 14 aq)))&&((((chkTr (unpackSw 0x4d052254459c4845ca7d282484689e78a8cc1ce21224229a1902ce34f3c341b30605b09e0c511d01c15a719) jX ma br bz)&&(chkKill jX 10 14 br))&&(chkKill mD 10 14 bE))&&(chkKill qr 10 14 bD)))&&((((chkTr (unpackSw 0x7555e11434498db2cf6d75630c53cb85d2516a351d08539181720b6144a000230879a18e6604e07175a3) 51254397935 o5 ax eW)&&(eW.all (fun a=>ah.contains a)))&&(checkNodeS js mi mj jr lI 9066851 14 je))&&(chkKill nV 11 14 ae))))&&(((((((chkKill kT 11 14 aj)&&(checkNodeS ky pJ o6 jJ 32 34 10 c8))&&(chkTr (unpackSw 0x4da50e55a5884a05c27d980d8598878c11db20f24e28f18d2c335e3923c240330144605c09c0da11e01915a65d69c) 630610240 mG aq bk))&&(checkNodeS ky pJ o6 jJ 32 33 10 jf))&&((((chkTr (unpackSw 0x3117a319d61748b0052de75829771721b6951da65425c6d6) 203840 oQ ai bC)&&(chkTr (unpackSw 0x48b5875cc54a4c85097a361d31100710b14c0ca04808918b) qy t1 ak cZ))&&(cZ.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x3cc44b40a3073893480c614554b5ca58c4875094c86e476372261f6a16608638e3) 51539807232 oo ak a4)))&&((((chkTr (unpackSw 0x10b0230dd08b05115740731f3d93a335f45370a62268a6627568897a184a80b7c98d52881892d4594495514) qI mF ai aN)&&(checkNodeS ub 8875279872 53284542528 kf mn 0x249218648e28e3 9 jg))&&(chkTr (unpackSw 0x4ca50b54758948c5c87dc81d85989b79e8da1c724c35939b3de41d31a45c0440850c100665e69d6de61e) o3 ub al cZ))&&(cZ.all (fun a=>aA.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma v0:X 30064887552 ad 5:=U _ (G (G (G l6))) (Z (G (F (F lO))) xv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KT:T kx al 12 []:=N (H (G (G l6))) (E (Z (H (H (G lY))) sH) (E (Z (H (H (G lY))) vW) (E (Z (H (F (I lM))) uI) (E (Y 3831 q2) (E (Z (H (H (G lY))) vX) (E (Z (H (H (G lY))) vY) (E (Z (H (H (G lY))) uF) (E z8 (E (Z (H (H (G lY))) ry) (E (Z (H (F (I lM))) vO) (E (Z (H (H (G lY))) s3) (E (Z (H (H (G lY))) tg) (E (Z (H (H (G lY))) u0) (E Ky (E (Y 3831 q1) (E (Z (H (H (G lY))) uM) (E (Z (H (H (G lY))) uZ) (E (Z (H (H (G lY))) vT) (E (Y 3831 qV) (E (Y 3831 qg) (E (Z (H (H (G lY))) uG) (E (Z (H (H (G lY))) sI) (E (Z (H (H (G lY))) AT) (E (Z (H (F (I lM))) x9) (E (Y 3831 p3) (E (Y 3831 rq) (E (Y 3831 sv) (E (Y 3831 s6) (E (Z (H (F (I lM))) vN) (E (Z (H (H (G lY))) th) (E (Z (H (H (G lY))) xP) (E (Z (H (F (I lM))) wQ) (E (Y 3831 uN) (E (Y 3831 tj) (E (Y 3831 p6) (E (Z (H (F (I lM))) zx) (E (Y 3831 rZ) (E (Y 3831 r3) (E (Y 3831 si) (E (Y 3831 rf) (E (Y 3831 uJ) (E (Y 3831 uA) (E (Y 3831 sw) (E (Y 3831 rt) (E (Y 3831 qX) (E (Y 3831 su) (E (Z (H (F (I lM))) xv) (E (Z (H (H (G lY))) vZ) (E (Z (H (H (G lY))) v0) (E (Y 3831 sc) (E (Y 3831 uY) (E (Z (H (H (G lY))) uX) (E (Z (H (F (I lM))) sV) (E (Y 3831 r4) (E (Y 3831 rg) (E (Y 3831 r5) (E (Y 3831 rr) (E (Y 3831 sx) (E (Y 3831 uK) (E (Z (H (H (G lY))) rU) (E (Z (H (F (I lM))) rm) (E (Z (H (F (I lM))) xp) (E (Z (H (F (I lM))) vG) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Kz:X p0 au 8:=U _ (F (G (G l6))) (Z (F (G (F lS))) vm)
lemma KA:X 30072227584 ak 6:=U _ (I (G (G l6))) (Z (H (I (G lY))) vN)
lemma AU:X 183040 ak 4:=U _ (G (H (G l6))) (Z (H (G (F lW))) wZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KR:T kx au 12 oE:=N (H (H (G l6))) (E (Z (F (H (G l6))) vX) (E (Z (F (H (G l6))) vW) (E (Z (H (G (G lY))) vQ) (E (Y 3837 q2) (E (Z (F (H (G l6))) sH) (E (Z (F (H (G l6))) uF) (E (Z (F (H (G l6))) vY) (E (Z (F (H (G l6))) ry) (E (Z (F (H (G l6))) tn) (E (Z (F (H (G l6))) s3) (E (Z (F (H (G l6))) tg) (E (Z (F (H (G l6))) u0) (E Kz (E (Y 3837 q1) (E (Z (F (H (G l6))) uM) (E (Z (F (H (G l6))) vT) (E (Y 3837 qV) (E (Y 3837 qg) (E (Z (F (H (G l6))) uZ) (E (Z (F (H (G l6))) uG) (E (Z (F (H (G l6))) sI) (E (Z (F (H (G l6))) AT) (E (Y 3837 p3) (E (Y 3837 rq) (E (Y 3837 sv) (E (Y 3837 s6) (E (Z (H (G (G lY))) KA) (E (Z (F (H (G l6))) th) (E (Z (F (H (G l6))) xP) (E (Y 3837 uN) (E (Y 3837 tj) (E (Y 3837 p6) (E (Y 3837 rZ) (E (Y 3837 r3) (E (Y 3837 si) (E (Y 3837 rf) (E (Y 3837 uJ) (E (Y 3837 uA) (E (Y 3837 sw) (E (Y 3837 rt) (E (Y 3837 qX) (E (Y 3837 su) (E (Z (F (H (G l6))) vZ) (E (Z (F (H (G l6))) v0) (E (Y 3837 sc) (E (Y 3837 uY) (E (Z (F (H (G l6))) uX) (E (Y 3837 r4) (E (Y 3837 rg) (E (Y 3837 r5) (E (Y 3837 rr) (E (Y 3837 sx) (E (Y 3837 uK) (E (Y 3837 sd) (E Af (E (Z (F (H (G l6))) tm) (E (Z (F (H (G l6))) vU) (E (Z (F (H (G l6))) vV) (E (Z (F (H (G l6))) vR) (E (Z (H (G (G lY))) Ae) (E (Z (H (G (G lY))) AU) (E (Z (H (G (G lY))) wZ) (E (Z (F (H (G l6))) rU) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KB:X pY ap 5:=O (I (H (G l6))) J (by decide +kernel)
lemma KC:X o4 aw 5:=U _ (G (F (G l6))) (Z (H (F (G l6))) KB)
lemma KD:X 62277263360 ae 4:=O (F (F (G l6))) (E (Y 4063 AO) J) (by decide +kernel)
lemma KP:T kx aw 12 mu:=N (I (F (G l6))) (E (Z (I (G (G lY))) xB) (E (Y 3807 q2) (E (Z (G (I (G l6))) sH) (E (Z (G (I (G l6))) vW) (E (Z (G (I (G l6))) vX) (E (Z (I (G (G lY))) Ai) (E (Z (G (I (G l6))) vY) (E (Z (G (I (G l6))) uF) (E (Z (G (I (G l6))) tn) (E (Z (I (G (G lY))) wK) (E (Z (G (I (G l6))) s3) (E (Z (G (I (G l6))) ry) (E (Z (G (I (G l6))) tg) (E (Z (G (I (G l6))) u0) (E (Z (I (G (G lY))) vn) (E (Z (I (G (G lY))) sq) (E (Y 3807 q1) (E (Y 3807 qV) (E (Y 3807 qg) (E (Z (I (G (G lY))) wE) (E (Z (I (G (G lY))) Ah) (E (Z (G (I (G l6))) uZ) (E (Z (G (I (G l6))) xO) (E (Y 3807 rq) (E (Z (I (G (G lY))) ss) (E (Z (I (G (G lY))) wJ) (E (Y 3807 sv) (E (Y 3807 wX) (E (Z (G (I (G l6))) sI) (E (Z (G (I (G l6))) uG) (E (Z (G (I (G l6))) th) (E (Z (I (G (G lY))) rl) (E (Z (I (G (G lY))) zA) (E (Z (I (G (G lY))) xA) (E (Y 3807 uN) (E KC (E (Y 3807 p6) (E (Y 3807 rZ) (E (Y 3807 r3) (E (Y 3807 si) (E (Y 3807 rf) (E (Y 3807 uA) (E (Y 3807 sw) (E (Y 3807 su) (E (Z (G (I (G l6))) vZ) (E (Z (G (I (G l6))) v0) (E (Y 3807 sc) (E (Y 3807 uY) (E (Z (G (I (G l6))) uX) (E (Y 3807 r4) (E (Y 3807 rg) (E (Y 3807 r5) (E (Y 3807 rr) (E (Y 3807 sx) (E (Y 3807 uK) (E (Y 3807 sd) (E (Z (G (I (G l6))) tm) (E (Z (G (I (G l6))) vU) (E (Z (G (I (G l6))) vV) (E (Z (I (G (G lY))) KD) (E (Z (G (I (G l6))) rU) (E (Z (I (G (G lY))) u5) (E (Z (G (I (G l6))) vR) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma KO:X lB ad 4:=U _ (H (I (G l6))) (Z (G (H (I lK))) so)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KQ:T kx ad 12 kI:=N (F (I (G l6))) (E Ao (E (Y 3839 q2) (E sH (E vW (E vX (E vY (E uF (E tn (E s3 (E ry (E tg (E u0 (E (Y 3839 q1) (E uM (E vT (E (Y 3839 qV) (E (Y 3839 qg) (E uZ (E xO (E (Y 3839 p3) (E (Y 3839 rq) (E (Y 3839 sv) (E (Y 3839 s6) (E (Y 3839 wX) (E sI (E uG (E th (E xP (E (Y 3839 uN) (E (Y 3839 tj) (E (Y 3839 p6) (E (Y 3839 rZ) (E (Y 3839 r3) (E (Y 3839 si) (E (Y 3839 rf) (E (Y 3839 uJ) (E (Y 3839 uA) (E (Y 3839 sw) (E (Y 3839 rt) (E (Y 3839 qX) (E (Y 3839 su) (E vZ (E v0 (E (Y 3839 sc) (E (Y 3839 uY) (E uX (E (Y 3839 r4) (E (Y 3839 rg) (E (Y 3839 r5) (E (Y 3839 rr) (E (Y 3839 sx) (E (Y 3839 uK) (E (Y 3839 sd) (E tm (E vU (E vV (E rU (E vR (E An (E vL (E KO (E (Y 3839 ut) (E (Y 3839 wG) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR kx qT qU kZ jp 9 (Rq kx qT jd ad kI kZ jp 0x28a279e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a59659659659649249249248e38e38e28a1861861 12) KN (all_first p4 (Fn kx qT qU kZ jp 11) 8 KM (all_next p4 (Fn kx qT qU kZ jp 11) 8 2 KL (all_next p4 (Fn kx qT qU kZ jp 11) 10 1 KK (all_next p4 (Fn kx qT qU kZ jp 11) 11 5 KJ (all_next p4 (Fn kx qT qU kZ jp 11) 16 3 KI (all_next p4 (Fn kx qT qU kZ jp 11) 19 1 KH (all_next p4 (Fn kx qT qU kZ jp 11) 20 1 KG (all_next p4 (Fn kx qT qU kZ jp 11) 21 3 KF KE)))))))))
lemma KS:T kx ad 12 mu:=B kd (G (H (H lY))) KP (rootFree_reqMono (I (I (G l6))) KQ)
lemma KU:T kx ad 12 oE:=B oH (F (H (H lY))) KR KS
lemma KV:T kx ad 12 []:=B kG (F (G (H lY))) KT KU
lemma u2:X kx ad 12:=subRefuteFrom_of_rootFree KV
lemma Mj:T js aw 14 [63,oH,lH,kG,mf,jL,j9,jG,jO,jB]:=killP (G (G (H l6))) (Z (G (I (G l6))) u2)
lemma Mk:T js bo 14 [63,oH,lH,kG,kd,jL,j9,jG,jO,jB]:=killP (H (G (H l6))) (Z (F (G (H l6))) uD)
lemma Ml:T js al 14 [63,oH,lH,mf,kd,jL,j9,jG,jO,jB]:=killP (I (G (H l6))) (Z (H (H (G lY))) u2)
lemma Mm:T js aI 14 [63,oH,kG,mf,kd,jL,j9,jG,jO,jB]:=killP (G (H (H l6))) (Z (G (I (F lT))) u2)
lemma Mn:T js au 14 [63,lH,kG,mf,kd,jL,j9,jG,jO,jB]:=killP (H (H (H l6))) (Z (F (H (G l6))) u2)
lemma Mo:T js aC 14 [oH,lH,kG,mf,kd,jL,j9,jG,jO,jB]:=killP (F (H (H l6))) vS
lemma Mp:T js ad 14 [63,oH,lH,kG,mf,kd,jL,j9,jG,jO,jB]:=killP (I (H (H l6))) u2
lemma Mq:T js dn 14 [63,oH,lH,kG,mf,jL,jV,jG,jO,jB]:=killP (G (F (H l6))) (Z (H (F (H l6))) uk)
lemma Mr:T js aM 14 [63,oH,lH,kG,kd,jL,jV,jG,jO,jB]:=killP (F (F (H l6))) ve
lemma Mt:T js aF 14 [63,oH,lH,mf,kd,jL,jV,jG,jO,jB]:=killP (I (F (H l6))) (Z (H (H (H lX))) uk)
lemma xQ:X o5 ah 11:=U _ (G (I (H l6))) (Z (H (I (H l6))) vc)
lemma Mu:T js aZ 14 [63,oH,kG,mf,kd,jL,jV,jG,jO,jB]:=killP (F (I (H l6))) (Z (I (H (I lT))) xQ)
lemma Mv:T js a2 14 [63,lH,kG,mf,kd,jL,jV,jG,jO,jB]:=killP (I (I (H l6))) (Z (G (H (H l3))) uk)
lemma Mw:T js aJ 14 [oH,lH,kG,mf,kd,jL,jV,jG,jO,jB]:=killP (G (G (F l6))) (Z (H (I (H l5))) uk)
lemma Mx:T js ah 14 [63,oH,lH,kG,mf,kd,jL,jV,jG,jO,jB]:=killP (H (G (F l6))) xQ
lemma KW:X mD cY 10:=U _ (F (G (F l6))) (Z (F (I (G lR))) ve)
lemma My:T js cY 14 [63,oH,lH,kG,mf,j9,jV,jG,jO,jB]:=killP (I (G (F l6))) KW
lemma Mz:T js dp 14 [63,oH,lH,kG,kd,j9,jV,jG,jO,jB]:=killP (G (H (F l6))) (Z (H (H (F l6))) uD)
lemma KX:X lf aq 10:=U _ (F (H (F l6))) (Z (G (F (F lM))) xo)
lemma MA:T js aq 14 jH:=killP (I (H (F l6))) KX
lemma KY:X jX br 10:=U _ (G (F (F l6))) (Z (F (I (G lR))) ve)
lemma MB:T js br 14 [63,oH,kG,mf,kd,j9,jV,jG,jO,jB]:=killP (H (F (F l6))) KY
lemma MC:T js bE 14 [63,lH,kG,mf,kd,j9,jV,jG,jO,jB]:=killP (F (F (F l6))) wl
lemma MD:T js bD 14 jC:=killP (I (F (F l6))) yq
lemma KZ:X 51254397935 ax 11:=U _ (G (I (F l6))) (Z (H (I (F l6))) xQ)
lemma ME:T js ax 14 k4:=N (F (I (F l6))) (E (Y 4031 q2) (E xH (E (Y 4031 uy) (E KZ J)))) (by decide +kernel)
lemma MF:T js ae 14 [63,oH,lH,kG,mf,jL,j9,jV,jG,jO,jB]:=killP (I (I (F l6))) vc
lemma MG:T js aj 14 [63,oH,lH,kG,kd,jL,j9,jV,jG,jO,jB]:=killP (G (G (I l6))) uD
lemma Le:T ky ay 10 []:=N (H (G (I l6))) (E yJ J) (by decide +kernel)
lemma K0:X 630610240 aq 8:=U _ (F (G (I l6))) (Z (F (F (I lK))) vq)
lemma Lc:T ky aq 10 jK:=N (I (G (I l6))) (E K0 J) (by decide +kernel)
lemma K1:X 203840 ai 4:=U _ (G (H (I l6))) (Z (G (H (G lS))) wk)
lemma K2:X qy ak 7:=U _ (H (H (I l6))) (Z (F (H (I l6))) zY)
lemma K3:X 51539807232 ak 4:=U _ (I (H (I l6))) (Z (H (I (H lP))) uf)
lemma K4:X qI ai 4:=U _ (G (F (I l6))) (Z (F (G (H lK))) sY)
lemma K5:X ub aA 9:=O (H (F (I l6))) (E (Y 3069 su) (E (Y 3069 zV) (E zM (E (Z (I (G (F lW))) AS) (E (Z (H (H (F lM))) K1) (E (Z (I (G (F lW))) K2) (E (Z (H (H (F lM))) AE) (E (Z (I (G (F lW))) K3) (E (Z (H (H (F lM))) K4) J))))))))) (by decide +kernel)
lemma K6:X o3 al 9:=U _ (F (F (I l6))) (Z (I (F (I l6))) K5)
abbrev xS:List St:=(Rq js mi jl ak kS jr qW 0x299249a69238e28a79e38e68e4 14).flatMap (kidsL js jr qW 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:(Rq js mi jl ak kS jr qW 0x299249a69238e28a79e38e68e4 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:(xS.take 8).all (Fn js mi mj jr qW 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:(xS.drop 8).all (Fn js mi mj jr qW 13)=true:=by decide +kernel
abbrev sL:List St:=(Rq js mi jm af kP jr jp 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14).flatMap (kidsL js jr jp 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LB:(Rq js mi jm af kP jr jp 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LA:(sL.take 9).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lz:((sL.drop 9).take 3).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
abbrev sM:List St:=((sL.drop 12).take 1).flatMap (kidsL js jr jp 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:((sL.drop 12).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:(sM.take 2).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:((sM.drop 2).take 3).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:((sM.drop 5).take 7).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:(sM.drop 12).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ly:((sL.drop 12).take 1).all (Fn js mi mj jr jp 13)=true:=(expandR js mi mj jr jp 10 ((sL.drop 12).take 1) Lw (all_first sM (Fn js mi mj jr jp 12) 2 Lv (all_next sM (Fn js mi mj jr jp 12) 2 3 Lu (all_next sM (Fn js mi mj jr jp 12) 5 7 Lt Ls))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:(sL.drop 13).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
abbrev o7:List St:=(Rq js mi jn INP_ALL kN jr jp 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14).flatMap (kidsL js jr jp 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LW:(Rq js mi jn INP_ALL kN jr jp 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LV:(o7.take 5).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LU:((o7.drop 5).take 1).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
abbrev xT:List St:=((o7.drop 6).take 1).flatMap (kidsL js jr jp 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LG:((o7.drop 6).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LF:(xT.take 12).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LE:(xT.drop 12).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LT:((o7.drop 6).take 1).all (Fn js mi mj jr jp 13)=true:=(expandR js mi mj jr jp 10 ((o7.drop 6).take 1) LG (all_first xT (Fn js mi mj jr jp 12) 12 LF LE))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LS:((o7.drop 7).take 5).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
abbrev xU:List St:=((o7.drop 12).take 1).flatMap (kidsL js jr jp 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LJ:((o7.drop 12).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LI:(xU.take 11).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LH:(xU.drop 11).all (Fn js mi mj jr jp 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LR:((o7.drop 12).take 1).all (Fn js mi mj jr jp 13)=true:=(expandR js mi mj jr jp 10 ((o7.drop 12).take 1) LJ (all_first xU (Fn js mi mj jr jp 12) 11 LI LH))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LQ:((o7.drop 13).take 1).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LP:((o7.drop 14).take 4).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LO:((o7.drop 18).take 2).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LN:((o7.drop 20).take 4).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LM:((o7.drop 24).take 1).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LL:((o7.drop 25).take 2).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LK:(o7.drop 27).all (Fn js mi mj jr jp 13)=true:=by decide +kernel
abbrev MM:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nM:((((((((((checkNodeS ky pJ o6 jJ 32 32 10 jh)&&(chkTr (unpackSw 0x4ce51254f58d4905d182486489f7a420c24c28718c3423863c340130444505a09e0db11901c15d69c6d971e61e) qu oM aF cP))&&(cP.all (fun a=>aM.contains a)))&&(chkTr (unpackSw mO) qS mB ac eX))&&((((eX.all (fun a=>ac.contains a))&&(checkNodeS ky pJ o6 jJ nX 0x8628a49659658e4 10 ji))&&(lt.all (fun r=>[j9,jL,jV,jB].contains r)))&&(chkTr (unpackSw 0x3423833c4405301446) 42540468711 ky ac c0)))&&((((c0.all (fun a=>ac.contains a))&&(chkTr (unpackSw jS) rT ka ac cX))&&(checkNodeS js mi mj jr jp 0x269a69a69a69a69a69a69a59659659659659659659659659659659649249249249249249249248e38e38e38e38a28a2 14 jj))&&(chkTr (unpackSw 0x4d17d264d1ce05034f49d79e18d01c31b50b80c20f08a5a38a471e29212240c5e4156562250) 63265546240 kl ag c1)))&&((((c1.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x848065012026843850d68585532546c13d70577d24cd1ce6453511188a459f29270642479e4991983068cc) 46892497600 kl ag c1))&&(checkNodeS js mi mj jr oF 0x289249e49638a58e4925 14 jk))&&(chkTr (unpackSw mt) uc kq ak eY)))&&(((((((eY.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x8ce7d281078d89184f14208475a69c2c820a5d4516) 64340868800 uc ak eZ))&&(eZ.all (fun a=>ak.contains a)))&&(chkTr (unpackSw ud) 23997187456 nR ak cC))&&((((chkTr (unpackSw 0x54950a48b5874cc5c86db61d65e84f81079188d7d28ce0c3005046) m1 mb ak bl)&&(chkTr (unpackSw ud) ka lf ak c2))&&(c2.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x7ce89178d81084f8d220a69c084516) rT ka ak c2)))&&((((c2.all (fun a=>ak.contains a))&&(checkNodeS js mi mj jr qW 0x299249a69238e28a79e38e68e4 14 jl))&&(chkTr (unpackSw 0x35a39d45941b31e3dc8238df4c25055c158348654420b2c7) 55616683251 ky af c0))&&(chkTr (unpackSw 0x6db3cf8d87d48977938558160c3249) Bi qN af cQ)))&&((((chkTr (unpackSw nA) 954207800 Bi af e0)&&(e0.all (fun a=>af.contains a)))&&(checkNodeS js mi mj jr jp 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14 jm))&&(chkTr (unpackSw 0x3423854434063013c48238e34da51d5db59e49955c08614569e75d20b2cb) 23991418902 nv INP_ALL dj))))&&(((((((checkNodeS js mi mj jr jp 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14 jn)&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))&&((((((true&&true)&&true)&&true)&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma La:T ky al 10 jQ:=N (G (G (G nM))) (E K6 J) (by decide +kernel)
lemma K7:X qu aF 7:=U _ (H (G (G nM))) (Z (F (G (G nM))) yf)
lemma K8:T ky aF 10 jD:=N (H (G (I l6))) (E K7 J) (by decide +kernel)
lemma AV:X qS ac 8:=U _ (I (G (G nM))) (Z (G (H (G nM))) vO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K9:T ky ac 10 lt:=N (H (H (G nM))) (E (Y 4087 rt) (E (Y 4087 vv) (E vG (E ww (E Ad (E sN (E (Y 4087 si) (E vy (E s7 (E AV J)))))))))) (by decide +kernel)
lemma Lb:T ky ac 10 jD:=B j9 (F (I (F lQ))) K8 (rootFree_reqMono (F (H (G nM))) K9)
lemma Ld:T ky ac 10 jQ:=B jV (H (G (G lK))) La (rootFree_reqMono (G (F (H lW))) Lb)
lemma Lf:T ky ac 10 jK:=B jL (I (H (I lP))) Lc Ld
lemma Lg:T ky ac 10 []:=B jB (I (I (F lQ))) Le Lf
lemma xR:X ky ac 10:=subRefuteFrom_of_rootFree Lg
lemma Lh:X 42540468711 ac 10:=U _ (I (H (G nM))) (Z (G (F (G nM))) xR)
lemma Li:X rT ac 9:=U _ (H (F (G nM))) (Z (H (F (I l3))) xK)
lemma MH:T js ac 14 k0:=N (F (F (G nM))) (E (Y 4087 tf) (E (Y 4087 sK) (E (Y 4087 ti) (E (Y 4087 tq) (E uI (E (Y 4087 q2) (E xu (E (Y 4087 sJ) (E (Y 4087 uR) (E xR (E Lh (E (Y 4087 uS) (E (Y 4087 r8) (E (Y 4087 uT) (E ya (E yy (E w5 (E zv (E (Y 4087 rx) (E zQ (E ur (E (Y 4087 s9) (E xK (E At (E Aw (E Li (E vI (E vO (E (Y 4087 uE) (E (Y 4087 tb) (E (Y 4087 rs) (E (Y 4087 r6) (E wN (E (Y 4087 uU) (E (Y 4087 te) (E (Y 4087 sF) (E (Y 4087 r7) (E (Y 4087 tc) (E (Y 4087 td) (E (Y 4087 r9) (E (Y 4087 sG) (E xz (E (Y 4087 uW) (E AV (E (Y 4087 s8) (E (Y 4087 sD) (E (Y 4087 ta) (E AF (E uh (E (Y 4087 s5) (E (Y 4087 q1) (E AJ (E (Y 4087 sE) (E s7 (E vo (E sl (E (Y 4087 qV) (E vy (E (Y 4087 qg) (E (Y 4087 ru) (E (Y 4087 rv) (E (Y 4087 sC) (E vE J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Lj:X 63265546240 ag 9:=U _ (I (F (G nM))) (Z (G (I (G nM))) wf)
lemma Lk:X 46892497600 ag 9:=U _ (H (I (G nM))) (Z (G (I (G nM))) wf)
lemma MI:T js ag 14 kW:=N (F (I (G nM))) (E wB (E (Y 4091 rx) (E zC (E (Y 4091 uO) (E xr (E (Y 4091 sK) (E (Y 4091 q2) (E xj (E (Y 4091 r8) (E xY (E Lj (E Lk (E (Y 4091 qX) J))))))))))))) (by decide +kernel)
lemma AW:X uc ak 10:=U _ (I (I (G nM))) (Z (G (G (H nM))) xu)
lemma Lo:X 64340868800 ak 10:=U _ (H (G (H nM))) (Z (F (G (H nM))) AW)
lemma Lp:X 23997187456 ak 7:=U _ (I (G (H nM))) (Z (I (H (I lV))) vz)
lemma Lq:X m1 ak 7:=U _ (G (H (H nM))) (Z (I (H (G lX))) s7)
lemma AX:X ka ak 9:=U _ (H (H (H nM))) (Z (F (H (H nM))) xL)
lemma Lr:X rT ak 9:=U _ (I (H (H nM))) (Z (G (F (H nM))) AX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MJ:T js ak 14 kS:=N (H (F (H nM))) (E zw (E (Y 4093 q2) (E (Y 4093 qV) (E (Y 4093 sJ) (E vQ (E AB (E wV (E (Y 4093 sK) (E (Y 4093 tq) (E Lo (E AW (E zS (E Lp (E Lq (E Lr (E AX (E AU J))))))))))))))))) (expandR js mi mj jr qW 11 (Rq js mi jl ak kS jr qW 0x299249a69238e28a79e38e68e4 14) Ln (all_first xS (Fn js mi mj jr qW 13) 8 Lm Ll))
lemma LC:X 55616683251 af 10:=U _ (F (F (H nM))) (Z (G (F (G nM))) xR)
lemma AY:X Bi af 6:=U _ (I (F (H nM))) (Z (I (F (G lY))) Ag)
lemma LD:X 954207800 af 6:=U _ (G (I (H nM))) (Z (H (I (H nM))) AY)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MK:T js af 14 kP:=N (F (I (H nM))) (E (Y 4094 sK) (E (Y 4094 tf) (E (Y 4094 ti) (E (Y 4094 tq) (E LC (E (Y 4094 uO) (E (Y 4094 q2) (E (Y 4094 sJ) (E (Y 4094 uR) (E AP (E (Y 4094 uS) (E (Y 4094 r8) (E (Y 4094 uT) (E (Y 4094 s9) (E vH (E wu (E zl (E (Y 4094 uB) (E (Y 4094 rx) (E xL (E Ay (E AQ (E y5 (E (Y 4094 uy) (E AG (E vK (E (Y 4094 tb) (E (Y 4094 rs) (E (Y 4094 r6) (E (Y 4094 tp) (E (Y 4094 te) (E (Y 4094 sF) (E (Y 4094 r7) (E (Y 4094 tc) (E (Y 4094 td) (E (Y 4094 r9) (E (Y 4094 sG) (E (Y 4094 xG) (E (Y 4094 uW) (E xN (E (Y 4094 s8) (E (Y 4094 sD) (E (Y 4094 ta) (E wW (E y8 (E AH (E up (E wv (E (Y 4094 s5) (E (Y 4094 q1) (E xM (E vz (E (Y 4094 sE) (E y4 (E (Y 4094 qV) (E (Y 4094 qg) (E (Y 4094 ru) (E (Y 4094 rv) (E (Y 4094 sC) (E s4 (E LD (E wU (E AY J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR js mi mj jr jp 11 (Rq js mi jm af kP jr jp 0x279e79a69a69a69a69a69a69659659659659659659659659659659659659659249249249249249238e38e38e38a28a2 14) LB (all_first sL (Fn js mi mj jr jp 13) 9 LA (all_next sL (Fn js mi mj jr jp 13) 9 3 Lz (all_next sL (Fn js mi mj jr jp 13) 12 1 Ly Lx))))
lemma LX:X 23991418902 INP_ALL 5:=U _ (I (I (H nM))) (Y 2476 rt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ML:T js INP_ALL 14 kN:=N (G (G (F nM))) (E sK (E tq (E ti (E tf (E uS (E q2 (E uO (E sJ (E uR (E uT (E r8 (E rx (E uB (E xJ (E s9 (E uU (E uW (E tc (E uy (E AR (E tp (E sD (E td (E s8 (E ta (E sF (E uE (E r7 (E r9 (E tb (E rs (E r6 (E te (E sG (E xG (E q1 (E s5 (E sE (E qg (E vF (E qV (E ru (E rv (E sC (E uC (E sB (E wY (E sy (E uz (E p3 (E uu (E rY (E rj (E xI (E vh (E AI (E AC (E zZ (E wP (E LX (E sW (E sr (E sd J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR js mi mj jr jp 11 (Rq js mi jn INP_ALL kN jr jp 0x29a68a28a28a28a28a279e79e79e69a69a69a69a69a59659659659659659659659659659649249249238e38e38a28a2 14) LW (all_first o7 (Fn js mi mj jr jp 13) 5 LV (all_next o7 (Fn js mi mj jr jp 13) 5 1 LU (all_next o7 (Fn js mi mj jr jp 13) 6 1 LT (all_next o7 (Fn js mi mj jr jp 13) 7 5 LS (all_next o7 (Fn js mi mj jr jp 13) 12 1 LR (all_next o7 (Fn js mi mj jr jp 13) 13 1 LQ (all_next o7 (Fn js mi mj jr jp 13) 14 4 LP (all_next o7 (Fn js mi mj jr jp 13) 18 2 LO (all_next o7 (Fn js mi mj jr jp 13) 20 4 LN (all_next o7 (Fn js mi mj jr jp 13) 24 1 LM (all_next o7 (Fn js mi mj jr jp 13) 25 2 LL LK))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MN:X 68719476735 INP_ALL 14:=coverTop (masks:=MM) (by decide +kernel) (E LY (E LZ (E L0 (E L1 (E L2 (E L3 (E L4 (E L5 (E L6 (E L7 (E L8 (E L9 (E Ma (E Mb (E Mc (E Md (E Me (E Mf (E Mg (E Mh (E Mi (E Mj (E Mk (E Ml (E Mm (E Mn (E Mo (E Mp (E Mq (E Mr (E Mt (E Mu (E Mv (E Mw (E Mx (E My (E Mz (E MA (E MB (E MC (E MD (E ME (E MF (E MG (E MH (E MI (E MJ (E MK (E ML J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all MN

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
