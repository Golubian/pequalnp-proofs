import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125283__k15_aux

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
def TARGET_FULL : ℕ := 3468820813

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
lemma hGOAL_eq : enc (allCells.map (fun p => (3468820813 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev e2:=0xfffffffffffffff
abbrev e5:=869216307
abbrev e9:=15179385
abbrev eH:=0xffffffffffffffffffffffffffffffffffff
abbrev eI:=64356331579
abbrev eJ:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev eK:=68719476735
abbrev eL:=46903590955
abbrev eN:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev eP:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev eR:=51266718703
abbrev eS:=0xffffffffffffffffffffffffffffffffff
abbrev eU:=1073741823
abbrev eV:=63366479611
abbrev eZ:=1056698302
abbrev f0:=8726282760
abbrev f1:=715653162
abbrev f4:=67645734912
abbrev f5:=52626395136
abbrev f6:=60132540082
abbrev f7:=3464495437
abbrev f8:=1005563963
abbrev f9:=954433536
abbrev fC:=0x49460230e01a1887a07466c4683705
abbrev fE:=46892494891
abbrev fG:=0x7fffffffffffffff
abbrev fH:=732695275
abbrev fI:=1039654781
abbrev fK:=2181570690
abbrev fN:=16515072
abbrev fQ:=15032386446
abbrev fS:=596377635
abbrev fT:=0x1f19f1642e45546da3ce0e02428480481e00a12211232a3
abbrev fU:=0x49e31d01b19c79a4571552d68d43cb0c9848363061385
abbrev fV:=47802223266
abbrev fW:=0x4a46223210201a37564551542d73db0da25d3431c5211
abbrev fX:=0x19c2902041e22d670d68165f75310f0611553634578d4
abbrev fY:=0x48d5d25504ce50f591
abbrev fZ:=59993190455
abbrev fn:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fp:=29451091995
abbrev fq:=60954619954
abbrev fs:=1056964608
abbrev ft:=34905131040
abbrev fu:=0x49e31d01c19a79b4571562d48d53c524284334b7c93a3
abbrev fv:=698616425
abbrev fw:=13045809
abbrev fx:=3401711625
abbrev g0:=13048896
abbrev g1:=13844532
abbrev g2:=25087968704
abbrev g3:=42530404800
abbrev g5:=477103872
abbrev g6:=3397386249
abbrev g7:=0xffffffffffffffffffffffff
abbrev g8:=0x70480890ca10b14c
abbrev g9:=2080
abbrev gA:=258048
abbrev gD:=528222175
abbrev gF:=971480640
abbrev gG:=59993193920
abbrev gH:=17452565520
abbrev gI:=247595276
abbrev gJ:=809103026
abbrev gK:=0x65b34f78784a7c98088cc88b0434d5
abbrev gL:=0x20820820820820820820
abbrev gO:=1090785345
abbrev gP:=971477049
abbrev gQ:=43506204706
abbrev gR:=0x5556db3cf0c3249861
abbrev gS:=37590141120
abbrev gU:=49404185518
abbrev gV:=37590138915
abbrev gW:=46182170667
abbrev gX:=46892318763
abbrev gY:=46903593707
abbrev gZ:=38168309760
abbrev ga:=903303221
abbrev gb:=247595341
abbrev gc:=826146482
abbrev gp:=34359738367
abbrev gq:=42540466215
abbrev gr:=16357786575
abbrev gt:=3233939529
abbrev gu:=630456357
abbrev gv:=698613801
abbrev gw:=732692523
abbrev gx:=0x7fffffffffffff
abbrev h5:=9150170671482912
abbrev h6:=800852975
abbrev h7:=0x48e60231401a1887a05d27465506c450f683591705
abbrev h9:=133152
abbrev hB:=0x7ffffffffffffffffffffff
abbrev hC:=0x49e31b01c19d79a4551562d78d43c32458423611e3211
abbrev hE:=49073544045
abbrev hG:=11995709451
abbrev hH:=65250655922
abbrev hI:=54774411315
abbrev hJ:=62174760960
abbrev hO:=0x4866023051847837544572d68d56c83cb84935d7db3a3
abbrev hQ:=62292467770
abbrev hU:=25087967255
abbrev hY:=10750528
abbrev i0:=49392315310
abbrev i1:=20406076608
abbrev i7:=1048575
abbrev i8:=0x7ffffffffffffffffffffffff
abbrev iC:=4032
abbrev iD:=11537196
abbrev iE:=0x2c65553cf6db2430c98611c2181285
abbrev iF:=0x49660a31000419c7a274c64868970b
abbrev iG:=15711995
abbrev iH:=0x6226df6606a176472331018a004496
abbrev iJ:=0x1f1645546da3ce0e02488420a1123
abbrev iK:=0x1a60249430e1887a011d0dc15e09b
abbrev iL:=822947890
abbrev iM:=176160841
abbrev iN:=556534434
abbrev iO:=184550091
abbrev iP:=425984025
abbrev iQ:=620910912
abbrev iR:=0x47236226df7646a166049618a310
abbrev iS:=214040909
abbrev iT:=825613872
abbrev iV:=46903593664
abbrev iW:=29451093696
abbrev iX:=53700403200
abbrev iY:=44023582761
abbrev iZ:=57996438912
abbrev ib:=4363141380
abbrev ic:=3468820813
abbrev ik:=0x820820820820
abbrev il:=0x5d745114575d2cb8e3
abbrev im:=170601
abbrev io:=0x8e38235d751714508575d69d2cb20b451391
abbrev ip:=12714057
abbrev iq:=0x5556db3cf0c32498614d565b34f0431c97e1
abbrev ir:=0x8e35d72cb75d451145
abbrev iu:=698616384
abbrev iv:=545392672
abbrev iw:=920350080
abbrev ix:=2233928386592
abbrev iz:=4294967295
abbrev jA:=150995529
abbrev jB:=425985600
abbrev jC:=357826581
abbrev jD:=0xfffffffffffffffffffff
abbrev jE:=698781737
abbrev jF:=704815146
abbrev jG:=852172800
abbrev jH:=374867328
abbrev jI:=886259712
abbrev jP:=4980755
abbrev jQ:=2465328
abbrev jR:=0x20924924924924924923
abbrev ja:=3271557123
abbrev jb:=13578291
abbrev jc:=46268417
abbrev jd:=7633633728
abbrev ji:=0x20820820820820820820820
abbrev jv:=142606409
abbrev jw:=556010016
abbrev jx:=184550080
abbrev jy:=647498112
abbrev jz:=749734656
abbrev kA:=14909496
abbrev kB:=15978300
abbrev kC:=65447120640
abbrev kD:=0x1812852032441c22c6
abbrev kE:=38177341475
abbrev kF:=20406075411
abbrev kG:=27269529625
abbrev kH:=13847808
abbrev kI:=46892497600
abbrev kp:=10750569
abbrev kq:=0x19f2e42621e02212a3
abbrev kr:=44034162688
abbrev ks:=0x5d775d4511452cb8e3
abbrev kt:=49392126894
abbrev ku:=45108169386
abbrev kv:=0x10628c41259871e8a4
abbrev kw:=50175937454
abbrev kx:=11995710144
abbrev ky:=12901679746
abbrev kz:=31632656192
abbrev lA:=3388997641
abbrev lB:=7633633287
abbrev lC:=3456106829
abbrev lD:=1039654720
abbrev lg:=0x20820820820820820
abbrev lz:=9814671369
abbrev mD:=9175075
abbrev mE:=8521760
abbrev mF:=6555225
abbrev mG:=7341852
abbrev n0:=687868521
abbrev n1:=9168042098575652
abbrev nQ:=766774080
abbrev nR:=783813550
abbrev nS:=688036416
abbrev nT:=318767123
abbrev nU:=2145
abbrev nV:=357912597
abbrev nW:=167772233
abbrev nX:=721423083
abbrev nY:=251659215
abbrev nZ:=988520448
abbrev a1:=inpA 3773
abbrev a2:=inpA 1721
abbrev a3:=inpA 3662
abbrev a4:=inpA 3613
abbrev a5:=inpA 2282
abbrev a6:=inpA 2292
abbrev a7:=inpA 2015
abbrev a8:=inpA 658
abbrev a9:=inpA 987
abbrev aA:=inpA 2745
abbrev aB:=inpA 4027
abbrev aC:=inpA 4015
abbrev aD:=inpA 729
abbrev aE:=inpA 2129
abbrev aF:=inpA 2570
abbrev aG:=inpA 3229
abbrev aH:=inpA 3599
abbrev aI:=inpA 3292
abbrev aJ:=inpA 2649
abbrev aK:=inpA 2385
abbrev aL:=inpA 2673
abbrev aM:=inpA 665
abbrev aN:=inpA 2046
abbrev aO:=inpA 2045
abbrev aP:=inpA 2031
abbrev aQ:=inpA 2552
abbrev aR:=inpA 4029
abbrev aS:=inpA 3596
abbrev aT:=inpA 3357
abbrev aU:=inpA 1161
abbrev aV:=inpA 2979
abbrev aW:=inpA 2729
abbrev aX:=inpA 2641
abbrev aY:=inpA 3341
abbrev aZ:=inpA 1818
abbrev ac:=inpA 4031
abbrev ad:=inpA 2047
abbrev ae:=inpA 4094
abbrev af:=inpA 4087
abbrev ag:=inpA 3967
abbrev ah:=inpA 4063
abbrev ai:=inpA 3583
abbrev aj:=inpA 4093
abbrev ak:=inpA 4091
abbrev al:=inpA 4079
abbrev an:=inpA 3999
abbrev ao:=inpA 3071
abbrev ap:=inpA 3085
abbrev aq:=inpA 4030
abbrev ar:=inpA 3067
abbrev au:=inpA 3839
abbrev aw:=inpA 3959
abbrev ax:=inpA 3935
abbrev ay:=inpA 4023
abbrev az:=inpA 3581
abbrev b2:=inpA 561
abbrev b3:=inpA 2819
abbrev b4:=inpA 2595
abbrev b5:=inpA 2132
abbrev b6:=inpA 1169
abbrev b7:=inpA 2875
abbrev b8:=inpA 1365
abbrev b9:=inpA 2257
abbrev bA:=[(eL,10)]
abbrev bB:=[(gw,9)]
abbrev bC:=inpA 2390
abbrev bD:=inpA 3055
abbrev bE:=inpA 3063
abbrev bF:=inpA 3069
abbrev bG:=inpA 3070
abbrev bH:=inpA 2281
abbrev bI:=inpA 3551
abbrev bJ:=inpA 3567
abbrev bK:=inpA 3575
abbrev bL:=inpA 3579
abbrev bM:=inpA 3582
abbrev bN:=inpA 3807
abbrev bO:=inpA 3831
abbrev bP:=inpA 3835
abbrev bQ:=inpA 3838
abbrev bR:=inpA 3951
abbrev bS:=inpA 3965
abbrev bT:=inpA 3966
abbrev bU:=[(e5,10)]
abbrev bV:=[(iu,8)]
abbrev bW:=inpA 649
abbrev bX:=inpA 603
abbrev bY:=inpA 2600
abbrev bZ:=inpA 858
abbrev bd:=inpA 2713
abbrev bf:=inpA 531
abbrev bg:=inpA 177
abbrev bh:=inpA 1112
abbrev bi:=inpA 2631
abbrev bj:=inpA 771
abbrev bk:=inpA 3148
abbrev bl:=inpA 3039
abbrev bn:=inpA 2781
abbrev bo:=inpA 3661
abbrev bp:=inpA 931
abbrev bq:=inpA 3823
abbrev br:=inpA 3837
abbrev bs:=inpA 3963
abbrev bt:=inpA 3644
abbrev bu:=inpA 2643
abbrev bv:=inpA 2039
abbrev bw:=inpA 2043
abbrev bx:=[(fS,8)]
abbrev bz:=inpA 1625
abbrev c0:=[(10905190410,5)]
abbrev c1:=[(hG,8)]
abbrev c2:=[(gX,9)]
abbrev c3:=[(11998593035,9)]
abbrev c4:=[(gv,6),(38177341440,6),(gW,8),(ja,5),(lz,5)]
abbrev c5:=[(fH,9),(kx,6),(kp,6),(iV,9),(eL,10),(iu,8)]
abbrev c6:=[(fH,9),(kx,6),(kp,6),(iV,9),(eL,10)]
abbrev c7:=[(51266718656,11)]
abbrev c8:=[(gq,10),(eL,10)]
abbrev c9:=[(gU,10),(fv,9)]
abbrev cA:=[(gv,7),(562298913,5),(kp,7)]
abbrev cB:=[(kp,7),(gv,7),(698613760,5)]
abbrev cC:=[(fS,8),(45108166698,8),(46903590912,9)]
abbrev cD:=[(11010090,5),(mD,5),(596377600,5),(698613760,5),(f1,7),(gv,7)]
abbrev cE:=[(f1,7),(11534380,5),(iD,7),(jy,7),(jz,7),(647495718,7)]
abbrev cF:=[(698613760,5),(11534380,5),(iD,7),(gu,7),(664535079,9),(fv,9),(664537536,9),(nQ,9),(nR,10)]
abbrev cG:=[(10905190410,5),(6543114624,5),(fQ,7)]
abbrev cH:=[(10737418890,5)]
abbrev cI:=[(fQ,8)]
abbrev cJ:=[(jb,9)]
abbrev cK:=[(45108166698,8)]
abbrev cL:=[(855846963,9)]
abbrev cM:=[(323747859,8)]
abbrev cN:=[(jP,5),(nT,5)]
abbrev cO:=[(fw,7),(200753,5),(jP,5),(143395,5),(mD,5),(323825683,7),(12845105,5)]
abbrev cP:=[(f1,6),(45812809728,6),(jy,6),(10905190410,5),(6543114246,5),(15267267470,8),(gU,10),(6543114624,5)]
abbrev cQ:=[(50478189551,11)]
abbrev cR:=[(jC,7)]
abbrev cS:=[(11274987,8),(gv,7)]
abbrev cT:=[(iO,6),(f1,6),(596379840,6)]
abbrev cU:=[(gV,6),(44034162729,6)]
abbrev cV:=[(kp,6),(iO,6),(gw,8)]
abbrev cW:=[(iO,7)]
abbrev cX:=[(187433675,8)]
abbrev cY:=[(iO,6),(f1,6),(gv,6),(kp,6)]
abbrev cZ:=inpA 723
abbrev ca:=inpA 2650
abbrev cb:=inpA 2755
abbrev cc:=inpA 2779
abbrev cd:=inpA 2299
abbrev ce:=inpA 2810
abbrev cf:=inpA 1786
abbrev cg:=inpA 2809
abbrev ch:=inpA 3213
abbrev ci:=inpA 3084
abbrev cj:=inpA 2763
abbrev ck:=inpA 2874
abbrev cl:=inpA 2265
abbrev cm:=inpA 2653
abbrev cn:=inpA 2579
abbrev co:=inpA 3420
abbrev cp:=inpA 3612
abbrev cq:=inpA 3325
abbrev cr:=inpA 3836
abbrev cs:=inpA 593
abbrev ct:=inpA 1649
abbrev cu:=inpA 1529
abbrev cv:=inpA 2297
abbrev cw:=inpA 923
abbrev cx:=inpA 3676
abbrev cy:=inpA 3279
abbrev cz:=inpA 3116
abbrev d0:=[(32220120990,10),(g2,10),(eL,10),(fZ,12),(f5,7),(i0,10),(fp,10),(hJ,10),(hQ,10),(fE,10),(iZ,10),(g3,10)]
abbrev d1:=[(425985625,9),(920346678,10),(gU,10),(kG,9),(40358906176,9)]
abbrev d2:=[(gF,10),(869219520,10),(903306560,10)]
abbrev d3:=[(e9,10),(ga,10),(e5,10)]
abbrev d4:=[(971480697,11),(771943342,10)]
abbrev d5:=[(iw,10),(gF,10)]
abbrev d6:=[(425985625,9),(920346678,10)]
abbrev d7:=[(f8,11)]
abbrev d8:=[(gF,10)]
abbrev d9:=[(kB,10)]
abbrev dA:=[(971480697,11),(kC,11),(64440487740,11),(ga,10),(hE,12),(gD,12)]
abbrev dB:=[(iP,6),(gv,6),(fw,7)]
abbrev dC:=[(gu,6),(620908581,6),(jC,6),(fw,7)]
abbrev dD:=[(688033833,6),(gv,6)]
abbrev dE:=inpA 3740
abbrev dF:=inpA 1257
abbrev dG:=[(eL,10),(e5,10),(fp,10),(fE,10),(hI,10),(hJ,10),(hQ,10),(gP,9),(61218459705,9),(gX,9),(jb,8),(gW,8),(kE,8),(28998107163,8),(38168309795,8),(f5,8),(323825683,7),(jE,7),(nZ,7),(54774411264,7),(54539264000,7),(fw,7),(iX,7),(gv,6),(f1,6),(45812809728,6),(gV,6),(iP,6),(44034162729,6),(hG,6),(38177341440,6),(gZ,6),(f9,6),(kA,6),(688033833,6),(37581107235,6),(kF,6),(26850099225,6),(iY,6),(443023386,6),(28360310784,6),(20724842496,6),(jF,6),(45801971712,6),(kr,5),(mD,5),(lz,5),(ja,5),(jP,5),(nT,5),(200753,5),(143395,5),(12845105,5)]
abbrev dH:=[(jA,5)]
abbrev dI:=[(gW,8),(26850099225,6),(iY,6),(fw,8),(eL,10),(562298913,5),(lz,5),(mD,5),(jP,5),(200753,5),(29444014107,9),(11811205131,6),(28998107163,8)]
abbrev dJ:=[(fE,11)]
abbrev dK:=[(jB,8),(iu,8),(f9,7),(nS,8),(g0,7)]
abbrev dL:=[(gF,11)]
abbrev dM:=[(f8,12)]
abbrev dN:=[(fp,11)]
abbrev dO:=[(eL,10),(e5,10),(fp,10),(fE,10),(hI,10),(hJ,10),(gP,9),(jb,8),(gW,8),(28998107163,8),(323825683,7),(jE,7),(nZ,7),(54774411264,7),(54539264000,7),(fw,7),(f5,7),(gv,6),(f1,6),(45812809728,6),(gV,6),(iP,6),(44034162729,6),(hG,6),(38177341440,6),(gZ,6),(f9,6),(kA,6),(688033833,6),(37581107235,6),(kF,6),(26850099225,6),(iY,6),(iX,6),(443023386,6),(28360310784,6),(20724842496,6),(jF,6),(45801971712,6),(kr,5),(mD,5),(lz,5),(ja,5),(jP,5),(nT,5),(200753,5),(143395,5),(12845105,5)]
abbrev dP:=[(hG,8),(fQ,8),(jd,8)]
abbrev dQ:=[(e5,10),(gU,10),(hQ,10),(jG,7),(iZ,10),(eL,10),(g2,10),(fE,10),(hU,10),(i0,10),(g3,10)]
abbrev dR:=[(hQ,10),(eL,10)]
abbrev dS:=[(44711448617,9),(63265546298,11)]
abbrev dT:=[(eL,10),(hQ,10)]
abbrev dU:=[(eL,10),(fp,10)]
abbrev dV:=[(kG,9),(45812809770,9)]
abbrev dW:=[(460062747,9)]
abbrev dX:=[(hQ,10)]
abbrev dY:=inpA 2553
abbrev dZ:=[(eL,9),(fE,9),(iX,6),(kA,6),(f9,6),(fw,6),(f5,6),(443023386,6),(28360310784,6),(20724842496,6),(26850099225,6),(iP,6),(jF,6),(37581107235,6),(iY,6),(688033833,6),(45801971712,6),(gZ,6),(fp,9),(kF,6),(nZ,7),(54774411264,7),(54539264000,7)]
abbrev da:=[(42540468672,10)]
abbrev db:=[(kw,11)]
abbrev dc:=inpA 753
abbrev dd:=inpA 497
abbrev de:=inpA 754
abbrev df:=[(iO,6)]
abbrev dg:=inpA 979
abbrev dh:=[(fQ,6),(jd,6),(14176748352,6),(lB,6),(kx,6),(hG,6),(iO,6),(nY,7),(14176748365,7),(15267267470,8)]
abbrev di:=[(fQ,6),(jd,6),(14176748352,6),(lB,6),(kx,6),(hG,6),(iO,6),(nY,7),(14176748365,7)]
abbrev dj:=inpA 1914
abbrev dk:=[(gV,6),(38177341440,6),(gv,6),(hG,6),(45812809728,6),(f1,6),(44034162729,6)]
abbrev dl:=[(gr,9),(iV,9),(eL,10),(fH,9),(gv,6),(44034162729,6),(fQ,6),(jd,6),(14176748352,6),(jy,6),(kx,6),(hG,6),(49085156160,9),(gq,9),(187433675,8)]
abbrev dm:=[(gr,9),(iV,9),(eL,9),(fH,9),(gv,6),(44034162729,6),(fQ,6),(jd,6),(14176748352,6),(jy,6),(kx,6),(hG,6),(49085156160,9),(gq,9),(nY,7)]
abbrev dn:=[(g0,8)]
abbrev dp:=[(mF,6)]
abbrev dq:=[(fw,7)]
abbrev dr:=[(fw,7),(6657625,7),(15179328,8),(im,7)]
abbrev ds:=[(fw,8)]
abbrev dt:=[(fw,7),(12845105,5),(mF,7),(im,6),(kp,6),(6657625,7),(g0,7)]
abbrev du:=[(15179328,8),(6657625,7),(fw,7),(g0,7),(kp,6),(im,6),(mF,6),(kA,6),(hY,5),(200753,5),(12845105,5)]
abbrev dv:=[(51254590447,12),(gw,9),(gW,9),(nQ,9),(kB,10),(ga,10)]
abbrev dw:=[(kA,6),(fw,6),(f9,6),(iP,6),(688033833,6)]
abbrev dx:=[(f9,6),(fw,6),(kA,6),(460062747,9),(gP,10)]
abbrev dy:=[(f9,6),(fw,6),(kA,6),(460062747,9)]
abbrev dz:=[(e9,10)]
abbrev e0:=[63,iC,gA,fN,fs,gO,fK,f0,gH]
abbrev e1:=[63,gA,fN,fs,f4,fK,gH,ft]
abbrev e3:=[63,gA,fs,f4]
abbrev e4:=[63,iC,fN,f4,fK,ib,f0,ft]
abbrev e6:=[63,iC,gA,fN,f4,fK,gH,ft]
abbrev e7:=[63,iC,gA,fN,fs,fK,f0,gH]
abbrev e8:=[63,iC,gA,fN,fs,fK,ib,gH]
abbrev eA:=[(37581109440,6),(iY,6),(g0,6),(im,6),(i1,6),(kF,6),(mF,6),(iX,6),(hQ,10)]
abbrev eB:=[(37581109440,6),(iY,6),(g0,6),(im,6),(i1,6),(kF,6),(mF,6),(iX,6),(iG,10)]
abbrev eC:=[(37581109440,6),(iY,6),(g0,6),(im,6),(i1,6),(kF,6),(mF,6),(iX,6)]
abbrev eD:=inpA 1530
abbrev eE:=inpA 2550
abbrev eF:=inpA 2806
abbrev eG:=[(66537906045,13),(eU,13),(51254590447,12),(33814218719,12),(eR,12),(gG,12),(fZ,12),(eI,12),(fI,11),(eZ,11),(eV,11),(67628691328,11),(65514495869,11),(gD,10),(g2,9),(hU,9),(gq,9),(fp,9),(fE,9),(42530402343,9),(g3,9),(gr,9),(49073544000,9),(721599211,9),(kI,9),(kz,9),(460064475,9),(iW,9),(49085156160,9),(fH,9),(eL,9),(iV,9),(nY,7),(14176748365,7),(jE,7),(nZ,7),(kx,6),(iO,6),(14176748352,6),(jd,6),(hG,6),(39728599077,6),(37581109440,6),(41439879168,6),(f1,6),(738380544,6),(183084,6),(jF,6),(fQ,6),(g0,6),(23997186048,6),(374865942,6),(i1,6),(mG,6),(g5,6),(mF,6),(22554083349,6),(f9,6),(44034162729,6),(22554084672,6),(kH,6),(kA,6),(f5,6)]
abbrev eM:=[63,iC,gA,fN,fs,gO,fK,ib,f0,gH,ft]
abbrev eO:=[63,iC,fN,fs,f4,gO,fK,ib,f0,ft]
abbrev eQ:=[63,iC,gA,fN,fs,gO,fK,ib,f0,gH]
abbrev eT:=[63,gA,fN,fs,f4,gO,fK,f0,gH,ft]
abbrev eW:=[63,gA,fN,fs,f4,fK,f0,gH,ft]
abbrev eX:=[63,iC,fN,fs,f4,fK,ib,f0,ft]
abbrev eY:=[63,gA,fN,fs,f4]
abbrev ea:=[(nY,7),(jH,6),(374865942,6),(jC,6),(mG,6),(460064475,9)]
abbrev eb:=[(e9,9)]
abbrev ec:=[(g1,7),(988524218,10)]
abbrev ed:=[(jF,7),(iw,9)]
abbrev ee:=[(jI,7),(f9,7),(jG,7)]
abbrev ef:=[(jH,7),(iD,7)]
abbrev eg:=[(mG,7)]
abbrev eh:=[(kH,7)]
abbrev ei:=[(iw,9),(1022611200,9)]
abbrev ej:=[(mG,6),(g5,6),(443023386,6),(183084,6),(jy,6),(637689894,6),(jF,6),(jG,7)]
abbrev ek:=[(mG,6),(g5,6),(443023386,6),(183084,6),(jy,6),(637689894,6),(jF,6),(f9,7)]
abbrev el:=[(mG,6),(g5,6),(443023386,6),(183084,6),(jy,6),(637689894,6),(jF,6)]
abbrev em:=[(jE,7),(mF,6),(kH,6),(g0,6),(g5,6),(iP,6),(738380544,6),(iQ,6),(jz,6),(gu,6),(im,6),(kp,6),(903306560,10),(gF,10)]
abbrev en:=[(jE,7),(mF,6),(kH,6),(g0,6),(g5,6),(iP,6),(738380544,6),(iQ,6),(jz,6),(gu,6),(im,6),(kp,6),(gF,10)]
abbrev eo:=[(jE,7),(mF,6),(kH,6),(g0,6),(g5,6),(iP,6),(738380544,6),(iQ,6),(jz,6),(gu,6),(im,6),(kp,6),(971480697,11)]
abbrev ep:=[(jE,7),(mF,6),(kH,6),(g0,6),(g5,6),(iP,6),(738380544,6),(iQ,6),(jz,6),(gu,6),(im,6),(kp,6),(ga,10)]
abbrev er:=[(jE,7),(gu,6),(gv,6),(fw,6),(kp,6),(iD,6),(jz,6),(jC,6),(im,6),(iP,6),(mF,6),(iQ,6),(g0,6),(f9,6),(g1,6),(kA,6),(688033833,6),(g5,6),(738380544,6),(183084,6),(mG,6),(jI,6),(kH,6),(620908581,6)]
abbrev es:=[(gD,10),(eZ,11),(fI,11),(jI,6),(jz,6),(637692288,6),(637689894,6),(gu,6),(iQ,6),(620908581,6),(jH,6),(374865942,6),(kH,6),(g1,6),(iD,6),(mF,6),(fH,9),(183084,6),(721599211,9)]
abbrev et:=[(iX,7),(61218459705,9)]
abbrev eu:=[(gV,7),(mF,7)]
abbrev ev:=[(iY,7),(hI,9)]
abbrev ew:=[(kA,7),(hI,9)]
abbrev ex:=[(im,7)]
abbrev ey:=[(i1,7)]
abbrev ez:=[(54774414528,9),(e9,9)]
abbrev f2:=[63,iC,fN,f4]
abbrev f3:=[63,iC,gA]
abbrev fA:=[63,iC,gA,fs]
abbrev fB:=[63,gA,fN,fs,gH]
abbrev fD:=[63,iC,fN,f4,ib]
abbrev fF:=[63,iC,gA,fN,fs,f4,gO,fK,ib,f0,gH,ft]
abbrev fJ:=[63,iC,gA,fs,f4,gO,fK,ib,f0,gH,ft]
abbrev fM:=[63,iC,gA,fN,fs,f4,gO,ib,f0,gH,ft]
abbrev fO:=[63,iC,gA,fN,fs,f4,gO,fK,ib,f0,gH]
abbrev fP:=[63,iC,gA,fN,fs]
abbrev fR:=[fK,f0,ft]
abbrev fa:=[63,gA,fN,fs,f4,fK,gH]
abbrev fb:=[63,iC,fN,f4,fK,ib,f0]
abbrev fc:=[63,iC,gA,fN,f4,gH,ft]
abbrev fd:=[63,gA,fN,fs]
abbrev fe:=[63,iC,gA,fN,fs,fK,gH]
abbrev ff:=[63,iC,gA,fN,fs,ib,gH]
abbrev fg:=[63,gA,fN,f4,gH,ft]
abbrev fh:=[63,iC,gA,fN,f4,fK,f0,gH,ft]
abbrev fj:=[63,gA,fN,fs,f4,gH]
abbrev fk:=[63,iC,gA,fN,fs,fK,ib,f0,gH]
abbrev fl:=[63,gA,fN,fs,ib,gH]
abbrev fm:=[f4]
abbrev fo:=[63,iC,fN,f4,fK,ib]
abbrev fr:=[63,iC,gA,fN,fs,gH]
abbrev fy:=[63,gA,f4]
abbrev fz:=[63,gA,fN,f4,ft]
abbrev g4:=[gA,fN,f4]
abbrev gB:=[63,fN,fs,f4]
abbrev gC:=[iC,gA,fs]
abbrev gE:=[63,gA]
abbrev gM:=[63,gA,fs]
abbrev gN:=[63,gA,fN,f4]
abbrev gT:=[63,gA,fN]
abbrev gy:=[63,f4]
abbrev gz:=[63,fN,f4]
abbrev h8:=[fN,63,gA,fs,f4]
abbrev hV:=[iC,fs]
abbrev hW:=[fK,ft]
abbrev hX:=[gO,fK,f0,ft]
abbrev hZ:=[63,iC]
abbrev hk:=[63,iC,gA,fN]
abbrev iA:=[iC,f4]
abbrev iB:=[fs,63,gA,f4]
abbrev ia:=[iC]
abbrev ie:=[fN,f4]
abbrev ii:=[63,iC,f4]
abbrev ij:=[63,iC,fs]
abbrev it:=[gA,f4]
abbrev iy:=[iC,gA]
abbrev jm:=[ft]
abbrev ly:=[63]
abbrev lH:List St:=(Rt h6 243269965 cF ad i8 h5 9440581362272678 11).flatMap (kidsL h6 i8 h5 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma om:(Rt h6 243269965 cF ad i8 h5 9440581362272678 11).all (fun s=>!isGoalW 243269965 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ol:(lH.take 32).all (Fn h6 243269965 557583010 i8 h5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oj:(lH.drop 32).all (Fn h6 243269965 557583010 i8 h5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gf:((((((((((checkNodeS fS 41943041 554434594 262143 0 0 7 [])&&(chkTr (unpackSw 0x49662231c00419078a7644642e46ca3e26603601e06a13a12217234232a3) 45108166698 fS aw aE))&&(aE.all (fun a=>aw.contains a)))&&(checkNodeS gu 75497477 554958880 i7 0 0 6 []))&&((((chkTr (unpackSw 0x50649e4d254c5a438331b3433c944642108401c0490ca14c12269c65c6c771f1ca2a08227e2) gv gu ad aK)&&(aK.all (fun a=>af.contains a)))&&(checkNodeS hY 8388672 2361856 255 0 0 4 []))&&(chkTr (unpackSw 0x4866043020031837857564541552d58d73da0db25b85d04f1cf7d108980b10b) 562298913 hY ae aF)))&&((((aF.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x51348d4d95475c159f38d35b3c944342108105e0cc12469f62165d6cb76472322119f1e32632e42a081f863) fw gu ac aK))&&(chkTr (unpackSw 0x48661e30c0181927a45426da3c80d424e8604c365b3490551cf7e150569d38b097211823) kp fw ad ap))&&(ap.all (fun a=>ac.contains a))))&&((((checkNodeS fv jv jw gp h9 137441 8 cA)&&(aN.all (fun a=>ad.contains a)))&&(aN.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x48a61631001c1847a25c474a4501562dc8e25486d43ce0da24286050968908958b70b10b) iu fS aO aE)))&&(((((((checkNodeS fv jv jw gp 32 32 8 bV)&&(chkTr (unpackSw 0x4990075dc75645014a2c48e255a6d43ce0c82428604da04851b08959d10b) iu fS aP aE))&&(chkTr (unpackSw 0x48661e31200c1987a45c475c45014a2d68e25426da3ce0c82548604c204850308958510b) 11010090 hY ad aF))&&(chkTr (unpackSw 0x74c2c66ca2444d334d6471c10597df51338d68121908781f70b285) 698613760 11010090 ad bW))&&((((bW.all (fun a=>ad.contains a))&&(checkNodeS fv jv jw gp h9 145505 8 cB))&&(ad.all (fun a=>a==fs||aP.contains a)))&&(ij.all (fun r=>[fs,63,iC].contains r))))&&((((ad.all (fun a=>a==iC||aO.contains a))&&(hZ.all (fun r=>[iC,63].contains r)))&&(ad.all (fun a=>a==63||aN.contains a)))&&(chkTr (unpackSw 0x49e31b01a19c79d4551542d68d75576dd3e10e02628634d565b34f04f1e17d13832118052a3) 46903590912 fv af bX)))&&((((bX.all (fun a=>ad.contains a))&&(checkNodeS eL g6 gQ fG h9 137378 10 cC))&&(aw.all (fun a=>af.contains a)))&&(chkTr (unpackSw hC) eL eL a7 aL))))&&(((((((aL.all (fun a=>aw.contains a))&&(chkKill eL 10 14 a7))&&(checkNodeS jx 167772224 16777856 511 0 0 4 []))&&(chkTr (unpackSw 0x49e60631200c1987a45c674c55c6c40ca4db64334f0491d57e150368959d70510b) 11534380 jx ad a8))&&((((a8.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x49e61230601818c7a45dc7504441562ca8e25446c43c44db64f3430551c97e151d69138509720b823585705405) f1 fw ad ap))&&(chkTr (unpackSw 0x7462c65553cf6c325b0c98614d534f6491c305b7e1601181705285) iD f1 ad aM))&&(aM.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x7465553cf6c32490db8614d334d6411c70597df705) gu f1 ad aM)&&(chkTr (unpackSw 0x48661e31200c1987a45cc14c5426da3ce0c82548604c804850308958510b) mD hY ad aF))&&(chkTr (unpackSw kq) kr hY ac aF))&&(chkTr (unpackSw 0x79849e1a460c31200685e54c2586e43d20c67cc4e41de65835204689759d29d81551b21b) 596377600 kr ad bY)))&&((((bY.all (fun a=>ac.contains a))&&(checkNodeS gw 176160777 556531746 gp ft 35996448995 8 cD))&&(chkTr (unpackSw gR) 664535079 gw ad aD))&&(aD.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x714c5556db3cf0c92438614d565b34f0431c97e108910b) nQ gw ad aD)&&(chkTr (unpackSw 0x5543ce6da2480c2860) 664537536 nQ ad bZ))&&(bZ.all (fun a=>ad.contains a)))&&(chkTr (unpackSw iE) jy f1 ad aM))&&((((chkTr (unpackSw 0x2c65553cf6db2430c98614d534f65b1c90437e1203181285) jz f1 ad aM)&&(chkTr (unpackSw 0x5553cf6db2490c3861) 647495718 f1 ad aM))&&(checkNodeS nR 243269900 540543650 fG ft 37086701858 9 cE))&&(checkNodeS h6 243269965 557583010 i8 h5 9440581362272678 11 cF)))&&((((chkKill h6 11 14 aP)&&(aP.all (fun a=>ad.contains a)))&&(chkKill h6 11 14 bv))&&(bv.all (fun a=>ad.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma jS:X fS aw 7:=O (G (G (G gf))) J (by decide +kernel)
lemma mL:X 45108166698 aw 7:=U _ (H (G (G gf))) (Z (F (G (G gf))) jS)
lemma kJ:X gu af 6:=O (I (G (G gf))) J (by decide +kernel)
lemma lh:X gv ad 6:=U _ (G (H (G gf))) (Z (H (H (G gf))) kJ)
lemma jT:X hY ac 4:=O (F (H (G gf))) J (by decide +kernel)
lemma mH:X 562298913 ae 4:=U _ (I (H (G gf))) (Z (G (F (G gf))) jT)
lemma ig:X fw ac 6:=U _ (H (F (G gf))) (Z (H (H (G gf))) kJ)
lemma mI:X kp ad 6:=U _ (F (F (G gf))) (Z (I (F (G gf))) ig)
lemma n8:T fv aN 8 []:=N (G (I (G gf))) (E (Z (H (I (G gf))) lh) (E (Z (F (I (G gf))) mH) (E (Z (H (I (G gf))) mI) J))) (by decide +kernel)
lemma n2:X iu aO 7:=U _ (I (I (G gf))) (Z (F (G (G gf))) jS)
lemma n6:T fv aO 8 ly:=N (G (G (H gf))) (E n2 J) (by decide +kernel)
lemma n3:X iu aP 7:=U _ (H (G (H gf))) (Z (F (G (G gf))) jS)
lemma n4:T fv aP 8 hZ:=N (G (G (H gf))) (E n3 J) (by decide +kernel)
lemma mJ:X 11010090 ad 4:=U _ (F (G (H gf))) (Z (G (F (G gf))) jT)
lemma lE:X 698613760 ad 4:=U _ (I (G (H gf))) (Z (G (H (H gf))) mJ)
lemma n5:T fv ad 8 ij:=N (H (H (H gf))) (E mI (E lh (E lE J))) (by decide +kernel)
lemma n7:T fv ad 8 hZ:=B fs (F (H (H gf))) n4 (rootFree_reqMono (I (H (H gf))) n5)
lemma n9:T fv ad 8 ly:=B iC (G (F (H gf))) n6 (rootFree_reqMono (H (F (H gf))) n7)
lemma oa:T fv ad 8 []:=B 63 (F (F (H gf))) n8 n9
lemma mK:X fv ad 8:=subRefuteFrom_of_rootFree oa
lemma ob:X 46903590912 af 8:=U _ (I (F (H gf))) (Z (G (I (H gf))) mK)
lemma kb:X eL aw 10:=O (H (I (H gf))) (E jS (E mL (E (Z (F (I (H gf))) ob) J))) (by decide +kernel)
lemma oc:X eL a7 10:=U _ (I (I (H gf))) (Z (G (G (F gf))) kb)
lemma v7:T eK a7 14 eQ:=killP (H (G (F gf))) oc
lemma mM:X jx ac 4:=O (F (G (F gf))) J (by decide +kernel)
lemma mN:X 11534380 ad 4:=U _ (I (G (F gf))) (Z (G (H (F gf))) mM)
lemma jU:X f1 ad 6:=U _ (H (H (F gf))) (Z (I (F (G gf))) ig)
lemma mO:X iD ad 6:=U _ (F (H (F gf))) (Z (I (H (F gf))) jU)
lemma on:X gu ad 6:=U _ (G (F (F gf))) (Z (I (H (F gf))) jU)
lemma od:X mD ad 4:=U _ (H (F (F gf))) (Z (G (F (G gf))) jT)
lemma lF:X kr ac 4:=U _ (F (F (F gf))) (Z (G (F (G gf))) jT)
lemma oe:X 596377600 ad 4:=U _ (I (F (F gf))) (Z (G (I (F gf))) lF)
lemma je:X gw ad 8:=O (H (I (F gf))) (E mJ (E od (E oe (E lE (E jU (E lh J)))))) (by decide +kernel)
lemma oo:X 664535079 ad 8:=U _ (F (I (F gf))) (Z (I (I (F gf))) je)
lemma lG:X nQ ad 8:=U _ (G (G (I gf))) (Z (I (I (F gf))) je)
lemma oq:X 664537536 ad 8:=U _ (H (G (I gf))) (Z (F (G (I gf))) lG)
lemma og:X jy ad 6:=U _ (I (G (I gf))) (Z (I (H (F gf))) jU)
lemma oh:X jz ad 6:=U _ (G (H (I gf))) (Z (I (H (F gf))) jU)
lemma oi:X 647495718 ad 6:=U _ (H (H (I gf))) (Z (I (H (F gf))) jU)
lemma mP:X nR ad 9:=O (F (H (I gf))) (E jU (E mN (E mO (E og (E oh (E oi J)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kK:X h6 ad 11:=O (I (H (I gf))) (E lE (E mN (E mO (E on (E oo (E mK (E oq (E lG (E mP J))))))))) (expandR h6 243269965 557583010 i8 h5 8 (Rt h6 243269965 cF ad i8 h5 9440581362272678 11) om (all_first lH (Fn h6 243269965 557583010 i8 h5 10) 32 ol oj))
lemma v8:T eK aP 14 [63,iC,gA,fN,f4,gO,fK,ib,f0,gH]:=killP (G (F (I gf))) (Z (H (F (I gf))) kK)
lemma v9:T eK bv 14 [63,iC,gA,fs,f4,gO,fK,ib,f0,gH]:=killP (F (F (I gf))) (Z (I (F (I gf))) kK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gg:((((((((((chkTr (unpackSw ks) gD h6 ao a9)&&(a9.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x1b49e31d19c79a10f59229088e0614e41e20c954c155) hE gD ak a9))&&(a9.all (fun a=>ao.contains a)))&&((((chkKill hE 11 14 bw)&&(bw.all (fun a=>ak.contains a)))&&(chkKill h6 11 14 aO))&&(aO.all (fun a=>ad.contains a))))&&((((chkKill h6 11 14 aN)&&(checkNodeS gv 142606345 556007456 i7 0 0 5 []))&&(chkTr (unpackSw fC) f1 gv INP_ALL aJ))&&(chkTr (unpackSw 0x49460831a02018e78274c44c1645546ce3c80c225a8600606893890a170b40b123) gS gv INP_ALL aJ)))&&((((chkTr (unpackSw 0x79a4941a060830e00284855425a6e03ce0c28de2de89d29d81b21b) 45812809728 gS INP_ALL a5)&&(chkTr (unpackSw iE) jy f1 INP_ALL bd))&&(checkNodeS jA 134217801 16777728 255 0 0 4 []))&&(chkTr (unpackSw kq) lz jA ac bf)))&&(((((((bf.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x7a049418860230e01a6c4746705683) 10905190410 lz ag b2))&&(b2.all (fun a=>ac.contains a)))&&(chkTr (unpackSw fT) ja jA ac bf))&&((((chkTr (unpackSw 0x2018830e49460279a0611c934f4d56437db0e26e2123723164764) 6543114246 ja ag bg)&&(bg.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x2018230e49460879a0611c334f4d56497db08921b6a10e22626e21232a37231642e4764) 6543114624 ja ag bg))&&(chkTr (unpackSw 0x48261430802019a78e5c37554491612db8cf5606c23da0ce2548484e164335b04f1d57c950569738b0a321d811) fQ fw ag ap)))&&((((checkNodeS 15267267470 2382364940 12884902530 gp h9 133282 7 cG)&&(chkTr (unpackSw 0x4a261f3240211a07a35c47614461432c28c554a6e03c20c924884b4c864b3490557d75176a33a10a320b81d705423) 10737418890 hY ah aF))&&(checkNodeS fQ 2147483916 12884902530 i7 32 34 7 cH))&&(ax.all (fun a=>ah.contains a))))&&((((checkNodeS kt 2147483916 47244642978 iz 32 32 8 cI)&&(chkTr (unpackSw 0x49c60a3220161907845da7484601542ce8c255d6cb3e30d72518454d166335704b1c57dd50569738b0a321d811) jb kt aq b3))&&(b3.all (fun a=>ax.contains a)))&&(checkNodeS e5 jc iL gx 32 32 9 cJ))))&&(((((((checkNodeS ku 2155872264 42952297122 134217727 32 32 8 cK)&&(chkTr (unpackSw 0x6163150141977985d47444431422c58c23db0da25d85a4d565b34f04f1d17c351769d38909120b8054052a3) 855846963 ku aB b4))&&(b4.all (fun a=>aw.contains a)))&&(checkNodeS e5 jc iL gx 32 32 9 cL))&&((((chkTr (unpackSw fC) fS fS ay aE)&&(checkNodeS e5 jc iL gx 32 33 9 bx))&&(chkTr (unpackSw 0x48c61e3180121867a45c644c5486da3d40ce2428604c234850938908958b40b10b) nS fS az aE))&&(chkTr (unpackSw 0x75d3133d63543954574187938567d48158d88972cb0130d6054095157118) jB nS az b5)))&&((((b5.all (fun a=>az.contains a))&&(chkTr (unpackSw 0x819a30e4946027a00491db34f4d56437e108a21c3905166848220ca25c10b29d14c2de) 323747859 jB aC bh))&&(bh.all (fun a=>az.contains a)))&&(checkNodeS e5 jc iL gx 32 33 9 cM)))&&((((chkTr (unpackSw 0x75d775d45114b2c58e35546da3ce0c82428604d765d3510451cb7e351769d39108520b82310b) jP hY ac aF)&&(chkTr (unpackSw 0x4990451cb3514dd6577e351b55c5de) nT jP ac aU))&&(aU.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x60d48d7115910466524de3581cc7e40c66d85523de24c86468f50f) 200753 nT ac b6))))&&(((((((b6.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x3133543953d610628c41859271e8a4) 143395 jP ac aU))&&(chkTr (unpackSw kv) mD jP ac aU))&&(checkNodeS 323825683 37748737 286076946 134217727 g9 nU 6 cN))&&((((chkTr (unpackSw 0x4990075dc75645014a2c48e24dd65735104b1c57e351769d39108520b82359d10b) 12845105 jx ac a8)&&(checkNodeS e5 jc iL gx ix 2511021951266 9 cO))&&(ac.all (fun a=>a==fs||aC.contains a)))&&(fd.all (fun r=>[fs,63,gA,fN].contains r))))&&((((ac.all (fun a=>a==fN||ay.contains a))&&(gT.all (fun r=>[fN,63,gA].contains r)))&&(ac.all (fun a=>a==gA||aB.contains a)))&&(gE.all (fun r=>[gA,63].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma jV:X gD ao 11:=U _ (G (G (G gg))) (Z (H (G (G gg))) kK)
lemma kL:X hE ak 11:=U _ (F (G (G gg))) (Z (I (G (G gg))) jV)
lemma wc:T eK bw 14 [63,iC,fN,fs,f4,gO,fK,ib,f0,gH]:=killP (G (H (G gg))) (Z (H (H (G gg))) kL)
lemma wd:T eK aO 14 [63,gA,fN,fs,f4,gO,fK,ib,f0,gH]:=killP (F (H (G gg))) (Z (I (H (G gg))) kK)
lemma we:T eK aN 14 [iC,gA,fN,fs,f4,gO,fK,ib,f0,gH]:=killP (G (F (G gg))) (Z (H (I (G gf))) kK)
lemma iI:X gv INP_ALL 5:=O (H (F (G gg))) J (by decide +kernel)
lemma jf:X f1 INP_ALL 5:=U _ (F (F (G gg))) (Y 2649 iI)
lemma kM:X gS INP_ALL 5:=U _ (I (F (G gg))) (Y 2649 iI)
lemma ll:X 45812809728 INP_ALL 5:=U _ (G (I (G gg))) (Y 2282 kM)
lemma kc:X jy INP_ALL 5:=U _ (H (I (G gg))) (Y 2713 jf)
lemma lI:X jA ac 4:=O (F (I (G gg))) J (by decide +kernel)
lemma kN:X lz ac 4:=U _ (I (I (G gg))) (Z (G (G (H gg))) lI)
lemma lJ:X 10905190410 ag 4:=U _ (H (G (H gg))) (Z (F (G (H gg))) kN)
lemma kO:X ja ac 4:=U _ (I (G (H gg))) (Z (G (G (H gg))) lI)
lemma oI:X 6543114246 ag 4:=U _ (G (H (H gg))) (Z (H (H (H gg))) kO)
lemma mQ:X 6543114624 ag 4:=U _ (F (H (H gg))) (Z (H (H (H gg))) kO)
lemma os:X fQ ag 6:=U _ (I (H (H gg))) (Z (I (F (G gf))) ig)
lemma mT:X 15267267470 ag 7:=O (G (F (H gg))) (E lJ (E mQ (E os J))) (by decide +kernel)
lemma ot:X 10737418890 ah 4:=U _ (H (F (H gg))) (Z (G (F (G gf))) jT)
lemma li:X fQ ax 7:=O (F (F (H gg))) (E (Z (I (F (H gg))) ot) J) (by decide +kernel)
lemma ou:X kt ax 8:=O (G (I (H gg))) (E li J) (by decide +kernel)
lemma ov:X jb aq 8:=U _ (H (I (H gg))) (Z (F (I (H gg))) ou)
lemma oF:T e5 aq 9 []:=N (I (I (H gg))) (E ov J) (by decide +kernel)
lemma ow:X ku aw 8:=O (G (G (F gg))) (E mL J) (by decide +kernel)
lemma ox:X 855846963 aB 8:=U _ (H (G (F gg))) (Z (F (G (F gg))) ow)
lemma oD:T e5 aB 9 ly:=N (I (G (F gg))) (E ox J) (by decide +kernel)
lemma mR:X fS ay 7:=U _ (G (H (F gg))) (Z (F (G (G gf))) jS)
lemma oB:T e5 ay 9 gE:=N (H (H (F gg))) (E mR J) (by decide +kernel)
lemma mS:X nS az 7:=U _ (F (H (F gg))) (Z (F (G (G gf))) jS)
lemma lK:X jB az 7:=U _ (I (H (F gg))) (Z (G (F (F gg))) mS)
lemma oy:X 323747859 aC 7:=U _ (H (F (F gg))) (Z (F (F (F gg))) lK)
lemma oz:T e5 aC 9 gT:=N (I (F (F gg))) (E oy J) (by decide +kernel)
lemma jJ:X jP ac 4:=U _ (G (I (F gg))) (Z (G (F (G gf))) jT)
lemma lj:X nT ac 4:=U _ (H (I (F gg))) (Z (F (I (F gg))) jJ)
lemma kP:X 200753 ac 4:=U _ (I (I (F gg))) (Z (G (G (I gg))) lj)
lemma lL:X 143395 ac 4:=U _ (H (G (I gg))) (Z (F (I (F gg))) jJ)
lemma lk:X mD ac 4:=U _ (F (G (I gg))) (Z (F (I (F gg))) jJ)
lemma lM:X 323825683 ac 6:=O (I (G (I gg))) (E jJ (E lj J)) (by decide +kernel)
lemma kQ:X 12845105 ac 4:=U _ (G (H (I gg))) (Z (G (H (F gf))) mM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oA:T e5 ac 9 fd:=N (H (H (I gg))) (E ig (E kP (E jJ (E lL (E lk (E lM (E kQ J))))))) (by decide +kernel)
lemma oC:T e5 ac 9 gT:=B fs (F (H (I gg))) oz (rootFree_reqMono (I (H (I gg))) oA)
lemma oE:T e5 ac 9 gE:=B fN (G (F (I gg))) oB (rootFree_reqMono (H (F (I gg))) oC)
lemma oG:T e5 ac 9 ly:=B gA (F (F (I gg))) oD (rootFree_reqMono (I (F (I gg))) oE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gh:((((((((((ac.all (fun a=>a==63||aq.contains a))&&(chkTr (unpackSw 0x4956143160181957975c37424442c38c555b6da3da0c225485d4e166035d0451d77e350f69d3a308521d81159d2a3) gU e5 af aG))&&(aG.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x50248e5485e059a3813c745f4190c916111b6cb7632e2) gU gU ag aV))&&((((aV.all (fun a=>af.contains a))&&(checkNodeS kw 2390753548 47785183906 g7 ik 0x9608a5964924 10 cP))&&(chkTr (unpackSw fU) 50478189551 kw ah b7))&&(b7.all (fun a=>ag.contains a))))&&((((checkNodeS eR f7 fV eN 32 32 11 cQ)&&(chkTr (unpackSw il) jC gu af aK))&&(checkNodeS nV 71303173 286609424 iz 32 32 7 cR))&&(chkTr (unpackSw 0x50648c4d255e5e45a43823083da4604200810070480d915f10c69960a7627222072e129f8e3) 11274987 nV ad b8)))&&((((b8.all (fun a=>af.contains a))&&(checkNodeS fH iM iN e2 g9 2144 8 cS))&&(checkNodeS iO nW 16777858 i7 0 0 5 []))&&(checkNodeS fS 41943041 554434594 262143 0 0 5 [])))&&(((((((chkTr (unpackSw 0x50e4885425da5a03093c345b4210890070480c715911f60c6cc72418a2a27a2) 596379840 fS ag b9)&&(b9.all (fun a=>af.contains a)))&&(checkNodeS fH iM iN e2 h9 141474 8 cT))&&(chkTr (unpackSw 0x49060a31600419c7a25d274c4ce64850f68959170b) im gv INP_ALL aJ))&&((((chkTr (unpackSw 0x3133543953d6417458) kp im INP_ALL bi)&&(chkTr (unpackSw 0x1816013012446c43c41c26423422c6746446285705405203683383) gV gS INP_ALL a5))&&(chkTr (unpackSw 0x5d775d4511452cb8e34d765d3510451cb7e351769d39108520b823) iP gv INP_ALL aJ))&&(chkTr (unpackSw 0x1060047246226df7636a166059849628c18a412310) 44034162729 iP INP_ALL bz)))&&((((checkNodeS gW 3229614089 42952556578 gp g9 nU 7 cU)&&(chkTr (unpackSw 0x4866023030041857847544551562d78d65546da3db0da25d8424d764834905d1cb7c56890892118117052a3) fv gW ae aW))&&(aW.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x51249e4cc5465a431b3493c342101c04a12264771f2a0) gw fv ai ca)))&&((((ca.all (fun a=>ae.contains a))&&(checkNodeS fH iM iN e2 h9 133282 8 cV))&&(checkNodeS iO nW 16777858 i7 0 0 6 []))&&(checkNodeS nX nW 553650850 gp 32 32 7 cW))))&&(((((((chkTr (unpackSw 0x50f49b4c95435cf5a139231e34c3c642408601c04a12269e64771f20c2a0824) 187433675 nX ac cb)&&(cb.all (fun a=>al.contains a)))&&(checkNodeS fH iM iN e2 32 32 8 cX))&&(checkNodeS fH iM iN e2 mE 9054370 8 cY))&&((((INP_ALL.all (fun a=>a==gO||ac.contains a))&&(INP_ALL.all (fun a=>a==f0||ai.contains a)))&&(fR.all (fun r=>[f0,fK,ft].contains r)))&&(INP_ALL.all (fun a=>a==fK||ag.contains a))))&&((((INP_ALL.all (fun a=>a==ft||ad.contains a))&&(chkTr (unpackSw iJ) kx iO INP_ALL cZ))&&(chkTr (unpackSw iJ) iV fH INP_ALL cc))&&(checkNodeS hG lA 8606711810 262143 32 34 7 c0)))&&((((ax.all (fun a=>ag.contains a))&&(checkNodeS gX lA 43503321122 eK 32 32 8 c1))&&(chkTr (unpackSw fC) gX gX an aX))&&(aX.all (fun a=>ax.contains a)))))&&(((((((checkNodeS eL g6 gQ fG 32 32 9 c2)&&(chkTr (unpackSw fW) 11998593035 gX aq aX))&&(checkNodeS eL g6 gQ fG 32 32 9 c3))&&(checkNodeS eL g6 gQ fG 32 33 9 bx))&&((((chkTr (unpackSw 0x49e60631201818c7a45da74244e1542c88e055c6c451b68359d705) fS fS aC aE)&&(chkTr (unpackSw 0x7a049419a60830e00225c2de29d21b) 38177341440 gS INP_ALL a5))&&(checkNodeS eL g6 gQ fG iv 613554403 9 c4))&&(gB.all (fun r=>[fs,63,fN,f4].contains r))))&&((((gz.all (fun r=>[fN,63,f4].contains r))&&(ac.all (fun a=>a==f4||an.contains a)))&&(chkTr (unpackSw 0x79c49618a6223100047da8de89d81b) eL eL ai aA))&&(aA.all (fun a=>ac.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma oH:T e5 ac 9 []:=B 63 (G (G (G gh))) oF oG
lemma jj:X e5 ac 9:=subRefuteFrom_of_rootFree oH
lemma kR:X gU af 9:=U _ (H (G (G gh))) (Z (F (G (G gh))) jj)
lemma mU:X gU ag 9:=U _ (I (G (G gh))) (Z (G (H (G gh))) kR)
lemma mV:X kw ag 10:=O (H (H (G gh))) (E (Y 3967 jf) (E (Y 3967 ll) (E (Y 3967 kc) (E lJ (E oI (E mT (E mU (E mQ J)))))))) (by decide +kernel)
lemma oJ:X 50478189551 ah 10:=U _ (F (H (G gh))) (Z (I (H (G gh))) mV)
lemma pI:T eR ah 11 []:=N (G (F (G gh))) (E oJ J) (by decide +kernel)
lemma oK:X jC af 6:=U _ (H (F (G gh))) (Z (H (H (G gf))) kJ)
lemma oL:X nV af 7:=O (F (F (G gh))) (E oK J) (by decide +kernel)
lemma oM:X 11274987 ad 7:=U _ (I (F (G gh))) (Z (G (I (G gh))) oL)
lemma oZ:T fH ad 8 []:=N (H (I (G gh))) (E oM (E lh J)) (by decide +kernel)
lemma jK:X iO INP_ALL 5:=O (F (I (G gh))) J (by decide +kernel)
lemma oN:X fS af 5:=O (I (I (G gh))) J (by decide +kernel)
lemma oO:X 596379840 ag 5:=U _ (G (G (H gh))) (Z (H (G (H gh))) oN)
lemma oX:T fH ag 8 jm:=N (F (G (H gh))) (E (Y 3967 jK) (E (Y 3967 jf) (E oO J))) (by decide +kernel)
lemma i2:X im INP_ALL 5:=U _ (I (G (H gh))) (Y 2649 iI)
lemma jg:X kp INP_ALL 5:=U _ (G (H (H gh))) (Y 2631 i2)
lemma jW:X gV INP_ALL 5:=U _ (H (H (H gh))) (Y 2282 kM)
lemma i4:X iP INP_ALL 5:=U _ (F (H (H gh))) (Y 2649 iI)
lemma jX:X 44034162729 INP_ALL 5:=U _ (I (H (H gh))) (Y 1625 i4)
lemma jY:X gW ac 7:=O (G (F (H gh))) (E (Y 4031 jW) (E (Y 4031 jX) J)) (by decide +kernel)
lemma oP:X fv ae 7:=U _ (H (F (H gh))) (Z (F (F (H gh))) jY)
lemma oQ:X gw ai 7:=U _ (I (F (H gh))) (Z (G (I (H gh))) oP)
lemma oV:T fH ai 8 hW:=N (H (I (H gh))) (E (Y 3583 jg) (E (Y 3583 jK) (E oQ J))) (by decide +kernel)
lemma oR:X iO al 6:=O (F (I (H gh))) J (by decide +kernel)
lemma oS:X nX al 7:=O (I (I (H gh))) (E oR J) (by decide +kernel)
lemma mW:X 187433675 ac 7:=U _ (G (G (F gh))) (Z (H (G (F gh))) oS)
lemma oT:T fH ac 8 fR:=N (F (G (F gh))) (E mW J) (by decide +kernel)
lemma oU:T fH INP_ALL 8 hX:=N (I (G (F gh))) (E jK (E jf (E iI (E jg J)))) (by decide +kernel)
lemma oW:T fH INP_ALL 8 fR:=B gO (G (H (F gh))) oT oU
lemma oY:T fH INP_ALL 8 hW:=B f0 (H (H (F gh))) oV (rootFree_reqMono (F (H (F gh))) oW)
lemma o0:T fH INP_ALL 8 jm:=B fK (I (H (F gh))) oX oY
lemma o1:T fH INP_ALL 8 []:=B ft (G (F (F gh))) oZ o0
lemma jL:X fH INP_ALL 8:=subRefuteFrom_of_rootFree o1
lemma jM:X kx INP_ALL 5:=U _ (H (F (F gh))) (Y 723 jK)
lemma jZ:X iV INP_ALL 8:=U _ (F (F (F gh))) (Y 2779 jL)
lemma lN:X hG ax 7:=O (I (F (F gh))) (E (Z (G (I (F gh))) lJ) J) (by decide +kernel)
lemma lO:X gX ax 8:=O (H (I (F gh))) (E lN J) (by decide +kernel)
lemma mX:X gX an 8:=U _ (F (I (F gh))) (Z (I (I (F gh))) lO)
lemma pa:T eL an 9 []:=N (G (G (I gh))) (E mX J) (by decide +kernel)
lemma o2:X 11998593035 aq 8:=U _ (H (G (I gh))) (Z (I (I (F gh))) lO)
lemma o8:T eL aq 9 fm:=N (F (G (I gh))) (E o2 J) (by decide +kernel)
lemma o6:T eL ay 9 gy:=N (I (G (I gh))) (E mR J) (by decide +kernel)
lemma o3:X fS aC 7:=U _ (G (H (I gh))) (Z (F (G (G gf))) jS)
lemma o4:T eL aC 9 gz:=N (I (G (I gh))) (E o3 J) (by decide +kernel)
lemma lm:X 38177341440 INP_ALL 5:=U _ (H (H (I gh))) (Y 2282 kM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5:T eL ac 9 gB:=N (F (H (I gh))) (E (Y 4031 iI) (E (Y 4031 lm) (E jY (E kO (E kN J))))) (by decide +kernel)
lemma o7:T eL ac 9 gz:=B fs (F (H (I gg))) o4 (rootFree_reqMono (I (H (I gh))) o5)
lemma o9:T eL ac 9 gy:=B fN (G (F (I gg))) o6 (rootFree_reqMono (G (F (I gh))) o7)
lemma pb:T eL ac 9 fm:=B 63 (G (G (G gh))) o8 o9
lemma pc:T eL ac 9 []:=B f4 (H (F (I gh))) pa pb
lemma i3:X eL ac 9:=subRefuteFrom_of_rootFree pc
lemma kS:X eL ai 9:=U _ (F (F (I gh))) (Z (I (F (I gh))) i3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ge:((((((((((chkTr (unpackSw kv) iu jB az bh)&&(checkNodeS gY 3397386313 43506207394 g7 ft 37052893473 10 c5))&&(az.all (fun a=>ai.contains a)))&&(checkNodeS gY 3397386313 43506207394 g7 iv 545671457 10 c6))&&((((ai.all (fun a=>a==iC||az.contains a))&&(chkTr (unpackSw 0x79a49e19c31d01b84854c3cb0c94e436306145715510f) 51266718656 gY aj cd))&&(cd.all (fun a=>ai.contains a)))&&(checkNodeS eR f7 fV eN 32 32 11 c7)))&&((((chkTr (unpackSw 0x7834861846023058615642616e03e30c37db4de1db35d8d52d54578895952a171b42110380f) gq eL ae aA)&&(chkTr (unpackSw 0x7844861856023035642636e03e14de1dd35b2d7455409) eL eL ae aA))&&(checkNodeS eR f7 fV eN g9 nU 11 c8))&&(chkTr (unpackSw 0x49e31a01c19b79d4541562d58d73c22438454d565b3480431c97cb38981140b) fv gw af aD)))&&((((checkNodeS eR f7 fV eN g9 2209 11 c9)&&(chkTr (unpackSw 0x50c49e4e455258638a31c36240408901b0610ca14c10968765f70720b1e3823) 42540468672 gq au aQ))&&(aQ.all (fun a=>ae.contains a)))&&(checkNodeS eR f7 fV eN 32 33 11 da)))&&(((((((checkNodeS eR f7 fV eN 32 32 11 db)&&(checkNodeS eR f7 fV eN 32 33 11 bA))&&(checkNodeS eR f7 fV eN 32 34 11 bB))&&(chkTr (unpackSw hC) eL eL al aA))&&((((chkTr (unpackSw 0x48d01f19f5d21642e454e6da3d40e02428480481e050f0a12215911232a3) gZ gv INP_ALL aJ)&&(chkTr (unpackSw gK) iQ gZ INP_ALL a6))&&(chkTr (unpackSw 0x1842812032451c62c26057046836c164274604632241f3a13e33644607a38a24965964d8) fQ iQ INP_ALL bC))&&(checkNodeS hG lA 8606711810 262143 0 0 5 [])))&&((((chkTr (unpackSw gR) lB hG INP_ALL dc)&&(chkTr (unpackSw g8) jd lB INP_ALL dd))&&(chkTr (unpackSw gK) 14176748352 kx INP_ALL de))&&(checkNodeS nY 234881357 16777858 iz 32 32 6 df)))&&((((chkTr (unpackSw fX) 14176748365 nY INP_ALL dg)&&(checkNodeS gr lC ky e2 0x820820820820820 0x8218628a28a28a2 8 dh))&&(checkNodeS gr lC ky e2 h5 9436183315228834 8 di))&&(chkTr (unpackSw io) iW iV INP_ALL ce))))&&(((((((chkTr (unpackSw 0x4d534f65b84a7877c980888b8cc043) kz iW INP_ALL cf)&&(chkTr (unpackSw 0x59810628c8a441271e) 49085156160 kz INP_ALL dj))&&(checkNodeS eL g6 gQ fG ix 2373548910754 8 dk))&&(chkTr (unpackSw gR) gq eL INP_ALL cg))&&((((checkNodeS eR f7 fV eN ji 0x238a29659659659658a18a2 11 dl)&&(checkNodeS eR f7 fV eN ji 0x248a29659659659658a28a2 11 dm))&&(eO.all (fun r=>[gO,63,iC,fN,fs,f4,fK,ib,f0,ft].contains r)))&&(INP_ALL.all (fun a=>a==fs||al.contains a))))&&((((eX.all (fun r=>[fs,63,iC,fN,f4,fK,ib,f0,ft].contains r))&&(e4.all (fun r=>[ft,63,iC,fN,f4,fK,ib,f0].contains r)))&&(fb.all (fun r=>[f0,63,iC,fN,f4,fK,ib].contains r)))&&(fo.all (fun r=>[fK,63,iC,fN,f4,ib].contains r))))&&((((INP_ALL.all (fun a=>a==ib||au.contains a))&&(fD.all (fun r=>[ib,63,iC,fN,f4].contains r)))&&(INP_ALL.all (fun a=>a==fN||af.contains a)))&&(f2.all (fun r=>[fN,63,iC,f4].contains r)))))&&(((((((INP_ALL.all (fun a=>a==63||ae.contains a))&&(INP_ALL.all (fun a=>a==iC||aj.contains a)))&&(INP_ALL.all (fun a=>a==f4||ah.contains a)))&&(chkTr (unpackSw fY) 51254590447 eR INP_ALL ar))&&((((chkTr (unpackSw 0x49460231a02018e7887464461642e45546e03c20c825a84e6483600601e06833830a12217054051232a3) gW gw ad aD)&&(chkTr (unpackSw 0x49c60432201619078a5da7424601542ce8c855d6c53e30d725184b4d765d3510451cb7e350569738b09d223811) g0 fQ aR bj))&&(bj.all (fun a=>ax.contains a)))&&(checkNodeS e9 ip jQ e2 32 33 9 dn)))&&((((chkTr (unpackSw 0x10628c3133543953d641845771e8a4) mF im INP_ALL bi)&&(checkNodeS 6657625 4194377 2463248 iz 32 32 6 dp))&&(checkNodeS jb 12713985 864306 iz 32 32 7 dq))&&(chkTr (unpackSw 0x714c5546da3ce0c824286008910b) 15179328 jb ac ch)))&&((((ch.all (fun a=>ac.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma mY:X iu az 7:=U _ (G (G (G ge))) (Z (F (F (F gg))) lK)
lemma pd:T gY az 10 []:=N (H (G (G ge))) (E (Y 3581 jL) (E (Y 3581 jM) (E (Y 3581 jg) (E (Y 3581 jZ) (E (Z (F (G (G ge))) kS) (E mY J)))))) (by decide +kernel)
lemma pe:T gY ai 10 ia:=N (I (G (G ge))) (E (Y 3583 jL) (E (Y 3583 jM) (E (Y 3583 jg) (E (Y 3583 jZ) (E kS J))))) (by decide +kernel)
lemma pf:T gY ai 10 []:=B iC (G (H (G ge))) pd pe
lemma pg:X gY ai 10:=subRefuteFrom_of_rootFree pf
lemma ph:X 51266718656 aj 10:=U _ (H (H (G ge))) (Z (F (H (G ge))) pg)
lemma pG:T eR aj 11 fm:=N (I (H (G ge))) (E ph J) (by decide +kernel)
lemma kT:X gq ae 9:=U _ (G (F (G ge))) (Z (I (F (I gh))) i3)
lemma mZ:X eL ae 9:=U _ (H (F (G ge))) (Z (I (F (I gh))) i3)
lemma pE:T eR ae 11 iA:=N (F (F (G ge))) (E kT (E mZ J)) (by decide +kernel)
lemma lP:X fv af 8:=U _ (I (F (G ge))) (Z (I (I (F gf))) je)
lemma pC:T eR af 11 ii:=N (G (I (G ge))) (E kR (E lP J)) (by decide +kernel)
lemma pj:X 42540468672 au 9:=U _ (H (I (G ge))) (Z (F (I (G ge))) kT)
lemma pA:T eR au 11 f2:=N (I (I (G ge))) (E pj J) (by decide +kernel)
lemma px:T eR ag 11 fD:=N (G (G (H ge))) (E mV J) (by decide +kernel)
lemma pv:T eR ai 11 fo:=N (H (G (H ge))) (E kS J) (by decide +kernel)
lemma pt:T eR ad 11 fb:=N (F (G (H ge))) (E je J) (by decide +kernel)
lemma m0:X eL al 9:=U _ (I (G (H ge))) (Z (I (F (I gh))) i3)
lemma pp:T eR al 11 e4:=N (H (G (H ge))) (E m0 J) (by decide +kernel)
lemma jN:X gZ INP_ALL 5:=U _ (G (H (H ge))) (Y 2649 iI)
lemma jn:X iQ INP_ALL 5:=U _ (H (H (H ge))) (Y 2292 jN)
lemma jp:X fQ INP_ALL 5:=U _ (F (H (H ge))) (Y 2390 jn)
lemma jo:X hG INP_ALL 5:=O (I (H (H ge))) J (by decide +kernel)
lemma lQ:X lB INP_ALL 5:=U _ (G (F (H ge))) (Y 753 jo)
lemma kU:X jd INP_ALL 5:=U _ (H (F (H ge))) (Y 497 lQ)
lemma kV:X 14176748352 INP_ALL 5:=U _ (F (F (H ge))) (Y 754 jM)
lemma kd:X nY INP_ALL 6:=O (I (F (H ge))) (E jK J) (by decide +kernel)
lemma lR:X 14176748365 INP_ALL 6:=U _ (G (I (H ge))) (Y 979 kd)
lemma pk:T gr ag 8 []:=N (H (I (H ge))) (E (Y 3967 jp) (E (Y 3967 kU) (E (Y 3967 kV) (E (Y 3967 lQ) (E (Y 3967 jM) (E (Y 3967 jo) (E (Y 3967 jK) (E (Y 3967 kd) (E (Y 3967 lR) (E mT J)))))))))) (by decide +kernel)
lemma pl:T gr INP_ALL 8 [fK]:=N (F (I (H ge))) (E jp (E kU (E kV (E lQ (E jM (E jo (E jK (E kd (E lR J))))))))) (by decide +kernel)
lemma pm:T gr INP_ALL 8 []:=B fK (I (H (F gh))) pk pl
lemma lT:X gr INP_ALL 8:=subRefuteFrom_of_rootFree pm
lemma lS:X iW INP_ALL 8:=U _ (I (I (H ge))) (Y 2810 jZ)
lemma m1:X kz INP_ALL 8:=U _ (G (G (F ge))) (Y 1786 lS)
lemma lU:X 49085156160 INP_ALL 8:=U _ (H (G (F ge))) (Y 1914 m1)
lemma kW:X eL INP_ALL 8:=O (F (G (F ge))) (E jW (E lm (E iI (E jo (E ll (E jf (E jX J))))))) (by decide +kernel)
lemma ln:X gq INP_ALL 8:=U _ (I (G (F ge))) (Y 2809 kW)
lemma pn:T eR ac 11 eX:=N (G (H (F ge))) (E (Y 4031 lT) (E (Y 4031 jZ) (E i3 (E (Y 4031 jL) (E (Y 4031 iI) (E (Y 4031 jX) (E (Y 4031 jp) (E (Y 4031 kU) (E (Y 4031 kV) (E (Y 4031 kc) (E (Y 4031 jM) (E (Y 4031 jo) (E (Y 4031 lU) (E (Y 4031 ln) (E mW J))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma po:T eR INP_ALL 11 eO:=N (H (H (F ge))) (E lT (E jZ (E kW (E jL (E iI (E jX (E jp (E kU (E kV (E kc (E jM (E jo (E lU (E ln (E kd J))))))))))))))) (by decide +kernel)
lemma ps:T eR INP_ALL 11 eX:=B gO (G (H (F gh))) pn (rootFree_reqMono (F (H (F ge))) po)
lemma pu:T eR INP_ALL 11 e4:=B fs (I (H (F ge))) pp (rootFree_reqMono (G (F (F ge))) ps)
lemma pw:T eR INP_ALL 11 fb:=B ft (G (F (F gh))) pt (rootFree_reqMono (H (F (F ge))) pu)
lemma py:T eR INP_ALL 11 fo:=B f0 (H (H (F gh))) pv (rootFree_reqMono (F (F (F ge))) pw)
lemma pB:T eR INP_ALL 11 fD:=B fK (I (H (F gh))) px (rootFree_reqMono (I (F (F ge))) py)
lemma pD:T eR INP_ALL 11 f2:=B ib (G (I (F ge))) pA (rootFree_reqMono (H (I (F ge))) pB)
lemma pF:T eR INP_ALL 11 ii:=B fN (F (I (F ge))) pC (rootFree_reqMono (I (I (F ge))) pD)
lemma pH:T eR INP_ALL 11 iA:=B 63 (G (G (I ge))) pE pF
lemma pJ:T eR INP_ALL 11 fm:=B iC (H (G (I ge))) pG pH
lemma pK:T eR INP_ALL 11 []:=B f4 (F (G (I ge))) pI pJ
lemma lV:X eR INP_ALL 11:=subRefuteFrom_of_rootFree pK
lemma m7:X 51254590447 INP_ALL 11:=U _ (I (G (I ge))) (Y 3067 lV)
lemma pW:X gW ad 8:=U _ (G (H (I ge))) (Z (I (I (F gf))) je)
lemma pL:X g0 aR 7:=U _ (H (H (I ge))) (Z (F (H (I ge))) li)
lemma pT:T e9 aR 9 []:=N (I (H (I ge))) (E pL J) (by decide +kernel)
lemma i9:X mF INP_ALL 5:=U _ (G (F (I ge))) (Y 2631 i2)
lemma lY:X 6657625 ac 6:=O (H (F (I ge))) (E (Y 4031 i9) J) (by decide +kernel)
lemma lW:X jb ac 7:=O (F (F (I ge))) (E ig J) (by decide +kernel)
lemma m2:X 15179328 ac 7:=U _ (I (F (I ge))) (Z (G (I (I ge))) lW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gi:((((((((((chkTr (unpackSw fu) f9 fw al ap)&&(chkTr (unpackSw 0x60a6c764868974c70b31078784a7c88098cc88b18a004496) g0 f9 aj aS))&&(aS.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x19229021124f1ce2cd61e71c69c0241220a30e106015f40f3907988968178557d48d3498) im g0 ak bk))&&((((bk.all (fun a=>aj.contains a))&&(checkNodeS e9 ip jQ e2 mE 9050274 9 dr))&&(aB.all (fun a=>ac.contains a)))&&(aB.all (fun a=>ak.contains a))))&&((((chkTr (unpackSw 0x3087a049a18e6020144c264238c82451e2126860983cb86355d2516c50d75c6746585705) f5 fQ an bj)&&(chkTr (unpackSw 0x9b01905a0dc15e11d6896076486ca74c70b22119f1e02622e42a3) fw f5 aq ci))&&(ci.all (fun a=>an.contains a)))&&(checkNodeS e9 ip jQ e2 32 33 9 ds)))&&((((chkTr (unpackSw 0x171943166157980511ce3504d664f7d209d20f39c81e0e32523e25586de86410b2a441259871e88c1642d2) mF fw af ap)&&(chkTr (unpackSw 0x714c0ca04808910b) g0 fw ac ap))&&(checkNodeS e9 ip jQ e2 ix 2373565950242 9 dt))&&(ay.all (fun a=>ac.contains a))))&&(((((((ay.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x180530940d71161551921cd20e2512902cf3153583933d641745461e65e69e6dd7a47e4824863) g1 im INP_ALL bi))&&(chkTr (unpackSw 0x51608420a82239069c49600418a7a231061c) kA g1 INP_ALL aY))&&(checkNodeS e9 ip jQ e2 lg 0x249248e38e38a28a1 9 du))&&((((hk.all (fun r=>[fN,63,iC,gA].contains r))&&(iy.all (fun r=>[gA,iC].contains r)))&&(ac.all (fun a=>a==iC||aR.contains a)))&&(chkTr (unpackSw 0x48661e30c0181927a45c375b4491552cf8e15456dd3cb0d72518634c365b3490551cf7e1) kB e9 ad aH)))&&((((aH.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x48660c31e0181927a45c374945b1552cf8e15456cb3dd0d72518634d765134b0451dd7e350569d39109720b823) ga e9 ad aH))&&(checkNodeS eK ic hH eP ft 39268538722 14 dv))&&(chkTr (unpackSw 0x49d31e01c19b79a5d775d4571562d58d45453c52438424e33631e151169d39708521782358b) fp eL bl aL)))&&((((chkKill fp 10 14 bl)&&(chkKill gD 11 14 bD))&&(bD.all (fun a=>ao.contains a)))&&(chkKill gD 11 14 bE))))&&(((((((bE.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x5164964d639031035009c01b0590da15e11d69a61c20a18a1ca8227a27e2) f9 g1 INP_ALL aY))&&(chkTr (unpackSw 0x51308120781f38d699) fw g1 INP_ALL aY))&&(chkTr (unpackSw 0x5d775d4511452cb8e351769d39108520b823) 460062747 gw ao aD))&&((((chkTr (unpackSw fY) 688033833 gv INP_ALL aJ)&&(checkNodeS gP 146931721 824545328 e2 iv 596523235 9 dw))&&(checkNodeS f8 180486153 825077810 hB iv 545671460 10 dx))&&(ar.all (fun a=>ao.contains a))))&&((((checkNodeS f8 180486153 825077810 hB mE 8800548 10 dy)&&(ao.all (fun a=>a==gA||ar.contains a)))&&(chkTr (unpackSw fu) 971480697 f8 ak bn))&&(bn.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw iF) e9 gP ar aJ)&&(aJ.all (fun a=>ar.contains a)))&&(checkNodeS iG ip 2997938 jD 32 32 10 dz))&&(chkTr (unpackSw fU) kC iG ar cj))))&&(((((((cj.all (fun a=>ar.contains a))&&(chkTr (unpackSw 0x6017056836c4642746) 64440487740 kC ar ck))&&(ck.all (fun a=>ar.contains a)))&&(chkTr (unpackSw iq) ga gP ar aJ))&&((((checkNodeS eK ic hH eP ft 37087230179 14 dA)&&(ar.all (fun a=>ak.contains a)))&&(chkKill gD 11 14 bF))&&(bF.all (fun a=>ao.contains a))))&&((((chkKill gD 11 14 bG)&&(bG.all (fun a=>ao.contains a)))&&(chkKill gD 11 14 ao))&&(chkTr (unpackSw ir) fp eL ac aA)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma kX:X f9 al 6:=U _ (G (G (G gi))) (Z (I (F (G gf))) ig)
lemma lX:X g0 aj 6:=U _ (H (G (G gi))) (Z (F (G (G gi))) kX)
lemma pM:X im ak 6:=U _ (I (G (G gi))) (Z (G (H (G gi))) lX)
lemma pR:T e9 aB 9 ia:=N (H (H (G gi))) (E (Z (F (H (G gi))) ig) (E (Z (F (H (G gi))) lY) (E (Z (F (H (G gi))) m2) (E (Z (I (H (G gi))) pM) J)))) (by decide +kernel)
lemma m3:X f5 an 7:=U _ (G (F (G gi))) (Z (F (H (I ge))) li)
lemma m4:X fw aq 7:=U _ (H (F (G gi))) (Z (F (F (G gi))) m3)
lemma pP:T e9 aq 9 iy:=N (I (F (G gi))) (E m4 J) (by decide +kernel)
lemma m5:X mF af 6:=U _ (G (I (G gi))) (Z (I (F (G gf))) ig)
lemma m6:X g0 ac 6:=U _ (H (I (G gi))) (Z (I (F (G gf))) ig)
lemma pN:T e9 ay 9 f3:=N (F (I (G gi))) (E (Z (I (I (G gi))) ig) (E (Z (I (I (G gi))) kQ) (E (Z (G (G (H gi))) m5) (E (Y 4023 i2) (E (Y 4023 jg) (E (Z (I (I (G gi))) lY) (E (Z (I (I (G gi))) m6) J))))))) (by decide +kernel)
lemma jO:X g1 INP_ALL 5:=U _ (H (G (H gi))) (Y 2631 i2)
lemma jq:X kA INP_ALL 5:=U _ (F (G (H gi))) (Y 3341 jO)
lemma pO:T e9 ac 9 hk:=N (I (G (H gi))) (E m2 (E lY (E ig (E m6 (E (Y 4031 jg) (E (Y 4031 i2) (E (Y 4031 i9) (E (Y 4031 jq) (E jT (E kP (E kQ J))))))))))) (by decide +kernel)
lemma pQ:T e9 ac 9 f3:=B fN (G (F (I gg))) pN (rootFree_reqMono (G (H (H gi))) pO)
lemma pS:T e9 ac 9 iy:=B 63 (G (G (G gh))) pP pQ
lemma pU:T e9 ac 9 ia:=B gA (F (F (I gg))) pR (rootFree_reqMono (H (H (H gi))) pS)
lemma pV:T e9 ac 9 []:=B iC (F (H (H gi))) pT pU
lemma ke:X e9 ac 9:=subRefuteFrom_of_rootFree pV
lemma pX:X kB ad 9:=U _ (I (H (H gi))) (Z (G (F (H gi))) ke)
lemma pY:X ga ad 9:=U _ (H (F (H gi))) (Z (G (F (H gi))) ke)
lemma wf:T eK ad 14 fO:=N (F (F (H gi))) (E (Y 2047 m7) (E je (E pW (E lG (E pX (E pY J)))))) (by decide +kernel)
lemma pZ:X fp bl 10:=U _ (I (F (H gi))) (Z (G (G (F gf))) kb)
lemma wg:T eK bl 14 [63,iC,gA,fN,fs,gO,fK,ib,f0,ft]:=killP (G (I (H gi))) pZ
lemma wh:T eK bD 14 [63,iC,gA,fN,f4,gO,fK,ib,f0,ft]:=killP (H (I (H gi))) (Z (F (I (H gi))) jV)
lemma wi:T eK bE 14 [63,iC,gA,fs,f4,gO,fK,ib,f0,ft]:=killP (I (I (H gi))) (Z (G (G (F gi))) jV)
lemma jk:X f9 INP_ALL 5:=U _ (H (G (F gi))) (Y 3341 jO)
lemma kY:X fw INP_ALL 5:=U _ (F (G (F gi))) (Y 3341 jO)
lemma lZ:X 460062747 ao 8:=U _ (I (G (F gi))) (Z (I (I (F gf))) je)
lemma kf:X 688033833 INP_ALL 5:=U _ (G (H (F gi))) (Y 2649 iI)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:X gP ar 9:=O (H (H (F gi))) (E (Y 3067 jq) (E (Y 3067 kY) (E (Y 3067 jk) (E (Y 3067 i4) (E (Y 3067 kf) J))))) (by decide +kernel)
lemma p0:T f8 ar 10 []:=N (F (H (F gi))) (E (Y 3067 jk) (E (Y 3067 kY) (E (Y 3067 jq) (E (Z (I (H (F gi))) lZ) (E l3 J))))) (by decide +kernel)
lemma p3:T f8 ao 10 [gA]:=N (G (F (F gi))) (E (Y 3071 jk) (E (Y 3071 kY) (E (Y 3071 jq) (E lZ J)))) (by decide +kernel)
lemma p4:T f8 ao 10 []:=B gA (H (F (F gi))) p0 p3
lemma l5:X f8 ao 10:=subRefuteFrom_of_rootFree p4
lemma l6:X 971480697 ak 10:=U _ (F (F (F gi))) (Z (I (F (F gi))) l5)
lemma p5:X e9 ar 9:=U _ (G (I (F gi))) (Z (H (I (F gi))) l3)
lemma p6:X iG ar 10:=O (F (I (F gi))) (E p5 J) (by decide +kernel)
lemma m8:X kC ar 10:=U _ (I (I (F gi))) (Z (G (G (I gi))) p6)
lemma p7:X 64440487740 ar 10:=U _ (H (G (I gi))) (Z (F (G (I gi))) m8)
lemma p8:X ga ar 9:=U _ (I (G (I gi))) (Z (H (I (F gi))) l3)
lemma wj:T eK ar 14 eO:=N (G (H (I gi))) (E (Z (H (H (I gi))) l6) (E m8 (E p7 (E p8 (E (Z (H (H (I gi))) kL) (E (Z (I (H (F gi))) jV) J)))))) (by decide +kernel)
lemma wk:T eK bF 14 [63,gA,fN,fs,f4,gO,fK,ib,f0,ft]:=killP (F (H (I gi))) (Z (I (H (I gi))) jV)
lemma wl:T eK bG 14 [iC,gA,fN,fs,f4,gO,fK,ib,f0,ft]:=killP (G (F (I gi))) (Z (H (F (I gi))) jV)
lemma wm:T eK ao 14 [63,iC,gA,fN,fs,f4,gO,fK,ib,f0,ft]:=killP (F (F (I gi))) jV
lemma k0:X fp ac 9:=U _ (I (F (I gi))) (Z (I (F (I gh))) i3)
abbrev k4:List St:=(Rq eI fx dO ac eY eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a59659659659249238a28a28a2 12).flatMap (kidsL eI eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qh:(Rq eI fx dO ac eY eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a59659659659249238a28a28a2 12).all (fun s=>!isGoalW fx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qg:(k4.take 4).all (Fn eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qf:((k4.drop 4).take 3).all (Fn eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qe:(k4.drop 7).all (Fn eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gj:((((((((((chkTr (unpackSw fY) fE eL ac aA)&&(chkTr (unpackSw fT) hI e9 ac aH))&&(chkTr (unpackSw fT) hJ e5 ac aG))&&(chkTr (unpackSw hO) e5 e5 ae aG))&&((((chkTr (unpackSw 0x1230200df1640a10627236226e07646a165f49455418824830e3ce) hQ e5 ah aI)&&(aI.all (fun a=>ae.contains a)))&&(checkNodeS gP 146931721 824545328 e2 h9 137378 8 dB))&&(chkTr (unpackSw iq) gu gv INP_ALL aJ)))&&((((chkTr (unpackSw kD) 620908581 iQ INP_ALL bC)&&(chkTr (unpackSw 0xc31436db75b8618e15555d52492c93cf44f) jC iP INP_ALL bz))&&(checkNodeS ga 79822853 823480368 e2 mE 8792226 8 dC))&&(chkTr (unpackSw 0x718830b48c60a78904a1da35d4de65c7db09c20a38550668481c0ca3e35646e210b29d59272314c2de764) e9 ga aj aT)))&&((((aT.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x19f2a32212621e02e461f7236a16e2660764) 61218459705 e9 ah bo))&&(bo.all (fun a=>aj.contains a)))&&(chkTr (unpackSw fW) kE gW ah aW)))&&(((((((chkTr (unpackSw ir) 28998107163 gW ac aW)&&(chkTr (unpackSw 0x4ce48d5d250f5915501ce18d2d220f291250) 38168309795 kE ah cl))&&(cl.all (fun a=>ah.contains a)))&&(checkNodeS jE 142737417 556044320 gp g9 g9 6 dD))&&((((chkTr (unpackSw 0x6116d766368b75d7053103d636238a4574047968537d68078c488118a2551d52cb2830170d80581455545d7) nZ jE INP_ALL cm)&&(chkTr (unpackSw 0x6116d765d68b7637053d335138745f4017938567d780a8d68842551cb2d52830130d80580951561165545d7) 54774411264 jE INP_ALL cm))&&(chkTr (unpackSw 0x55e48c4e45065923dd30b3633856da60866068272376486078a8042482010c2) 54539264000 nZ INP_ALL dE))&&(chkTr (unpackSw 0x2019f3234a46217a21e03454c66437c408422238b50c6a280a3dd55e6e22a35927232e4764) iX fw ah ap)))&&((((chkTr (unpackSw 0x6026c464168374670530e7a01812441c22032c6285002494) 37581107235 gZ INP_ALL a6)&&(chkTr (unpackSw io) kF gV INP_ALL bH))&&(chkTr (unpackSw iR) 26850099225 iP INP_ALL bz))&&(chkTr (unpackSw 0x19f1e02212622a32e449f4e05215625a35e461f6606a16e2723764) iY im INP_ALL bi)))&&((((chkTr (unpackSw 0x7936013517d74e31cb64505d8156838566c44518e35d72cb75d145897705) g5 fQ INP_ALL bp)&&(chkTr (unpackSw 0x2422041c32852c61818438027c48858c67816da69a5545143ce38e) 443023386 g5 INP_ALL aZ))&&(chkTr (unpackSw 0x2622201e12a32e419f69a51408238e) 28360310784 g5 INP_ALL aZ))&&(chkTr (unpackSw iK) 20724842496 kF INP_ALL dF))))&&(((((((chkTr (unpackSw 0x5d25504ce50f48d591) jF f1 INP_ALL bd)&&(chkTr (unpackSw iH) 45801971712 gZ INP_ALL a6))&&(checkNodeS eI fx fq eH 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79e79a69a69a69a69a69a69a69a69a69a69a59659659659249249248e38e28a28a28a2 12 dG))&&(an.all (fun a=>ac.contains a)))&&((((an.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x49662231001c18a7845d776345115d2cb8c55546e03ce0da2488425176853910a320b81d) 29444014107 gX aq aX))&&(checkNodeS n0 134217801 553650720 i7 32 32 5 dH))&&(chkTr (unpackSw 0x4866023031847855d274e44f1432d08d15516e03e10c52628634cf64f3550431d17d768f21781d59d7112a3) 11811205131 n0 ae cn)))&&((((cn.all (fun a=>ac.contains a))&&(checkNodeS eI fx fq eH gL 0x249a39e79e79e29269a4 12 dI))&&(aq.all (fun a=>ac.contains a)))&&(aq.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw h7) fE eL aB aL)&&(checkNodeS eI fx fq eH 32 33 12 dJ))&&(chkTr (unpackSw 0x49660431001c18a7a2746642683705) f9 fw ai ap))&&(checkNodeS gF 146931776 824548864 gx iv 596261026 10 dK))))&&(((((((az.all (fun a=>aj.contains a))&&(checkNodeS lD 214040896 825613824 hB 32 32 11 dL))&&(chkTr (unpackSw 0x49460230e00819a7a074614c5546c83ce0da2428604d564334f0491db7e168308970510b) f8 lD aC co))&&(co.all (fun a=>az.contains a)))&&((((checkNodeS eI fx fq eH 32 32 12 dM)&&(chkTr (unpackSw 0x49460230e01a1887a05d774545115d2cb8e36c451769d39108520b823705) fp eL ay aL))&&(checkNodeS eI fx fq eH 32 33 12 dN))&&(chkTr (unpackSw 0x1f19f1642e40e22620601e00a12211232a3) f5 fw ac ap)))&&((((chkTr (unpackSw 0x5544943ce30e6e062265f6a172376485f7a02481880c2002) iX f9 INP_ALL cp)&&(checkNodeS eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a59659659659249238a28a28a2 12 dO))&&(eY.all (fun r=>h8.contains r)))&&(e3.all (fun r=>iB.contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma nc:X fE ac 9:=U _ (G (G (G gj))) (Z (I (F (I gh))) i3)
lemma nd:X hI ac 9:=U _ (H (G (G gj))) (Z (G (F (H gi))) ke)
lemma lq:X hJ ac 9:=U _ (F (G (G gj))) (Z (F (G (G gh))) jj)
lemma j0:X e5 ae 9:=U _ (I (G (G gj))) (Z (F (G (G gh))) jj)
lemma ma:X hQ ah 9:=U _ (G (H (G gj))) (Z (H (H (G gj))) j0)
lemma k3:X gP ac 8:=O (F (H (G gj))) (E (Y 4031 i4) (E (Y 4031 iI) (E ig J))) (by decide +kernel)
lemma j1:X gu INP_ALL 5:=U _ (I (H (G gj))) (Y 2649 iI)
lemma l7:X 620908581 INP_ALL 5:=U _ (G (F (G gj))) (Y 2390 jn)
lemma l8:X jC INP_ALL 5:=U _ (H (F (G gj))) (Y 1625 i4)
lemma lp:X ga ac 8:=O (F (F (G gj))) (E (Y 4031 j1) (E (Y 4031 l7) (E (Y 4031 l8) (E ig J)))) (by decide +kernel)
lemma l9:X e9 aj 8:=U _ (I (F (G gj))) (Z (G (I (G gj))) lp)
lemma nf:X 61218459705 ah 8:=U _ (H (I (G gj))) (Z (F (I (G gj))) l9)
lemma m9:X kE ah 7:=U _ (I (I (G gj))) (Z (F (F (H gh))) jY)
lemma mb:X 28998107163 ac 7:=U _ (G (G (H gj))) (Z (F (F (H gh))) jY)
lemma p9:X 38168309795 ah 7:=U _ (H (G (H gj))) (Z (F (G (H gj))) m9)
lemma jl:X jE INP_ALL 6:=O (I (G (H gj))) (E kf (E iI J)) (by decide +kernel)
lemma kZ:X nZ INP_ALL 6:=U _ (G (H (H gj))) (Y 2653 jl)
lemma md:X 54774411264 INP_ALL 6:=U _ (H (H (H gj))) (Y 2653 jl)
lemma me:X 54539264000 INP_ALL 6:=U _ (F (H (H gj))) (Y 3740 kZ)
lemma ng:X iX ah 6:=U _ (I (H (H gj))) (Z (I (F (G gf))) ig)
lemma mf:X 37581107235 INP_ALL 5:=U _ (G (F (H gj))) (Y 2292 jN)
lemma j2:X kF INP_ALL 5:=U _ (H (F (H gj))) (Y 2281 jW)
lemma lr:X 26850099225 INP_ALL 5:=U _ (F (F (H gj))) (Y 1625 i4)
lemma j3:X iY INP_ALL 5:=U _ (I (F (H gj))) (Y 2631 i2)
lemma iU:X g5 INP_ALL 5:=U _ (G (I (H gj))) (Y 931 jp)
lemma kg:X 443023386 INP_ALL 5:=U _ (H (I (H gj))) (Y 1818 iU)
lemma mg:X 28360310784 INP_ALL 5:=U _ (F (I (H gj))) (Y 1818 iU)
lemma mh:X 20724842496 INP_ALL 5:=U _ (I (I (H gj))) (Y 1257 j2)
lemma j4:X jF INP_ALL 5:=U _ (G (G (F gj))) (Y 2713 jf)
lemma mi:X 45801971712 INP_ALL 5:=U _ (H (G (F gj))) (Y 2292 jN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qq:T eI an 12 []:=N (F (G (F gj))) (E (Z (I (G (F gj))) i3) (E (Z (I (G (F gj))) jj) (E (Z (I (G (F gj))) k0) (E (Z (I (G (F gj))) nc) (E (Z (I (G (F gj))) nd) (E (Z (I (G (F gj))) lq) (E (Z (G (H (F gj))) ma) (E (Z (I (G (F gj))) k3) (E (Z (G (H (F gj))) nf) (E mX (E (Z (I (G (F gj))) lW) (E (Z (I (G (F gj))) jY) (E (Z (G (H (F gj))) m9) (E (Z (I (G (F gj))) mb) (E (Z (G (H (F gj))) p9) (E m3 (E (Z (I (G (F gj))) lM) (E (Y 3999 jl) (E (Y 3999 kZ) (E (Y 3999 md) (E (Y 3999 me) (E (Z (I (G (F gj))) ig) (E (Z (G (H (F gj))) ng) (E (Y 3999 iI) (E (Y 3999 jf) (E (Y 3999 ll) (E (Y 3999 jW) (E (Y 3999 i4) (E (Y 3999 jX) (E (Y 3999 jo) (E (Y 3999 lm) (E (Y 3999 jN) (E (Y 3999 jk) (E (Y 3999 jq) (E (Y 3999 kf) (E (Y 3999 mf) (E (Y 3999 j2) (E (Y 3999 lr) (E (Y 3999 j3) (E (Y 3999 kg) (E (Y 3999 mg) (E (Y 3999 mh) (E (Y 3999 j4) (E (Y 3999 mi) (E (Z (I (G (F gj))) lF) (E (Z (I (G (F gj))) lk) (E (Z (I (G (F gj))) kN) (E (Z (I (G (F gj))) kO) (E (Z (I (G (F gj))) jJ) (E (Z (I (G (F gj))) lj) (E (Z (I (G (F gj))) kP) (E (Z (I (G (F gj))) lL) (E (Z (I (G (F gj))) kQ) J))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma qb:X 29444014107 aq 8:=U _ (H (H (F gj))) (Z (I (I (F gh))) lO)
lemma qa:X n0 ac 5:=O (F (H (F gj))) (E lI J) (by decide +kernel)
lemma qc:X 11811205131 ae 5:=U _ (I (H (F gj))) (Z (G (F (F gj))) qa)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qo:T eI aq 12 fm:=N (H (F (F gj))) (E (Z (F (F (F gj))) jY) (E (Y 4030 lr) (E (Y 4030 j3) (E m4 (E (Z (F (F (F gj))) i3) (E (Z (I (F (F gj))) mH) (E (Z (F (F (F gj))) kN) (E (Z (F (F (F gj))) lk) (E (Z (F (F (F gj))) jJ) (E (Z (F (F (F gj))) kP) (E qb (E (Z (I (F (F gj))) qc) (E (Z (F (F (F gj))) mb) J))))))))))))) (by decide +kernel)
lemma nh:X fE aB 10:=U _ (G (I (F gj))) (Z (G (G (F gf))) kb)
lemma qm:T eI aB 12 gy:=N (H (I (F gj))) (E nh J) (by decide +kernel)
lemma ni:X f9 ai 6:=U _ (F (I (F gj))) (Z (I (F (G gf))) ig)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nj:X gF az 10:=O (I (I (F gj))) (E lK (E mY (E (Z (F (G (G ge))) ni) (E mS (E (Z (G (G (I gj))) lX) J))))) (by decide +kernel)
lemma qd:X lD az 11:=O (H (G (I gj))) (E nj J) (by decide +kernel)
lemma nl:X f8 aC 11:=U _ (F (G (I gj))) (Z (I (G (I gj))) qd)
lemma qk:T eI aC 12 fy:=N (G (H (I gj))) (E nl J) (by decide +kernel)
lemma nm:X fp ay 10:=U _ (H (H (I gj))) (Z (G (G (F gf))) kb)
lemma qi:T eI ay 12 e3:=N (F (H (I gj))) (E nm J) (by decide +kernel)
lemma nn:X f5 ac 6:=U _ (I (H (I gj))) (Z (I (F (G gf))) ig)
lemma k5:X iX INP_ALL 5:=U _ (G (F (I gj))) (Y 3612 jk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qj:T eI ac 12 eY:=N (H (F (I gj))) (E i3 (E jj (E k0 (E nc (E nd (E lq (E k3 (E lW (E jY (E mb (E lM (E (Y 4031 jl) (E (Y 4031 kZ) (E (Y 4031 md) (E (Y 4031 me) (E ig (E nn (E (Y 4031 iI) (E (Y 4031 jf) (E (Y 4031 ll) (E (Y 4031 jW) (E (Y 4031 i4) (E (Y 4031 jX) (E (Y 4031 jo) (E (Y 4031 lm) (E (Y 4031 jN) (E (Y 4031 jk) (E (Y 4031 jq) (E (Y 4031 kf) (E (Y 4031 mf) (E (Y 4031 j2) (E (Y 4031 lr) (E (Y 4031 j3) (E (Y 4031 k5) (E (Y 4031 kg) (E (Y 4031 mg) (E (Y 4031 mh) (E (Y 4031 j4) (E (Y 4031 mi) (E lF (E lk (E kN (E kO (E jJ (E lj (E kP (E lL (E kQ J)))))))))))))))))))))))))))))))))))))))))))))))) (expandR eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 9 (Rq eI fx dO ac eY eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 0x9e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a59659659659249238a28a28a2 12) qh (all_first k4 (Fn eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11) 4 qg (all_next k4 (Fn eI fx fq eH 0x820820820820820820820820820820820820820820820820820820820820820820820820 11) 4 3 qf qe)))
lemma ql:T eI ac 12 e3:=B fN (G (F (I gg))) qi (rootFree_reqMono (F (F (I gj))) qj)
lemma qn:T eI ac 12 fy:=B fs (F (H (I gg))) qk (rootFree_reqMono (I (F (I gj))) ql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gk:((((((((((fy.all (fun r=>[gA,63,f4].contains r))&&(chkTr (unpackSw 0x362149530f18979b7236600c36db5553cf2498617646a1) fZ eI au a1))&&(a1.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x51608420a82239069c) eI fZ ai cq))&&((((cq.all (fun a=>au.contains a))&&(chkKill eI 12 14 bI))&&(bI.all (fun a=>ai.contains a)))&&(chkKill eI 12 14 bJ)))&&((((bJ.all (fun a=>ai.contains a))&&(chkKill eI 12 14 bK))&&(bK.all (fun a=>ai.contains a)))&&(chkKill hE 11 14 bL)))&&((((bL.all (fun a=>ak.contains a))&&(chkKill gF 10 14 az))&&(chkKill eI 12 14 bM))&&(bM.all (fun a=>ai.contains a))))&&(((((((chkKill eI 12 14 ai)&&(chkKill fZ 12 14 bN))&&(bN.all (fun a=>au.contains a)))&&(chkKill fZ 12 14 bq))&&((((bq.all (fun a=>au.contains a))&&(chkKill fZ 12 14 bO))&&(bO.all (fun a=>au.contains a)))&&(chkKill hE 11 14 bP)))&&((((bP.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x7844861836023055642616e03e34de1db35d2d545728f) eI eI ae a1))&&(chkTr (unpackSw 0x10b0070c914c08a0486db8615553cf) gG eI aj cr))&&(cr.all (fun a=>ae.contains a))))&&((((chkKill gG 12 14 br)&&(br.all (fun a=>aj.contains a)))&&(chkKill fZ 12 14 bQ))&&(bQ.all (fun a=>au.contains a)))))&&(((((((chkKill fZ 12 14 au)&&(chkTr (unpackSw 0x714c5556db3cf0c924386104810b) jd hG ax cs))&&(cs.all (fun a=>ax.contains a)))&&(checkNodeS gr lC ky e2 h9 141474 10 dP))&&((((chkKill gr 10 14 ax)&&(chkTr (unpackSw 0x49e31d01c19b79a4571562d58d43c52438423631e138b) eI eI al a1))&&(chkKill eI 12 14 bR))&&(bR.all (fun a=>al.contains a))))&&((((chkKill eL 10 14 aw)&&(chkTr (unpackSw fY) fE eL bs aL))&&(chkKill fE 10 14 bs))&&(chkKill gG 12 14 bS)))&&((((bS.all (fun a=>aj.contains a))&&(chkKill eI 12 14 bT))&&(bT.all (fun a=>ae.contains a)))&&(chkTr (unpackSw fC) e5 e5 ag aG))))&&(((((((chkTr (unpackSw 0x10e0200da15408871062275668a88d8d380759250c28f) hQ e5 ag aI)&&(chkTr (unpackSw iK) jG fw ag ap))&&(chkTr (unpackSw 0x7a049419a60830e00286155525b6c93cf0c32de29d) iZ hJ ag bt))&&(bt.all (fun a=>ac.contains a)))&&((((chkTr (unpackSw fC) eL eL ag aA)&&(chkTr (unpackSw 0x51d4a34cb5515d758539c32234a45140409a0200480ca14b10862164975d7091a41cc7e48e3) g2 gq ag aQ))&&(chkTr (unpackSw h7) fE eL ag aA))&&(chkTr (unpackSw 0x51d4a34c55515d758b39c32234445140a09a02014510862175d7091a42cb8e3) hU gq ag aQ)))&&((((chkTr (unpackSw 0x5024944ce5485e059a38130e3c745f4190020c916111b61a6cb7631882e27a0) i0 gU ag aV)&&(chkTr (unpackSw 0x48e60831401a1827a05d274c14c54f6c93d50db24386164204868308959170b10b) g3 eL ag aA))&&(checkNodeS eK ic hH eP lg 0x249249249249e4924 14 dQ))&&(chkKill eI 12 14 an)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qp:T eI ac 12 gy:=B gA (F (F (I gg))) qm (rootFree_reqMono (G (G (G gk))) qn)
lemma qr:T eI ac 12 fm:=B 63 (G (G (G gh))) qo qp
lemma qs:T eI ac 12 []:=B f4 (H (F (I gh))) qq qr
lemma kh:X eI ac 12:=subRefuteFrom_of_rootFree qs
lemma kk:X fZ au 12:=U _ (H (G (G gk))) (Z (F (G (G gk))) kh)
lemma k6:X eI ai 12:=U _ (I (G (G gk))) (Z (G (H (G gk))) kk)
lemma wn:T eK bI 14 [63,iC,gA,fN,fs,gO,fK,ib,gH,ft]:=killP (H (H (G gk))) (Z (F (H (G gk))) k6)
lemma wo:T eK bJ 14 [63,iC,gA,fN,f4,gO,fK,ib,gH,ft]:=killP (I (H (G gk))) (Z (G (F (G gk))) k6)
lemma wp:T eK bK 14 [63,iC,gA,fs,f4,gO,fK,ib,gH,ft]:=killP (H (F (G gk))) (Z (F (F (G gk))) k6)
lemma wq:T eK bL 14 [63,iC,fN,fs,f4,gO,fK,ib,gH,ft]:=killP (I (F (G gk))) (Z (G (I (G gk))) kL)
lemma wr:T eK az 14 [63,gA,fN,fs,f4,gO,fK,ib,gH,ft]:=killP (H (I (G gk))) nj
lemma wt:T eK bM 14 [iC,gA,fN,fs,f4,gO,fK,ib,gH,ft]:=killP (F (I (G gk))) (Z (I (I (G gk))) k6)
lemma wu:T eK ai 14 [63,iC,gA,fN,fs,f4,gO,fK,ib,gH,ft]:=killP (G (G (H gk))) k6
lemma wv:T eK bN 14 [63,iC,gA,fN,fs,gO,fK,f0,gH,ft]:=killP (H (G (H gk))) (Z (F (G (H gk))) kk)
lemma ww:T eK bq 14 [63,iC,gA,fN,f4,gO,fK,f0,gH,ft]:=killP (I (G (H gk))) (Z (G (H (H gk))) kk)
lemma wx:T eK bO 14 [63,iC,gA,fs,f4,gO,fK,f0,gH,ft]:=killP (H (H (H gk))) (Z (F (H (H gk))) kk)
lemma wy:T eK bP 14 [63,iC,fN,fs,f4,gO,fK,f0,gH,ft]:=killP (I (H (H gk))) (Z (G (F (H gk))) kL)
lemma mj:X eI ae 12:=U _ (H (F (H gk))) (Z (F (G (G gk))) kh)
lemma lt:X gG aj 12:=U _ (F (F (H gk))) (Z (I (F (H gk))) mj)
lemma wz:T eK br 14 eT:=killP (G (I (H gk))) (Z (H (I (H gk))) lt)
lemma wB:T eK bQ 14 [iC,gA,fN,fs,f4,gO,fK,f0,gH,ft]:=killP (F (I (H gk))) (Z (I (I (H gk))) kk)
lemma wC:T eK au 14 [63,iC,gA,fN,fs,f4,gO,fK,f0,gH,ft]:=killP (G (G (F gk))) kk
lemma qt:X jd ax 7:=U _ (H (G (F gk))) (Z (F (G (F gk))) lN)
lemma qu:X gr ax 10:=O (I (G (F gk))) (E lN (E li (E qt J))) (by decide +kernel)
lemma wD:T eK ax 14 [63,iC,gA,fN,fs,gO,ib,f0,gH,ft]:=killP (G (H (F gk))) qu
lemma np:X eI al 12:=U _ (H (H (F gk))) (Z (F (G (G gk))) kh)
lemma wE:T eK bR 14 [63,iC,gA,fN,f4,gO,ib,f0,gH,ft]:=killP (F (H (F gk))) (Z (I (H (F gk))) np)
lemma wF:T eK aw 14 [63,iC,gA,fs,f4,gO,ib,f0,gH,ft]:=killP (G (F (F gk))) kb
lemma qv:X fE bs 10:=U _ (H (F (F gk))) (Z (G (G (F gf))) kb)
lemma wG:T eK bs 14 [63,iC,fN,fs,f4,gO,ib,f0,gH,ft]:=killP (F (F (F gk))) qv
lemma wH:T eK bS 14 [63,gA,fN,fs,f4,gO,ib,f0,gH,ft]:=killP (I (F (F gk))) (Z (G (I (F gk))) lt)
lemma wI:T eK bT 14 [iC,gA,fN,fs,f4,gO,ib,f0,gH,ft]:=killP (H (I (F gk))) (Z (F (I (F gk))) mj)
lemma nq:X e5 ag 9:=U _ (I (I (F gk))) (Z (F (G (G gh))) jj)
lemma mk:X hQ ag 9:=U _ (G (G (I gk))) (Z (H (H (G gj))) j0)
lemma nr:X jG ag 6:=U _ (H (G (I gk))) (Z (I (F (G gf))) ig)
lemma qw:X iZ ag 9:=U _ (F (G (I gk))) (Z (I (G (I gk))) lq)
lemma qx:X eL ag 9:=U _ (G (H (I gk))) (Z (I (F (I gh))) i3)
lemma qy:X g2 ag 9:=U _ (H (H (I gk))) (Z (F (I (G ge))) kT)
lemma qz:X fE ag 9:=U _ (F (H (I gk))) (Z (I (F (I gh))) i3)
lemma qA:X hU ag 9:=U _ (I (H (I gk))) (Z (F (I (G ge))) kT)
lemma qB:X i0 ag 9:=U _ (G (F (I gk))) (Z (G (H (G gh))) kR)
lemma qC:X g3 ag 9:=U _ (H (F (I gk))) (Z (I (F (I gh))) i3)
lemma wJ:T eK ag 14 fM:=N (F (F (I gk))) (E nq (E mU (E mk (E nr (E qw (E qx (E qy (E qz (E qA (E qB (E qC J))))))))))) (by decide +kernel)
lemma wK:T eK an 14 [63,iC,gA,fN,fs,fK,ib,f0,gH,ft]:=killP (I (F (I gk))) (Z (I (G (F gj))) kh)
abbrev k7:List St:=(Rq eI fx dZ INP_ALL eT eH 0x20820820820820820820820820820820820 0x249249629659659659659659659659658a2 11).flatMap (kidsL eI eH 0x20820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qL:(Rq eI fx dZ INP_ALL eT eH 0x20820820820820820820820820820820820 0x249249629659659659659659659659658a2 11).all (fun s=>!isGoalW fx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qK:(k7.take 22).all (Fn eI fx fq eH 0x20820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qJ:((k7.drop 22).take 15).all (Fn eI fx fq eH 0x20820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qI:(k7.drop 37).all (Fn eI fx fq eH 0x20820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gl:((((((((((chkKill f8 11 14 aC)&&(chkKill fp 10 14 ay))&&(chkKill fE 10 14 aB))&&(chkKill gG 12 14 aR))&&((((aR.all (fun a=>aj.contains a))&&(chkKill eI 12 14 aq))&&(chkKill eI 12 14 ac))&&(chkTr (unpackSw 0x52149f4e35625e05a435145104514565d75d1cb2cb7e48e3) 32220120990 gU ah aV)))&&((((chkTr (unpackSw 0x5134945d738d30e45109f0200610e21631246876086496ca74b70c2201a11df2622e42a381f7a0) g2 gq ah aQ)&&(chkTr (unpackSw fW) eL eL ah aA))&&(checkNodeS eI fx fq eH g9 nU 11 dR))&&(chkTr (unpackSw 0x49d31e01c19a79b5d775d4571562d48d55453c52428434e365b3550431e07e151169d39708521181758b423) kG gw af aD)))&&((((chkTr (unpackSw 0x10671e8a459248d5505d150f4ce29118d2502d220f1ce412) 44711448617 kG ak ct)&&(ct.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x460248630518478311070e59229088f0626604e434f1c37e10dc6e155e3cf26285b15e7642e48d509b221) 63265546298 f8 ak bn))&&(checkNodeS eI fx fq eH g9 2082 11 dS)))&&(((((((chkTr (unpackSw iR) hQ e5 ae aI)&&(checkNodeS eI fx fq eH g9 nU 11 dT))&&(chkTr (unpackSw 0x1a49d31e19b79c1144182958963461c37c43e42612cf) fp fp al a2))&&(a2.all (fun a=>ac.contains a)))&&((((checkNodeS eI fx fq eH g9 nU 11 dU)&&(chkTr (unpackSw 0x4866023010041837857544461562d58d75546da3c20da25b85d4d766034505d1e17e35176853a309d2238117112a3) 45812809770 gw af aD))&&(checkNodeS eI fx fq eH g9 2210 11 dV))&&(checkNodeS eI fx fq eH 32 34 11 dW)))&&((((checkNodeS eI fx fq eH 32 33 11 dX)&&(checkNodeS eI fx fq eH 32 34 11 bB))&&(checkNodeS eI fx fq eH 32 33 11 bA))&&(checkNodeS eI fx fq eH 32 33 11 bU)))&&((((chkTr (unpackSw fY) fE eL INP_ALL cg)&&(chkTr (unpackSw 0x5533cd6df6226606a17237642470c1) f5 f9 INP_ALL cp))&&(chkTr (unpackSw il) hU gq INP_ALL dY))&&(chkTr (unpackSw 0x8420a39051669c822) fp hU INP_ALL cu))))&&(((((((checkNodeS eI fx fq eH 0x20820820820820820820820820820820820 0x249249629659659659659659659659658a2 11 dZ)&&(eT.all (fun r=>[gO,63,gA,fN,fs,f4,fK,f0,gH,ft].contains r)))&&(eW.all (fun r=>[f0,63,gA,fN,fs,f4,fK,gH,ft].contains r)))&&(e1.all (fun r=>[ft,63,gA,fN,fs,f4,fK,gH].contains r)))&&((((fa.all (fun r=>[fK,63,gA,fN,fs,f4,gH].contains r))&&(INP_ALL.all (fun a=>a==gH||ao.contains a)))&&(fj.all (fun r=>[gH,63,gA,fN,fs,f4].contains r)))&&(INP_ALL.all (fun a=>a==gA||ak.contains a))))&&((((chkTr (unpackSw gR) fZ eI INP_ALL br)&&(chkTr (unpackSw iH) f5 f9 ah aS))&&(chkTr (unpackSw 0x206244a132219f7a310870c58940a2a304e6524cf3501e27ca0d26de55b3de26484c15e5c32e408f68f221) i0 e5 ah aG))&&(chkTr (unpackSw 0x206224a33241a11147164182956443461c33de25b2cf) fp fp ah a2)))&&((((chkTr (unpackSw 0x4a41a062232302155e25a3dd0db4cc34b04945715510f) hJ hJ ah bt)&&(chkTr (unpackSw 0x206224a43231a110e71059228f6444c61c355e25b2d5) fE fp ah a2))&&(chkTr (unpackSw 0x1230200df1640a206170b6086c774c68a6497a186049455451418924830e3ce38e) iZ e5 ah aI))&&(chkTr (unpackSw 0x5d245074e2d114d8cf54f3e26e02630df8614ce3601dd0597db52121709349132361d18b00b7975a3423285) g3 eL ah cv))))&&(((((((cv.all (fun a=>ai.contains a))&&(checkNodeS eK ic hH eP 0x820820820820820820 0x9249249249278a4924 14 d0))&&(chkKill eI 12 14 al))&&(chkTr (unpackSw il) 425985625 fv af bu))&&((((bu.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x4956153140181977965db75545a1552dd8dc54f6d43ce0da25184e4c965734805d1cb7d152168f39108922380b5a371110b) 920346678 e9 af aH))&&(chkTr (unpackSw 0x5144944d638e30e35008800904a0c714c10b6a06216626df7647232221a01df2612e42a3) 40358906176 fv af bu))&&(checkNodeS eK ic hH eP iv 630606117 14 d1)))&&((((chkKill hE 11 14 ak)&&(chkKill gG 12 14 aj))&&(chkKill eI 12 14 ae))&&(chkTr (unpackSw 0x704a0880c910b14c1c920a3503904d651665c69c7e2822) gF e5 aj aI)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wL:T eK aC 14 [63,iC,gA,fN,f4,fK,ib,f0,gH,ft]:=killP (G (G (G gl))) nl
lemma wM:T eK ay 14 [63,iC,gA,fs,f4,fK,ib,f0,gH,ft]:=killP (H (G (G gl))) nm
lemma wN:T eK aB 14 [63,iC,fN,fs,f4,fK,ib,f0,gH,ft]:=killP (F (G (G gl))) nh
lemma wO:T eK aR 14 [63,gA,fN,fs,f4,fK,ib,f0,gH,ft]:=killP (I (G (G gl))) (Z (G (H (G gl))) lt)
lemma wP:T eK aq 14 [iC,gA,fN,fs,f4,fK,ib,f0,gH,ft]:=killP (H (H (G gl))) (Z (F (F (F gj))) kh)
lemma wQ:T eK ac 14 [63,iC,gA,fN,fs,f4,fK,ib,f0,gH,ft]:=killP (F (H (G gl))) kh
lemma q7:X 32220120990 ah 9:=U _ (I (H (G gl))) (Z (G (H (G gh))) kR)
lemma q8:X g2 ah 9:=U _ (G (F (G gl))) (Z (F (I (G ge))) kT)
lemma ns:X eL ah 9:=U _ (H (F (G gl))) (Z (I (F (I gh))) i3)
lemma q4:T eI ah 11 []:=N (F (F (G gl))) (E ma (E ns J)) (by decide +kernel)
lemma ml:X kG af 8:=U _ (I (F (G gl))) (Z (I (I (F gf))) je)
lemma qD:X 44711448617 ak 8:=U _ (G (I (G gl))) (Z (H (I (G gl))) ml)
lemma qE:X 63265546298 ak 10:=U _ (F (I (G gl))) (Z (I (F (F gi))) l5)
lemma q2:T eI ak 11 fm:=N (I (I (G gl))) (E qD (E qE J)) (by decide +kernel)
lemma qF:X hQ ae 9:=U _ (G (G (H gl))) (Z (H (H (G gj))) j0)
lemma q0:T eI ae 11 it:=N (H (G (H gl))) (E mZ (E qF J)) (by decide +kernel)
lemma qG:X fp al 9:=U _ (F (G (H gl))) (Z (I (G (H gl))) k0)
lemma qY:T eI al 11 fy:=N (G (H (H gl))) (E m0 (E qG J)) (by decide +kernel)
lemma qH:X 45812809770 af 8:=U _ (H (H (H gl))) (Z (I (I (F gf))) je)
lemma qW:T eI af 11 e3:=N (F (H (H gl))) (E ml (E qH J)) (by decide +kernel)
lemma qU:T eI ao 11 eY:=N (I (H (H gl))) (E lZ J) (by decide +kernel)
lemma qS:T eI ag 11 fj:=N (G (F (H gl))) (E mk J) (by decide +kernel)
lemma qQ:T eI ad 11 fa:=N (H (F (H gl))) (E je J) (by decide +kernel)
lemma qO:T eI ai 11 e1:=N (F (F (H gl))) (E kS J) (by decide +kernel)
lemma qM:T eI ac 11 eW:=N (I (F (H gl))) (E jj J) (by decide +kernel)
lemma nt:X fE INP_ALL 8:=U _ (G (I (H gl))) (Y 2809 kW)
lemma nu:X f5 INP_ALL 5:=U _ (H (I (H gl))) (Y 3612 jk)
lemma mm:X hU INP_ALL 8:=U _ (F (I (H gl))) (Y 2553 ln)
lemma nv:X fp INP_ALL 8:=U _ (I (I (H gl))) (Y 1529 mm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qN:T eI INP_ALL 11 eT:=N (G (G (F gl))) (E kW (E nt (E k5 (E jq (E jk (E kY (E nu (E kg (E mg (E mh (E lr (E i4 (E j4 (E mf (E j3 (E kf (E mi (E jN (E nv (E j2 (E kZ (E md (E me J))))))))))))))))))))))) (expandR eI fx fq eH 0x20820820820820820820820820820820820 8 (Rq eI fx dZ INP_ALL eT eH 0x20820820820820820820820820820820820 0x249249629659659659659659659659658a2 11) qL (all_first k7 (Fn eI fx fq eH 0x20820820820820820820820820820820820 10) 22 qK (all_next k7 (Fn eI fx fq eH 0x20820820820820820820820820820820820 10) 22 15 qJ qI)))
lemma qP:T eI INP_ALL 11 eW:=B gO (G (H (F gh))) qM (rootFree_reqMono (H (G (F gl))) qN)
lemma qR:T eI INP_ALL 11 e1:=B f0 (H (H (F gh))) qO (rootFree_reqMono (F (G (F gl))) qP)
lemma qT:T eI INP_ALL 11 fa:=B ft (G (F (F gh))) qQ (rootFree_reqMono (I (G (F gl))) qR)
lemma qV:T eI INP_ALL 11 fj:=B fK (I (H (F gh))) qS (rootFree_reqMono (G (H (F gl))) qT)
lemma qX:T eI INP_ALL 11 eY:=B gH (H (H (F gl))) qU (rootFree_reqMono (F (H (F gl))) qV)
lemma qZ:T eI INP_ALL 11 e3:=B fN (F (I (F ge))) qW (rootFree_reqMono (F (F (I gj))) qX)
lemma q1:T eI INP_ALL 11 fy:=B fs (I (H (F ge))) qY (rootFree_reqMono (I (F (I gj))) qZ)
lemma q3:T eI INP_ALL 11 it:=B 63 (G (G (I ge))) q0 q1
lemma q5:T eI INP_ALL 11 fm:=B gA (I (H (F gl))) q2 q3
lemma q6:T eI INP_ALL 11 []:=B f4 (F (G (I ge))) q4 q5
lemma nx:X eI INP_ALL 11:=subRefuteFrom_of_rootFree q6
lemma mn:X fZ INP_ALL 11:=U _ (G (F (F gl))) (Y 3837 nx)
lemma q9:X f5 ah 6:=U _ (H (F (F gl))) (Z (F (G (G gi))) kX)
lemma ra:X i0 ah 9:=U _ (F (F (F gl))) (Z (F (G (G gh))) jj)
lemma rb:X fp ah 9:=U _ (I (F (F gl))) (Z (I (G (H gl))) k0)
lemma rc:X hJ ah 9:=U _ (G (I (F gl))) (Z (I (G (I gk))) lq)
lemma rd:X fE ah 9:=U _ (H (I (F gl))) (Z (I (G (H gl))) k0)
lemma re:X iZ ah 9:=U _ (F (I (F gl))) (Z (H (H (G gj))) j0)
lemma rf:X g3 ah 9:=U _ (I (I (F gl))) (Z (G (G (I gl))) kS)
lemma wR:T eK ah 14 eM:=N (H (G (I gl))) (E q7 (E q8 (E ns (E (Y 4063 mn) (E q9 (E ra (E rb (E rc (E ma (E rd (E re (E rf J)))))))))))) (by decide +kernel)
lemma wS:T eK al 14 [63,iC,gA,fN,f4,gO,fK,ib,f0,gH,ft]:=killP (F (G (I gl))) np
lemma ny:X 425985625 af 8:=U _ (I (G (I gl))) (Z (G (H (I gl))) lP)
lemma nz:X 920346678 af 9:=U _ (H (H (I gl))) (Z (G (F (H gi))) ke)
lemma rg:X 40358906176 af 8:=U _ (F (H (I gl))) (Z (G (H (I gl))) lP)
lemma wT:T eK af 14 fJ:=N (I (H (I gl))) (E ny (E nz (E kR (E ml (E rg J))))) (by decide +kernel)
lemma wU:T eK ak 14 [63,iC,fN,fs,f4,gO,fK,ib,f0,gH,ft]:=killP (G (F (I gl))) kL
lemma wV:T eK aj 14 [63,gA,fN,fs,f4,gO,fK,ib,f0,gH,ft]:=killP (H (F (I gl))) lt
lemma wW:T eK ae 14 [iC,gA,fN,fs,f4,gO,fK,ib,f0,gH,ft]:=killP (F (F (I gl))) mj
lemma mo:X gF aj 9:=U _ (I (F (I gl))) (Z (H (H (G gj))) j0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm:((((((((((chkTr (unpackSw g8) 869219520 e5 aj aI)&&(chkTr (unpackSw hO) e9 e9 ae aH))&&(chkTr (unpackSw 0x904808a0c710b14c19b1da21c25929d2de30f3904955167a1822) 903306560 e9 aj a3))&&(a3.all (fun a=>ae.contains a)))&&((((checkNodeS eU gb gc eJ h9 141474 12 d2)&&(chkTr (unpackSw 0x308419b1da21c25929d2de30f39049551661c69c7a1822) ga e9 ae a3))&&(checkNodeS eU gb gc eJ h9 141474 12 d3))&&(chkTr (unpackSw 0x4986153180161947975d274f1502ce8d15506c32428454ce6497cb50f81d591) 771943342 nR ak cw)))&&((((cw.all (fun a=>ad.contains a))&&(checkNodeS eU gb gc eJ g9 2209 12 d4))&&(chkTr (unpackSw 0x1b05909c0da11d15e1891c920a30f34f3904954d551661c65b7a17e1822) iw e9 al a3))&&(chkTr (unpackSw fu) gF e5 al aG)))&&((((checkNodeS eU gb gc eJ g9 2210 12 d5)&&(checkNodeS eU gb gc eJ g9 2211 12 d6))&&(checkNodeS eU gb gc eJ 32 33 12 d7))&&(checkNodeS eU gb gc eJ 32 34 12 bU)))&&(((((((chkTr (unpackSw fX) gF gF ai cx)&&(cx.all (fun a=>aj.contains a)))&&(checkNodeS eU gb gc eJ 32 34 12 d8))&&(chkTr (unpackSw 0x49561b30f0031897a14d565b34f0431c97e1) kB e9 au aH))&&((((checkNodeS eU gb gc eJ 32 34 12 d9)&&(checkNodeS eU gb gc eJ 32 35 12 bB))&&(chkTr (unpackSw 0x2488606da5540c23ce) jH g5 INP_ALL aZ))&&(chkTr (unpackSw 0x7da79b8dd81989e85c4955d70031451892cb30f451) 374865942 gV INP_ALL bH)))&&((((chkTr (unpackSw 0x6c4683705601746642) mG g5 INP_ALL aZ)&&(chkTr (unpackSw 0x5543ce6da8427817c48038858c6248) 460064475 iW INP_ALL cf))&&(checkNodeS gD 239075661 289146514 i8 ft 34956261602 9 ea))&&(chkTr (unpackSw 0x5064854c15425c358439e31d3593da45b41c00404561c65d20c18b1cb24b8247a37e3863) g1 gu ae aK)))&&((((chkTr (unpackSw iF) e9 gP ai a4)&&(a4.all (fun a=>ac.contains a)))&&(checkNodeS iG ip 2997938 jD 32 32 9 eb))&&(chkTr (unpackSw fu) 988524218 iG ae cy))))&&(((((((cy.all (fun a=>ai.contains a))&&(checkNodeS eZ gI gJ eH g9 2083 10 ec))&&(chkTr (unpackSw 0x19228e20d2511cf2d061070f6926ce64d75102412009f0e30611623224213a43e035f4637988948138577d58d6) jF g0 ak bk))&&(chkTr (unpackSw 0x48f61130e01218e7905db75d45a15d2d18dc5556d73d40db24f8554c364534205d1c57db5216a33a309721770b405) iw gP ak a4))&&((((checkNodeS eZ gI gJ eH g9 2147 10 ed)&&(chkTr (unpackSw 0x49e31d01b19c79a4571552d68d45556db3c50c32438424d565b34b0491c37c33a30a11232a3) jI fw al ap))&&(chkTr (unpackSw 0x6da3ce8602480c2554) jG f9 al aS))&&(checkNodeS eZ gI gJ eH h9 145635 10 ee)))&&((((chkTr (unpackSw 0x4956153140171987965db75545a15d2d58dc54f6d43ce0d125a84e4c36573420451dd7d152168f3910a32238055a371110b) jH fw af ap)&&(chkTr (unpackSw 0x4964d631035000404468960a6476c874c70b1881ca7a27e2) iD gu af aK))&&(checkNodeS eZ gI gJ eH g9 2275 10 ef))&&(chkTr (unpackSw 0x1761d48530b1917a311671c58440a2908a205665c4c434a1d07e215575b5c34492cf8e1) mG fw ao ap)))&&((((checkNodeS eZ gI gJ eH 32 35 10 eg)&&(chkTr (unpackSw 0x918330f49561b7a10431c934f4d565b7e10890ca10b14c) kH fw au ap))&&(checkNodeS eZ gI gJ eH 32 35 10 eh))&&(chkTr (unpackSw 0x930b48c60878a0431c93454c66437c409b39d51e81c0dc3e356411d59215e) iw ga aj aT))))&&(((((((chkTr (unpackSw 0x48c60a30b0097887564571558d43dd0db85a4d565b3450431c97c33a30a1123) 1022611200 gP aj a4)&&(checkNodeS eZ gI gJ eH g9 nU 10 ei))&&(chkTr (unpackSw 0x31f3647d24d81cc65e0463a13e2423) 183084 fQ INP_ALL bp))&&(chkTr (unpackSw 0x5d254f3d56db2490c38614ce48d591) 637689894 f1 INP_ALL bd))&&((((checkNodeS eZ gI gJ eH ik 0x8e4924924924 10 ej)&&(checkNodeS eZ gI gJ eH ik 0x8e4924924924 10 ek))&&(checkNodeS eZ gI gJ eH ix 2513169434916 10 el))&&(fk.all (fun r=>[f0,63,iC,gA,fN,fs,fK,ib,gH].contains r))))&&((((e8.all (fun r=>[fK,63,iC,gA,fN,fs,ib,gH].contains r))&&(ff.all (fun r=>[iC,63,gA,fN,fs,ib,gH].contains r)))&&(fl.all (fun r=>[ib,63,gA,fN,fs,gH].contains r)))&&(fB.all (fun r=>[gH,63,gA,fN,fs].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rh:X 869219520 aj 9:=U _ (G (G (G gm))) (Z (H (H (G gj))) j0)
lemma lu:X e9 ae 9:=U _ (H (G (G gm))) (Z (G (F (H gi))) ke)
lemma nA:X 903306560 aj 9:=U _ (F (G (G gm))) (Z (I (G (G gm))) lu)
lemma sC:T eU aj 12 []:=N (G (H (G gm))) (E mo (E rh (E nA J))) (by decide +kernel)
lemma nB:X ga ae 9:=U _ (H (H (G gm))) (Z (I (G (G gm))) lu)
lemma sy:T eU ae 12 ia:=N (F (H (G gm))) (E lu (E nB (E j0 J))) (by decide +kernel)
lemma ri:X 771943342 ak 9:=U _ (I (H (G gm))) (Z (G (F (G gm))) mP)
lemma sw:T eU ak 12 hZ:=N (H (F (G gm))) (E l6 (E ri J)) (by decide +kernel)
lemma rj:X iw al 9:=U _ (F (F (G gm))) (Z (I (G (G gm))) lu)
lemma nC:X gF al 9:=U _ (I (F (G gm))) (Z (F (G (G gh))) jj)
lemma su:T eU al 12 f3:=N (G (I (G gm))) (E rj (E nC J)) (by decide +kernel)
lemma sr:T eU af 12 fA:=N (H (I (G gm))) (E ny (E nz J)) (by decide +kernel)
lemma sp:T eU ao 12 fP:=N (F (I (G gm))) (E l5 J) (by decide +kernel)
lemma sn:T eU ag 12 fr:=N (I (I (G gm))) (E nq J) (by decide +kernel)
lemma rk:X gF ai 9:=U _ (G (G (H gm))) (Z (H (G (H gm))) mo)
lemma sk:T eU ai 12 fe:=N (F (G (H gm))) (E rk J) (by decide +kernel)
lemma si:T eU ac 12 e7:=N (I (I (G gm))) (E jj J) (by decide +kernel)
lemma rl:X kB au 9:=U _ (I (G (H gm))) (Z (G (F (H gi))) ke)
lemma sg:T eU au 12 e0:=N (G (H (H gm))) (E rl J) (by decide +kernel)
lemma se:T eU ad 12 eQ:=N (H (H (H gm))) (E je J) (by decide +kernel)
lemma nD:X jH INP_ALL 5:=U _ (F (H (H gm))) (Y 1818 iU)
lemma mq:X 374865942 INP_ALL 5:=U _ (I (H (H gm))) (Y 2281 jW)
lemma kl:X mG INP_ALL 5:=U _ (G (F (H gm))) (Y 1818 iU)
lemma nE:X 460064475 INP_ALL 8:=U _ (H (F (H gm))) (Y 1786 lS)
lemma nI:X gD INP_ALL 9:=O (F (F (H gm))) (E kd (E nD (E mq (E l8 (E kl (E nE J)))))) (by decide +kernel)
lemma rn:X g1 ae 6:=U _ (I (F (H gm))) (Z (H (H (G gf))) kJ)
lemma rm:X e9 ai 8:=U _ (G (I (H gm))) (Z (H (I (H gm))) k3)
lemma nF:X iG ai 9:=O (F (I (H gm))) (E rm J) (by decide +kernel)
lemma ro:X 988524218 ae 9:=U _ (I (I (H gm))) (Z (G (G (F gm))) nF)
lemma rQ:T eZ ae 10 []:=N (H (G (F gm))) (E rn (E ro J)) (by decide +kernel)
lemma rp:X jF ak 6:=U _ (F (G (F gm))) (Z (G (H (G gi))) lX)
lemma rq:X iw ak 8:=U _ (I (G (F gm))) (Z (H (I (H gm))) k3)
lemma rO:T eZ ak 10 ly:=N (G (H (F gm))) (E rp (E rq J)) (by decide +kernel)
lemma rr:X jI al 6:=U _ (H (H (F gm))) (Z (I (F (G gf))) ig)
lemma rs:X jG al 6:=U _ (F (H (F gm))) (Z (F (G (G gi))) kX)
lemma rM:T eZ al 10 gE:=N (I (H (F gm))) (E rr (E kX (E rs J))) (by decide +kernel)
lemma rt:X jH af 6:=U _ (G (F (F gm))) (Z (I (F (G gf))) ig)
lemma ru:X iD af 6:=U _ (H (F (F gm))) (Z (H (H (G gf))) kJ)
lemma rK:T eZ af 10 gM:=N (F (F (F gm))) (E rt (E ru J)) (by decide +kernel)
lemma rv:X mG ao 6:=U _ (I (F (F gm))) (Z (I (F (G gf))) ig)
lemma rI:T eZ ao 10 fd:=N (G (I (F gm))) (E rv J) (by decide +kernel)
lemma rx:X kH au 6:=U _ (H (I (F gm))) (Z (I (F (G gf))) ig)
lemma rG:T eZ au 10 fB:=N (F (I (F gm))) (E rx J) (by decide +kernel)
lemma ry:X iw aj 8:=U _ (I (I (F gm))) (Z (G (I (G gj))) lp)
lemma rz:X 1022611200 aj 8:=U _ (G (G (I gm))) (Z (H (I (H gm))) k3)
lemma rE:T eZ aj 10 fl:=N (H (G (I gm))) (E ry (E rz J)) (by decide +kernel)
lemma km:X 183084 INP_ALL 5:=U _ (F (G (I gm))) (Y 931 jp)
lemma lv:X 637689894 INP_ALL 5:=U _ (I (G (I gm))) (Y 2713 jf)
lemma rC:T eZ ag 10 ff:=N (G (H (I gm))) (E (Y 3967 kl) (E (Y 3967 iU) (E (Y 3967 kg) (E (Y 3967 km) (E (Y 3967 kc) (E (Y 3967 lv) (E (Y 3967 j4) (E nr J)))))))) (by decide +kernel)
lemma rA:T eZ ai 10 e8:=N (H (H (I gm))) (E (Y 3583 kl) (E (Y 3583 iU) (E (Y 3583 kg) (E (Y 3583 km) (E (Y 3583 kc) (E (Y 3583 lv) (E (Y 3583 j4) (E ni J)))))))) (by decide +kernel)
lemma rB:T eZ INP_ALL 10 fk:=N (F (H (I gm))) (E kl (E iU (E kg (E km (E kc (E lv (E j4 J))))))) (by decide +kernel)
lemma rD:T eZ INP_ALL 10 e8:=B f0 (H (H (F gh))) rA (rootFree_reqMono (I (H (I gm))) rB)
lemma rF:T eZ INP_ALL 10 ff:=B fK (I (H (F gh))) rC (rootFree_reqMono (G (F (I gm))) rD)
lemma rH:T eZ INP_ALL 10 fl:=B iC (H (G (I ge))) rE (rootFree_reqMono (H (F (I gm))) rF)
lemma rJ:T eZ INP_ALL 10 fB:=B ib (G (I (F ge))) rG (rootFree_reqMono (F (F (I gm))) rH)
lemma rL:T eZ INP_ALL 10 fd:=B gH (H (H (F gl))) rI (rootFree_reqMono (I (F (I gm))) rJ)
abbrev js:List St:=(Rq eU gb es INP_ALL eM eJ 0x20820820820820820820820820820 0x239a39a69a69a69a69a69a69a1862 12).flatMap (kidsL eU eJ 0x20820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc:(Rq eU gb es INP_ALL eM eJ 0x20820820820820820820820820820 0x239a39a69a69a69a69a69a69a1862 12).all (fun s=>!isGoalW gb s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r9:(js.take 14).all (Fn eU gb gc eJ 0x20820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r8:((js.drop 14).take 16).all (Fn eU gb gc eJ 0x20820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r7:((js.drop 30).take 2).all (Fn eU gb gc eJ 0x20820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r6:((js.drop 32).take 7).all (Fn eU gb gc eJ 0x20820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5:(js.drop 39).all (Fn eU gb gc eJ 0x20820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gn:((((((((((fd.all (fun r=>[fN,63,gA,fs].contains r))&&(gM.all (fun r=>[fs,63,gA].contains r)))&&(chkTr (unpackSw 0x8910b14c0070ca048) kH g1 INP_ALL aY))&&(chkTr (unpackSw 0x51308720181f38d69910b14c0ca048) g0 g1 INP_ALL aY))&&((((chkTr (unpackSw 0x31f6013647d24d81cc64605e3a16833e26c4423705) 738380544 fQ INP_ALL bp)&&(chkTr (unpackSw 0x28c8a471e598106412) jz g5 INP_ALL aZ))&&(checkNodeS fI iS iT fn 0x820820820820820820820 0x820924924924924924923 10 em))&&(checkNodeS fI iS iT fn gL jR 10 en)))&&((((checkNodeS fI iS iT fn gL 0x1f924924924924924923 10 eo)&&(checkNodeS fI iS iT fn gL jR 10 ep))&&(chkTr (unpackSw 0x7933527d84e41cc65e046815856897) iD fQ INP_ALL bp))&&(chkTr (unpackSw 0x9b01905a0dc15e11d) jI g1 INP_ALL aY)))&&((((checkNodeS fI iS iT fn 0x820820820820820820820820820820820820 0x924924924924924924924924924924924923 10 er)&&(gC.all (fun r=>[gA,iC,fs].contains r)))&&(hV.all (fun r=>[fs,iC].contains r)))&&(chkTr (unpackSw 0x5d22c654f3d56db2430c98614ce1c248d181591285) 637692288 f1 INP_ALL bd)))&&(((((((chkTr (unpackSw fY) 721599211 fH INP_ALL cc)&&(checkNodeS eU gb gc eJ 0x20820820820820820820820820820 0x239a39a69a69a69a69a69a69a1862 12 es))&&(eM.all (fun r=>[ft,63,iC,gA,fN,fs,gO,fK,ib,f0,gH].contains r)))&&(eQ.all (fun r=>[ib,63,iC,gA,fN,fs,gO,fK,f0,gH].contains r)))&&((((e0.all (fun r=>[gO,63,iC,gA,fN,fs,fK,f0,gH].contains r))&&(e7.all (fun r=>[f0,63,iC,gA,fN,fs,fK,gH].contains r)))&&(fe.all (fun r=>[fK,63,iC,gA,fN,fs,gH].contains r)))&&(fr.all (fun r=>[gH,63,iC,gA,fN,fs].contains r))))&&((((fP.all (fun r=>[fN,63,iC,gA,fs].contains r))&&(fA.all (fun r=>[fs,63,iC,gA].contains r)))&&(f3.all (fun r=>[gA,63,iC].contains r)))&&(chkTr (unpackSw fU) 66537906045 eU INP_ALL ah)))&&((((chkTr (unpackSw ks) 33814218719 eR INP_ALL ar)&&(chkTr (unpackSw g8) gG fZ INP_ALL az))&&(checkNodeS eV gt f6 eS g9 2147 10 et))&&(chkTr (unpackSw 0x1819531461679704c1c93494d564a7cb09220f6908110de25085d10629240c59871e886164) gV fw af ap))))&&(((((((checkNodeS eV gt f6 eS g9 2275 10 eu)&&(chkTr (unpackSw 0x1218e31049060f79104c34a4ca6497cb09820a3965106908170de3dc85d12441d59d45e5de) iY fw ak ap))&&(chkTr (unpackSw 0x1218f30e48e61179004c1c93494cf64b7ca0982156978160de2573cb5516dd85d10629840c59270689e164) hI ga ak aT))&&(checkNodeS eV gt f6 eS g9 2147 10 ev))&&((((chkTr (unpackSw 0x6016c46426837467057818447c28038c68851812441c22032c6285) kA f9 ae aS)&&(chkTr (unpackSw 0x1833054866027840431c934b4cc6497ca0842213a352468a8223dd55e6e22a35927232e4764) hI ga ae aT))&&(checkNodeS eV gt f6 eS g9 2147 10 ew))&&(chkTr (unpackSw 0x1219830c48661e7a404e1d435408f2153950d12573cb5456dd86310b41714c458) im fw ad ap)))&&((((checkNodeS eV gt f6 eS 32 35 10 ex)&&(chkTr (unpackSw 0x7974a319d61130b00585625c6d07d84e41de65234c0468e35d72d174b45d14529d71181521b68f) i1 f5 ao cz))&&(cz.all (fun a=>ac.contains a)))&&(checkNodeS eV gt f6 eS 32 35 10 ey)))&&((((chkTr (unpackSw 0x2486da01f1230a10e00621643ce554) 54774414528 e9 aj bo)&&(checkNodeS eV gt f6 eS g9 nU 10 ez))&&(chkTr (unpackSw 0x6086ca64768974c70b30e7a0002494) 37581109440 gZ INP_ALL a6))&&(chkTr (unpackSw ir) i1 gS INP_ALL a5))))&&(((((((checkNodeS eV gt f6 eS h5 n1 10 eA)&&(checkNodeS eV gt f6 eS h5 n1 10 eB))&&(checkNodeS eV gt f6 eS ik 0x924924924924 10 eC))&&(fh.all (fun r=>[f0,63,iC,gA,fN,f4,fK,gH,ft].contains r)))&&((((e6.all (fun r=>[fK,63,iC,gA,fN,f4,gH,ft].contains r))&&(fc.all (fun r=>[iC,63,gA,fN,f4,gH,ft].contains r)))&&(fg.all (fun r=>[gH,63,gA,fN,f4,ft].contains r)))&&(fz.all (fun r=>[ft,63,gA,fN,f4].contains r))))&&((((chkTr (unpackSw fX) 67628691328 eV INP_ALL bq)&&(chkTr (unpackSw 0x860249430e1a079a10b70b2a304a6444d63501e27dc0c96c35553cf26185b14c74c2e4) 65514495869 eZ INP_ALL an))&&(chkTr (unpackSw g8) g2 hU INP_ALL cu))&&(chkTr (unpackSw 0x55048d4ce50f5925d171e8a428c106) g3 g2 INP_ALL eD)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rN:T eZ INP_ALL 10 gM:=B fN (F (I (F ge))) rK (rootFree_reqMono (G (G (G gn))) rL)
lemma rP:T eZ INP_ALL 10 gE:=B fs (I (H (F ge))) rM (rootFree_reqMono (H (G (G gn))) rN)
lemma rR:T eZ INP_ALL 10 ly:=B gA (I (H (F gl))) rO (rootFree_reqMono (I (F (I gg))) rP)
lemma rS:T eZ INP_ALL 10 []:=B 63 (G (G (I ge))) rQ rR
lemma mr:X eZ INP_ALL 10:=subRefuteFrom_of_rootFree rS
lemma j5:X kH INP_ALL 5:=U _ (F (G (G gn))) (Y 3341 jO)
lemma jr:X g0 INP_ALL 5:=U _ (I (G (G gn))) (Y 3341 jO)
lemma kn:X 738380544 INP_ALL 5:=U _ (G (H (G gn))) (Y 931 jp)
lemma ko:X jz INP_ALL 5:=U _ (H (H (G gn))) (Y 1818 iU)
lemma rZ:T fI aj 10 []:=N (F (H (G gn))) (E (Y 4093 jl) (E (Y 4093 i9) (E (Y 4093 j5) (E (Y 4093 jr) (E (Y 4093 iU) (E (Y 4093 i4) (E (Y 4093 kn) (E (Y 4093 jn) (E (Y 4093 ko) (E (Y 4093 j1) (E (Y 4093 i2) (E (Y 4093 jg) (E nA (E mo J)))))))))))))) (by decide +kernel)
lemma rX:T fI al 10 ia:=N (I (H (G gn))) (E (Y 4079 jl) (E (Y 4079 i9) (E (Y 4079 j5) (E (Y 4079 jr) (E (Y 4079 iU) (E (Y 4079 i4) (E (Y 4079 kn) (E (Y 4079 jn) (E (Y 4079 ko) (E (Y 4079 j1) (E (Y 4079 i2) (E (Y 4079 jg) (E nC J))))))))))))) (by decide +kernel)
lemma rV:T fI ak 10 hV:=N (G (F (G gn))) (E (Y 4091 jl) (E (Y 4091 i9) (E (Y 4091 j5) (E (Y 4091 jr) (E (Y 4091 iU) (E (Y 4091 i4) (E (Y 4091 kn) (E (Y 4091 jn) (E (Y 4091 ko) (E (Y 4091 j1) (E (Y 4091 i2) (E (Y 4091 jg) (E l6 J))))))))))))) (by decide +kernel)
lemma rT:T fI ae 10 gC:=N (H (F (G gn))) (E (Y 4094 jl) (E (Y 4094 i9) (E (Y 4094 j5) (E (Y 4094 jr) (E (Y 4094 iU) (E (Y 4094 i4) (E (Y 4094 kn) (E (Y 4094 jn) (E (Y 4094 ko) (E (Y 4094 j1) (E (Y 4094 i2) (E (Y 4094 jg) (E nB J))))))))))))) (by decide +kernel)
lemma nG:X iD INP_ALL 5:=U _ (F (F (G gn))) (Y 931 jp)
lemma nH:X jI INP_ALL 5:=U _ (I (F (G gn))) (Y 3341 jO)
lemma rU:T fI INP_ALL 10 fA:=N (G (I (G gn))) (E jl (E j1 (E iI (E kY (E jg (E nG (E ko (E l8 (E i2 (E i4 (E i9 (E jn (E jr (E jk (E jO (E jq (E kf (E iU (E kn (E km (E kl (E nH (E j5 (E l7 J)))))))))))))))))))))))) (by decide +kernel)
lemma rW:T fI INP_ALL 10 gC:=B 63 (G (G (I ge))) rT rU
lemma rY:T fI INP_ALL 10 hV:=B gA (I (H (F gl))) rV (rootFree_reqMono (H (I (G gn))) rW)
lemma r3:T fI INP_ALL 10 ia:=B fs (I (H (F ge))) rX (rootFree_reqMono (F (I (G gn))) rY)
lemma r4:T fI INP_ALL 10 []:=B iC (H (G (I ge))) rZ r3
lemma nJ:X fI INP_ALL 10:=subRefuteFrom_of_rootFree r4
lemma sd:X 637692288 INP_ALL 5:=U _ (I (I (G gn))) (Y 2713 jf)
lemma nK:X 721599211 INP_ALL 8:=U _ (G (G (H gn))) (Y 2779 jL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sf:T eU INP_ALL 12 eM:=N (H (G (H gn))) (E nI (E mr (E nJ (E nH (E ko (E sd (E lv (E j1 (E jn (E l7 (E nD (E mq (E j5 (E jO (E nG (E i9 (E jL (E km (E nK J))))))))))))))))))) (expandR eU gb gc eJ 0x20820820820820820820820820820 9 (Rq eU gb es INP_ALL eM eJ 0x20820820820820820820820820820 0x239a39a69a69a69a69a69a69a1862 12) sc (all_first js (Fn eU gb gc eJ 0x20820820820820820820820820820 11) 14 r9 (all_next js (Fn eU gb gc eJ 0x20820820820820820820820820820 11) 14 16 r8 (all_next js (Fn eU gb gc eJ 0x20820820820820820820820820820 11) 30 2 r7 (all_next js (Fn eU gb gc eJ 0x20820820820820820820820820820 11) 32 7 r6 r5)))))
lemma sh:T eU INP_ALL 12 eQ:=B ft (G (F (F gh))) se (rootFree_reqMono (F (G (H gn))) sf)
lemma sj:T eU INP_ALL 12 e0:=B ib (G (I (F ge))) sg (rootFree_reqMono (I (G (H gn))) sh)
lemma sl:T eU INP_ALL 12 e7:=B gO (G (H (F gh))) si (rootFree_reqMono (G (H (H gn))) sj)
lemma so:T eU INP_ALL 12 fe:=B f0 (H (H (F gh))) sk (rootFree_reqMono (H (H (H gn))) sl)
lemma sq:T eU INP_ALL 12 fr:=B fK (I (H (F gh))) sn (rootFree_reqMono (F (H (H gn))) so)
lemma ss:T eU INP_ALL 12 fP:=B gH (H (H (F gl))) sp (rootFree_reqMono (I (H (H gn))) sq)
lemma sv:T eU INP_ALL 12 fA:=B fN (F (I (F ge))) sr (rootFree_reqMono (G (F (H gn))) ss)
lemma sx:T eU INP_ALL 12 f3:=B fs (I (H (F ge))) su (rootFree_reqMono (H (F (H gn))) sv)
lemma sB:T eU INP_ALL 12 hZ:=B gA (I (H (F gl))) sw (rootFree_reqMono (F (F (H gn))) sx)
lemma sD:T eU INP_ALL 12 ia:=B 63 (G (G (I ge))) sy sB
lemma sE:T eU INP_ALL 12 []:=B iC (H (G (I ge))) sC sD
lemma nL:X eU INP_ALL 12:=subRefuteFrom_of_rootFree sE
lemma vU:X 66537906045 INP_ALL 12:=U _ (I (F (H gn))) (Y 4063 nL)
lemma vV:X 33814218719 INP_ALL 11:=U _ (G (I (H gn))) (Y 3067 lV)
lemma vW:X gG INP_ALL 11:=U _ (H (I (H gn))) (Y 3581 mn)
lemma s6:T eV ah 10 []:=N (F (I (H gn))) (E ng (E nf J)) (by decide +kernel)
lemma sF:X gV af 6:=U _ (I (I (H gn))) (Z (I (F (G gf))) ig)
lemma s4:T eV af 10 fm:=N (G (G (F gn))) (E sF (E m5 J)) (by decide +kernel)
lemma sG:X iY ak 6:=U _ (H (G (F gn))) (Z (I (F (G gf))) ig)
lemma sH:X hI ak 8:=U _ (F (G (F gn))) (Z (G (I (G gj))) lp)
lemma sZ:T eV ak 10 ie:=N (I (G (F gn))) (E sG (E sH J)) (by decide +kernel)
lemma sI:X kA ae 6:=U _ (G (H (F gn))) (Z (F (G (G gi))) kX)
lemma sJ:X hI ae 8:=U _ (H (H (F gn))) (Z (G (I (G gj))) lp)
lemma sX:T eV ae 10 g4:=N (F (H (F gn))) (E sI (E sJ J)) (by decide +kernel)
lemma sK:X im ad 6:=U _ (I (H (F gn))) (Z (I (F (G gf))) ig)
lemma sV:T eV ad 10 gN:=N (G (F (F gn))) (E sK J) (by decide +kernel)
lemma sL:X i1 ao 6:=U _ (H (F (F gn))) (Z (F (F (F gn))) nn)
lemma sT:T eV ao 10 fz:=N (I (F (F gn))) (E sL J) (by decide +kernel)
lemma sM:X 54774414528 aj 8:=U _ (G (I (F gn))) (Z (F (I (G gj))) l9)
lemma sR:T eV aj 10 fg:=N (H (I (F gn))) (E sM (E l9 J)) (by decide +kernel)
lemma lw:X 37581109440 INP_ALL 5:=U _ (F (I (F gn))) (Y 2292 jN)
lemma lx:X i1 INP_ALL 5:=U _ (I (I (F gn))) (Y 2282 kM)
lemma sP:T eV ag 10 fc:=N (G (G (I gn))) (E (Y 3967 lw) (E (Y 3967 j3) (E (Y 3967 jr) (E (Y 3967 i2) (E (Y 3967 lx) (E (Y 3967 j2) (E (Y 3967 i9) (E (Y 3967 k5) (E mk J))))))))) (by decide +kernel)
lemma sN:T eV ai 10 e6:=N (H (G (I gn))) (E (Y 3583 lw) (E (Y 3583 j3) (E (Y 3583 jr) (E (Y 3583 i2) (E (Y 3583 lx) (E (Y 3583 j2) (E (Y 3583 i9) (E (Y 3583 k5) (E nF J))))))))) (by decide +kernel)
lemma sO:T eV INP_ALL 10 fh:=N (F (G (I gn))) (E lw (E j3 (E jr (E i2 (E lx (E j2 (E i9 (E k5 J)))))))) (by decide +kernel)
lemma sQ:T eV INP_ALL 10 e6:=B f0 (H (H (F gh))) sN (rootFree_reqMono (I (G (I gn))) sO)
lemma sS:T eV INP_ALL 10 fc:=B fK (I (H (F gh))) sP (rootFree_reqMono (G (H (I gn))) sQ)
lemma sU:T eV INP_ALL 10 fg:=B iC (H (G (I ge))) sR (rootFree_reqMono (H (H (I gn))) sS)
lemma sW:T eV INP_ALL 10 fz:=B gH (H (H (F gl))) sT (rootFree_reqMono (F (H (I gn))) sU)
lemma sY:T eV INP_ALL 10 gN:=B ft (G (F (F gh))) sV (rootFree_reqMono (I (H (I gn))) sW)
lemma s3:T eV INP_ALL 10 g4:=B 63 (G (G (I ge))) sX sY
lemma s5:T eV INP_ALL 10 ie:=B gA (I (H (F gl))) sZ s3
lemma s7:T eV INP_ALL 10 fm:=B fN (F (I (F ge))) s4 s5
lemma s8:T eV INP_ALL 10 []:=B f4 (F (G (I ge))) s6 s7
lemma nM:X eV INP_ALL 10:=subRefuteFrom_of_rootFree s8
lemma vX:X 67628691328 INP_ALL 10:=U _ (G (F (I gn))) (Y 3823 nM)
lemma vY:X 65514495869 INP_ALL 10:=U _ (H (F (I gn))) (Y 3999 mr)
lemma nN:X g2 INP_ALL 8:=U _ (F (F (I gn))) (Y 1529 mm)
lemma nO:X g3 INP_ALL 8:=U _ (I (F (I gn))) (Y 1530 nN)
abbrev fL:List St:=(Rq eK ic eG INP_ALL fF eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79659659659659659659659659659238e38e38a28a28a2861 14).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vT:(Rq eK ic eG INP_ALL fF eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79659659659659659659659659659238e38e38a28a28a2861 14).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
abbrev k8:List St:=(fL.take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tc:(fL.take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tb:(k8.take 12).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ta:((k8.drop 12).take 12).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s9:(k8.drop 24).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vS:(fL.take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 (fL.take 1) tc (all_first k8 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 12 tb (all_next k8 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 12 12 ta s9)))
abbrev k9:List St:=((fL.drop 1).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg:((fL.drop 1).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tf:(k9.take 10).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma te:((k9.drop 10).take 14).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma td:(k9.drop 24).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vR:((fL.drop 1).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 1).take 1) tg (all_first k9 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 tf (all_next k9 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 14 te td)))
abbrev ms:List St:=((fL.drop 2).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tj:((fL.drop 2).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ti:(ms.take 20).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma th:(ms.drop 20).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vQ:((fL.drop 2).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 2).take 1) tj (all_first ms (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 20 ti th))
abbrev la:List St:=((fL.drop 3).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tp:((fL.drop 3).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tn:(la.take 10).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tm:((la.drop 10).take 8).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tk:(la.drop 18).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vO:((fL.drop 3).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 3).take 1) tp (all_first la (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 tn (all_next la (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 8 tm tk)))
abbrev mt:List St:=((fL.drop 4).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ts:((fL.drop 4).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tr:(mt.take 9).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tq:(mt.drop 9).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vN:((fL.drop 4).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 4).take 1) ts (all_first mt (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 9 tr tq))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vM:((fL.drop 5).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vL:((fL.drop 6).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev mu:List St:=((fL.drop 8).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tw:((fL.drop 8).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tv:(mu.take 15).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tu:(mu.drop 15).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vK:((fL.drop 8).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 8).take 1) tw (all_first mu (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 15 tv tu))
abbrev lc:List St:=((fL.drop 9).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tA:((fL.drop 9).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz:(lc.take 7).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ty:((lc.drop 7).take 9).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tx:(lc.drop 16).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vJ:((fL.drop 9).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 9).take 1) tA (all_first lc (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 7 tz (all_next lc (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 7 9 ty tx)))
abbrev mv:List St:=((fL.drop 10).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tD:((fL.drop 10).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tC:(mv.take 29).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tB:(mv.drop 29).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vI:((fL.drop 10).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 10).take 1) tD (all_first mv (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 29 tC tB))
abbrev j6:List St:=((fL.drop 11).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tI:((fL.drop 11).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tH:(j6.take 10).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tG:((j6.drop 10).take 8).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tF:((j6.drop 18).take 4).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tE:(j6.drop 22).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vH:((fL.drop 11).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 11).take 1) tI (all_first j6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 tH (all_next j6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 8 tG (all_next j6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 18 4 tF tE))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vG:((fL.drop 12).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vF:((fL.drop 13).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vE:((fL.drop 14).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vD:((fL.drop 15).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev mw:List St:=((fL.drop 16).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tL:((fL.drop 16).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tK:(mw.take 18).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tJ:(mw.drop 18).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vC:((fL.drop 16).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 16).take 1) tL (all_first mw (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 18 tK tJ))
abbrev jt:List St:=((fL.drop 17).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tR:((fL.drop 17).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tQ:(jt.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tP:((jt.drop 11).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:((jt.drop 12).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tN:((jt.drop 13).take 10).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tM:(jt.drop 23).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vB:((fL.drop 17).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 17).take 1) tR (all_first jt (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 tQ (all_next jt (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 1 tP (all_next jt (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 12 1 tO (all_next jt (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 13 10 tN tM)))))
abbrev i5:List St:=((fL.drop 18).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tZ:((fL.drop 18).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tY:(i5.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tX:((i5.drop 11).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tW:((i5.drop 12).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tV:((i5.drop 14).take 9).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tU:((i5.drop 23).take 6).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tT:((i5.drop 29).take 6).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tS:(i5.drop 35).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vA:((fL.drop 18).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 18).take 1) tZ (all_first i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 tY (all_next i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 1 tX (all_next i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 12 2 tW (all_next i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 14 9 tV (all_next i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 23 6 tU (all_next i5 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 29 6 tT tS)))))))
abbrev j7:List St:=((fL.drop 19).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t6:((fL.drop 19).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t5:(j7.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t4:((j7.drop 11).take 6).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t1:((j7.drop 17).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t0:(j7.drop 18).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vz:((fL.drop 19).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 19).take 1) t6 (all_first j7 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 t5 (all_next j7 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 6 t4 (all_next j7 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 17 1 t1 t0))))
abbrev ld:List St:=((fL.drop 20).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ua:((fL.drop 20).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t9:(ld.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t8:((ld.drop 11).take 6).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t7:(ld.drop 17).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vy:((fL.drop 20).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 20).take 1) ua (all_first ld (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 t9 (all_next ld (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 6 t8 t7)))
abbrev le:List St:=((fL.drop 21).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ue:((fL.drop 21).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ud:(le.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uc:((le.drop 11).take 9).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub:(le.drop 20).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vx:((fL.drop 21).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 21).take 1) ue (all_first le (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 ud (all_next le (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 9 uc ub)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vw:((fL.drop 22).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vv:((fL.drop 24).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev i6:List St:=((fL.drop 25).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma um:((fL.drop 25).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ul:(i6.take 5).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uk:((i6.drop 5).take 5).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uj:((i6.drop 10).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ui:((i6.drop 12).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uh:((i6.drop 13).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ug:((i6.drop 14).take 6).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uf:(i6.drop 20).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vu:((fL.drop 25).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 25).take 1) um (all_first i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 5 ul (all_next i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 5 5 uk (all_next i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 10 2 uj (all_next i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 12 1 ui (all_next i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 13 1 uh (all_next i6 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 14 6 ug uf)))))))
abbrev j8:List St:=((fL.drop 26).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ur:((fL.drop 26).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uq:(j8.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma up:((j8.drop 11).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uo:((j8.drop 14).take 12).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un:(j8.drop 26).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vt:((fL.drop 26).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 26).take 1) ur (all_first j8 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 uq (all_next j8 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 3 up (all_next j8 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 14 12 uo un))))
abbrev j9:List St:=((fL.drop 27).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ux:((fL.drop 27).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uw:(j9.take 7).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uv:((j9.drop 7).take 7).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uu:((j9.drop 14).take 5).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ut:(j9.drop 19).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vs:((fL.drop 27).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 27).take 1) ux (all_first j9 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 7 uw (all_next j9 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 7 7 uv (all_next j9 (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 14 5 uu ut))))
abbrev jh:List St:=((fL.drop 28).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uK:((fL.drop 28).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
abbrev mx:List St:=(jh.take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uA:(jh.take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uz:(mx.take 16).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uy:(mx.drop 16).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:(jh.take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 9 (jh.take 1) uA (all_first mx (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11) 16 uz uy))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uI:((jh.drop 1).take 7).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uH:((jh.drop 8).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uG:((jh.drop 11).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
abbrev my:List St:=((jh.drop 13).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uD:((jh.drop 13).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uC:(my.take 16).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uB:(my.drop 16).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:((jh.drop 13).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 9 ((jh.drop 13).take 1) uD (all_first my (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11) 16 uC uB))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uE:(jh.drop 14).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vr:((fL.drop 28).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 28).take 1) uK (all_first jh (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 1 uJ (all_next jh (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 1 7 uI (all_next jh (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 8 3 uH (all_next jh (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 2 uG (all_next jh (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 13 1 uF uE))))))
abbrev mz:List St:=((fL.drop 29).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uN:((fL.drop 29).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uM:(mz.take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uL:(mz.drop 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vq:((fL.drop 29).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 29).take 1) uN (all_first mz (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 11 uM uL))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vp:((fL.drop 30).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev mA:List St:=((fL.drop 33).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uR:((fL.drop 33).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uQ:(mA.take 4).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uO:(mA.drop 4).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vo:((fL.drop 33).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 33).take 1) uR (all_first mA (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 4 uQ uO))
abbrev ka:List St:=((fL.drop 34).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uW:((fL.drop 34).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uV:(ka.take 4).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uU:((ka.drop 4).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uT:((ka.drop 7).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uS:(ka.drop 10).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vn:((fL.drop 34).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 34).take 1) uW (all_first ka (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 4 uV (all_next ka (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 4 3 uU (all_next ka (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 7 3 uT uS))))
abbrev lf:List St:=((fL.drop 35).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u0:((fL.drop 35).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uZ:(lf.take 17).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uY:((lf.drop 17).take 11).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uX:(lf.drop 28).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vm:((fL.drop 35).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 35).take 1) u0 (all_first lf (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 17 uZ (all_next lf (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 17 11 uY uX)))
abbrev mB:List St:=((fL.drop 36).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u4:((fL.drop 36).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u3:(mB.take 22).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u2:(mB.drop 22).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vl:((fL.drop 36).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 36).take 1) u4 (all_first mB (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 22 u3 u2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk:((fL.drop 37).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj:((fL.drop 38).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi:((fL.drop 39).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh:((fL.drop 40).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg:((fL.drop 41).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf:((fL.drop 42).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve:((fL.drop 43).take 3).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd:((fL.drop 46).take 5).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc:((fL.drop 51).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb:((fL.drop 53).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev mC:List St:=((fL.drop 55).take 1).flatMap (kidsL eK eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u7:((fL.drop 55).take 1).all (fun s=>!isGoalW ic s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u6:(mC.take 21).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u5:(mC.drop 21).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma va:((fL.drop 55).take 1).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 ((fL.drop 55).take 1) u7 (all_first mC (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) 21 u6 u5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u9:((fL.drop 56).take 2).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u8:(fL.drop 58).all (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev wY:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ju:(((((((chkTr (unpackSw kD) 42530402343 g3 INP_ALL eE)&&(chkTr (unpackSw 0x48d5504ce5d259150f) kI iV INP_ALL ce))&&(chkTr (unpackSw gK) 49073544000 kI INP_ALL eF))&&(chkTr (unpackSw 0x1832852012441c22c662172369f6e266076430f495) 39728599077 iQ INP_ALL bC))&&((((chkTr (unpackSw 0x6216df6606a276472330f3cf7a28611892490030c3495555) 41439879168 gZ INP_ALL a6)&&(chkTr (unpackSw 0x2612201e22a32e419f8608206db69a5555140c30823cf38e) 23997186048 g5 INP_ALL aZ))&&(chkTr (unpackSw 0x7c37818c58028868444d55d765b75d1c92cb34f451) 22554083349 gV INP_ALL bH))&&(chkTr (unpackSw 0x78784a7c94d51e165b34f0438cb5d72e375d4511458a159528971b40f103) 22554084672 gS INP_ALL a5)))&&((((checkNodeS eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79659659659659659659659659659238e38e38a28a28a2861 14 eG)&&true)&&true)&&true))&&(((true&&true)&&true)&&true))=true:=by decide +kernel
lemma vZ:X 42530402343 INP_ALL 8:=U _ (G (G ju)) (Y 2550 nO)
lemma nP:X kI INP_ALL 8:=U _ (H (G ju)) (Y 2810 jZ)
lemma v0:X 49073544000 INP_ALL 8:=U _ (F (G ju)) (Y 2806 nP)
lemma v2:X 39728599077 INP_ALL 5:=U _ (I (G ju)) (Y 2390 jn)
lemma v3:X 41439879168 INP_ALL 5:=U _ (G (H ju)) (Y 2292 jN)
lemma v4:X 23997186048 INP_ALL 5:=U _ (H (H ju)) (Y 1818 iU)
lemma v5:X 22554083349 INP_ALL 5:=U _ (F (H ju)) (Y 2281 jW)
lemma v6:X 22554084672 INP_ALL 5:=U _ (I (H ju)) (Y 2282 kM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wX:T eK INP_ALL 14 fF:=N (G (F ju)) (E vU (E nL (E m7 (E vV (E lV (E vW (E mn (E nx (E nJ (E mr (E nM (E vX (E vY (E nI (E nN (E mm (E ln (E nv (E nt (E vZ (E nO (E lT (E v0 (E nK (E nP (E m1 (E nE (E lS (E lU (E jL (E kW (E jZ (E kd (E lR (E jl (E kZ (E jM (E jK (E kV (E kU (E jo (E v2 (E lw (E v3 (E jf (E kn (E km (E j4 (E jp (E jr (E v4 (E mq (E lx (E kl (E iU (E i9 (E v5 (E jk (E jX (E v6 (E j5 (E jq (E nu J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11 (Rq eK ic eG INP_ALL fF eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79659659659659659659659659659238e38e38a28a28a2861 14) vT (all_first fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 1 vS (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 1 1 vR (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 2 1 vQ (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 3 1 vO (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 4 1 vN (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 5 1 vM (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 6 2 vL (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 8 1 vK (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 9 1 vJ (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 10 1 vI (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 11 1 vH (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 12 1 vG (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 13 1 vF (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 14 1 vE (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 15 1 vD (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 16 1 vC (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 17 1 vB (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 18 1 vA (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 19 1 vz (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 20 1 vy (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 21 1 vx (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 22 2 vw (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 24 1 vv (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 25 1 vu (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 26 1 vt (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 27 1 vs (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 28 1 vr (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 29 1 vq (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 30 3 vp (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 33 1 vo (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 34 1 vn (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 35 1 vm (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 36 1 vl (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 37 1 vk (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 38 1 vj (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 39 1 vi (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 40 1 vh (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 41 1 vg (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 42 1 vf (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 43 3 ve (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 46 5 vd (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 51 2 vc (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 53 2 vb (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 55 1 va (all_next fL (Fn eK ic hH eP 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 13) 56 2 u9 u8))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wZ:X 68719476735 INP_ALL 14:=coverTop (masks:=wY) (by decide +kernel) (E v7 (E v8 (E v9 (E wc (E wd (E we (E wf (E wg (E wh (E wi (E wj (E wk (E wl (E wm (E wn (E wo (E wp (E wq (E wr (E wt (E wu (E wv (E ww (E wx (E wy (E wz (E wB (E wC (E wD (E wE (E wF (E wG (E wH (E wI (E wJ (E wK (E wL (E wM (E wN (E wO (E wP (E wQ (E wR (E wS (E wT (E wU (E wV (E wW (E wX J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all wZ

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3468820813 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (3468820813 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125283__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125283__k15_aux

open PEqualNP.Outside.V_meta_125283__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125283__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3468820813 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
