import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114325__k12_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def ins {N : ℕ} (p : Fin (N + 1)) (b : Bool) (y : Fin N → Bool) : Fin (N + 1) → Bool :=
  fun i => if h : (i : ℕ) < p then y ⟨i, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
    else if h2 : (i : ℕ) = p then b else y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

def initR (N : ℕ) (p : Fin (N + 1)) (b : Bool) : List Stat :=
  List.ofFn fun i : Fin (N + 1) =>
    if (i : ℕ) < p then Sum.inr (i : ℕ) else if (i : ℕ) = p then Sum.inl b else Sum.inr ((i : ℕ) - 1)

theorem initR_getD (N : ℕ) (p : Fin (N + 1)) (b : Bool) (i : ℕ) (hlt : i < N + 1) :
    (initR N p b).getD i (Sum.inl false) =
      if i < p then Sum.inr i else if i = p then Sum.inl b else Sum.inr (i - 1) := by
  rw [initR, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]; rfl

theorem inv_initR (N : ℕ) (p : Fin (N + 1)) (b : Bool) (y : Fin N → Bool) :
    Inv N (List.ofFn y) (List.ofFn (ins p b y)) (initR N p b, []) := by
  refine ⟨by simp [initR], ?_⟩
  intro i
  by_cases hlt : i < N + 1
  · have hp := p.isLt
    have e2 : (List.ofFn (ins p b y)).getD i false = ins p b y ⟨i, hlt⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]; rfl
    show statValid (N + 0) ((initR N p b).getD i (Sum.inl false)) ∧
      statVal (wiresFrom [] (List.ofFn y)) ((initR N p b).getD i (Sum.inl false)) = _
    rw [initR_getD N p b i hlt, e2]
    have ew : wiresFrom [] (List.ofFn y) = List.ofFn y := rfl
    rw [ew]
    by_cases h1 : i < (p : ℕ)
    · have hiN : i < N := by omega
      simp [h1, ins, statValid, statVal, List.getD_eq_getElem?_getD, hiN]
    · by_cases h2 : i = (p : ℕ)
      · simp [h2, ins, statValid, statVal]
      · have hiN : i - 1 < N := by omega
        simp [h1, h2, ins, statValid, statVal, List.getD_eq_getElem?_getD, hiN]
        try omega
  · rw [List.getD_eq_default _ _ (by simp [initR]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

def eff (g : Gate) : List ℕ := match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

theorem simplify_none (op : GateOp) (m : ℕ) (ins : List Stat) (c : Bool)
    (hc : Sum.inl c ∈ (match op with | GateOp.not => ins.take 1 | _ => ins)) :
    (simplify op m ins).1 = none := by
  cases op <;> simp only [simplify]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpOr]
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot]
    · cases a <;> simp_all [simpNot]

theorem elim_len_lt (n p : ℕ) (b : Bool) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    p < acc.1.length → acc.1.getD p (Sum.inl false) = Sum.inl b →
    (∃ g ∈ gs, p ∈ eff g) → (elim n gs acc).2.length < acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ h; simp at h
  | cons g gs ih =>
    intro acc hp hb hex
    rw [elim_cons]
    have hp' : p < (elimStep n acc g).1.length := by simp [elimStep]; omega
    have hb' : (elimStep n acc g).1.getD p (Sum.inl false) = Sum.inl b := by
      simp only [elimStep]; rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hb
    by_cases hg : p ∈ eff g
    · have hmem : Sum.inl b ∈ (match g.op with
          | GateOp.not => (g.inputs.map fun i => acc.1.getD i (Sum.inl false)).take 1
          | _ => g.inputs.map fun i => acc.1.getD i (Sum.inl false)) := by
        unfold eff at hg
        rw [← hb]
        cases ho : g.op <;> simp only [ho] at hg ⊢ <;>
          first
          | exact List.mem_map_of_mem hg
          | (rw [← List.map_take]; exact List.mem_map_of_mem hg)
          | (rw [List.map_take]; exact List.mem_map_of_mem hg)
          | (rw [← List.take_map]; exact List.mem_map_of_mem hg)
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none :=
        simplify_none _ _ _ b hmem
      have h1 := elim_len n gs (elimStep n acc g)
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        simp only [elimStep, List.length_append, hnone, Option.toList_none, List.length_nil,
          Nat.add_zero]
      simp only [List.length_cons]; omega
    · obtain ⟨g', hg', hpg'⟩ := hex
      have hg'' : g' ∈ gs := by
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hpg' hg
        · exact h
      have h1 := ih (elimStep n acc g) hp' hb' ⟨g', hg'', hpg'⟩
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [List.length_cons]; omega

theorem eval_congr (g : Gate) (w w' : List Bool)
    (h : ∀ a ∈ eff g, w.getD a false = w'.getD a false) :
    g.op.eval (g.inputs.map fun i => w.getD i false)
      = g.op.eval (g.inputs.map fun i => w'.getD i false) := by
  cases ho : g.op
  case not =>
    cases hin : g.inputs with
    | nil => rfl
    | cons a l =>
      have := h a (by simp [eff, ho, hin])
      simp only [GateOp.eval, List.map_cons, List.headD_cons, this]
  all_goals
    congr 1
    apply List.map_congr_left
    intro a ha
    exact h a (by simp [eff, ho, ha])

theorem noread_agree (p : ℕ) (gs : List Gate) (hnr : ∀ g ∈ gs, p ∉ eff g) :
    ∀ w w' : List Bool, w.length = w'.length → p < w.length →
      (∀ i, i ≠ p → w.getD i false = w'.getD i false) →
      ∀ i, i ≠ p → (wiresFrom gs w).getD i false = (wiresFrom gs w').getD i false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hl hp h
    have hv : g.op.eval (g.inputs.map fun i => w.getD i false)
        = g.op.eval (g.inputs.map fun i => w'.getD i false) :=
      eval_congr g w w' (fun a ha => h a (fun e => hnr g List.mem_cons_self (e ▸ ha)))
    have e1 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    have e2 : wiresFrom (g :: gs) w'
        = wiresFrom gs (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)]) := rfl
    rw [e1, e2, hv]
    apply ih (fun g' hg' => hnr g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl])
      (by simp; omega)
    intro i hi
    by_cases hil : i = w.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      exact h i hi

theorem restrict_le (N : ℕ) (f : BFn (N + 1)) (p : Fin (N + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (N + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ y y' : Fin N → Bool, f (ins p b y) ≠ f (ins p b y'))
    (h : HasCircuitSize (N + 1) f (s + 1)) :
    HasCircuitSize N (fun y => f (ins p b y)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hpN := p.isLt
  have hsz' : C.gates.length ≤ s + 1 := hsz
  have hevw : ∀ x : Fin (N + 1) → Bool,
      (wiresFrom C.gates (List.ofFn x)).getD C.output false = f x := fun x => hev x
  set acc := elim N C.gates (initR N p b, []) with hacc
  have hinv : ∀ y : Fin N → Bool,
      Inv N (List.ofFn y) (wiresFrom C.gates (List.ofFn (ins p b y))) acc :=
    fun y => inv_elim N _ (by simp) C.gates _ _ ok (inv_initR N p b y)
  have hcl : CleanL N acc.2 := by
    apply elim_clean N C.gates (initR N p b, []) ok
    · intro i
      by_cases hlt : i < N + 1
      · have hp := p.isLt
        rw [initR_getD N p b i hlt]
        show statValid (N + 0) _
        split_ifs <;> simp [statValid] <;> omega
      · rw [List.getD_eq_default _ _ (by simp [initR]; omega)]; trivial
    · intro q g hq; simp at hq
  have hpl : (p : ℕ) < (initR N p b).length := by simp [initR]; omega
  have hpb : (initR N p b).getD p (Sum.inl false) = Sum.inl b := by
    rw [initR_getD N p b p p.isLt]; simp
  have hlen : acc.2.length ≤ s := by
    by_cases hread : ∃ g ∈ C.gates, (p : ℕ) ∈ eff g
    · have := elim_len_lt N p b C.gates (initR N p b, []) hpl hpb hread
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · exfalso
      push Not at hread
      by_cases hout : C.output = (p : ℕ)
      · obtain ⟨y, y', hne⟩ := hnc
        apply hne
        rw [← hevw, ← hevw, hout, getD_wiresFrom _ _ _ (by simp; omega),
          getD_wiresFrom _ _ _ (by simp; omega)]
        have e : ∀ z : Fin N → Bool, (List.ofFn (ins p b z)).getD p false = b := by
          intro z
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hpN, dite_true,
            Option.getD_some]
          simp [ins]
        rw [e, e]
      · obtain ⟨x, hx⟩ := hdep
        apply hx
        rw [← hevw, ← hevw]
        apply noread_agree p C.gates hread _ _ (by simp) (by simp; omega) _ _ hout
        intro i hi
        by_cases hlt : i < N + 1
        · have hne : (⟨i, hlt⟩ : Fin (N + 1)) ≠ p := fun e => hi (by rw [← e])
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true,
            Option.getD_some]
          exact Function.update_of_ne hne _ _
        · rw [List.getD_eq_default _ _ (by simp; omega),
            List.getD_eq_default _ _ (by simp; omega)]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    rw [← hevw, ← hevw, ← e1, ← e2]; rfl
  | inr j =>
    refine ⟨⟨acc.2, j⟩, ?_, hlen, ?_⟩
    · intro g hg
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
      rcases hcl q g hq with ⟨hop, _, _, hin⟩ | ⟨hop, _, _, _, _, hin⟩
      · exact ⟨by simp [hop], by simp [hin]⟩
      · exact ⟨by rcases hop with h | h <;> simp [h], by simp [hin]⟩
    · intro y
      have e1 := ((hinv y).2 C.output).2
      rw [hst] at e1
      exact e1.trans (hevw _)

theorem size_mono {n : ℕ} {f : BFn n} {t s : ℕ} (h : HasCircuitSize n f t) (hts : t ≤ s) :
    HasCircuitSize n f s := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hts, h3⟩

namespace R

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def sval (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def sValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, (sValid w.length s)) :
    (sValid (w.length + (simplify op w.length ins).1.toList.length) ((simplify op w.length ins).2)) ∧
    (sval (wiresFrom (simplify op w.length ins).1.toList w) ((simplify op w.length ins).2))
      = op.eval (ins.map (sval w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, sValid, sval, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, sValid, sval, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, sValid, sval, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, sValid, sval, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, sValid, sval, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, sValid, sval, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, sValid, sval, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, sValid, sval, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem svalid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, (sValid m s) → (sValid m' s)
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem sval_append (w t : List Bool) : ∀ s : Stat, (sValid w.length s) →
    (sval (w ++ t) s) = (sval w s)
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (sValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) ∧
    (sval (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false))) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (sval w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show (sValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false))) ∧
      (sval (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false))) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨svalid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, sval_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat)) ++ [(Sum.inl b : Stat)]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, sValid, sval, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (sval (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (sValid (n + acc.2.length) (acc.1.getD C.output (Sum.inl false))) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      sval (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

end R

theorem subst_le (M N : ℕ) (f : BFn M) (S : List Stat) (φ : (Fin N → Bool) → (Fin M → Bool)) (s : ℕ)
    (hS : ∀ y : Fin N → Bool, Inv N (List.ofFn y) (List.ofFn (φ y)) (S, []))
    (hSv : ∀ i, statValid N (S.getD i (Sum.inl false)))
    (hnc : ∃ y y' : Fin N → Bool, f (φ y) ≠ f (φ y'))
    (h : HasCircuitSize M f s) : HasCircuitSize N (fun y => f (φ y)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hevw : ∀ x : Fin M → Bool,
      (wiresFrom C.gates (List.ofFn x)).getD C.output false = f x := fun x => hev x
  set acc := elim N C.gates (S, []) with hacc
  have hinv : ∀ y : Fin N → Bool, Inv N (List.ofFn y) (wiresFrom C.gates (List.ofFn (φ y))) acc :=
    fun y => inv_elim N _ (by simp) C.gates _ _ ok (hS y)
  have hcl : CleanL N acc.2 :=
    elim_clean N C.gates (S, []) ok (fun i => hSv i) (by intro q g hq; simp at hq)
  have hlen : acc.2.length ≤ s := by
    have := elim_len N C.gates (S, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    rw [← hevw, ← hevw, ← e1, ← e2]; rfl
  | inr j =>
    refine ⟨⟨acc.2, j⟩, ?_, hlen, ?_⟩
    · intro g hg
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
      rcases hcl q g hq with ⟨hop, _, _, hin⟩ | ⟨hop, _, _, _, _, hin⟩
      · exact ⟨by simp [hop], by simp [hin]⟩
      · exact ⟨by rcases hop with h | h <;> simp [h], by simp [hin]⟩
    · intro y
      have e1 := ((hinv y).2 C.output).2
      rw [hst] at e1
      exact e1.trans (hevw _)

theorem relabel (N : ℕ) (f : BFn (N + 1)) (σ : Fin (N + 1) → Fin (N + 1)) (s : ℕ)
    (hnc : ∃ x x' : Fin (N + 1) → Bool, f (x ∘ σ) ≠ f (x' ∘ σ))
    (h : HasCircuitSize (N + 1) f s) : HasCircuitSize (N + 1) (fun x => f (x ∘ σ)) s := by
  refine subst_le (N + 1) (N + 1) f (List.ofFn fun i => Sum.inr ((σ i : Fin (N + 1)) : ℕ))
    (fun x => x ∘ σ) s ?_ ?_ hnc h
  · intro y
    refine ⟨by simp, ?_⟩
    intro i
    by_cases hlt : i < N + 1
    · have e1 : (List.ofFn fun i => (Sum.inr ((σ i : Fin (N + 1)) : ℕ) : Stat)).getD i (Sum.inl false)
          = Sum.inr ((σ ⟨i, hlt⟩ : Fin (N + 1)) : ℕ) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]; rfl
      have e2 : (List.ofFn (y ∘ σ)).getD i false = y (σ ⟨i, hlt⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]; rfl
      rw [e1, e2]
      have hs := (σ ⟨i, hlt⟩).isLt
      refine ⟨by show (σ ⟨i, hlt⟩ : ℕ) < N + 1 + 0; omega, ?_⟩
      show (List.ofFn y).getD (σ ⟨i, hlt⟩ : ℕ) false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hs]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  · intro i
    by_cases hlt : i < N + 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]
      exact (σ ⟨i, hlt⟩).isLt
    · rw [List.getD_eq_default _ _ (by simp; omega)]; trivial

def mv {N : ℕ} (p : Fin (N + 1)) : Fin (N + 1) → Fin (N + 1) :=
  fun i => if (i : ℕ) < p then i else if (i : ℕ) = p then Fin.last N
    else ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

theorem snoc_mv {N : ℕ} (p : Fin (N + 1)) (b : Bool) (y : Fin N → Bool) :
    (Fin.snoc y b : Fin (N + 1) → Bool) ∘ mv p = ins p b y := by
  funext i
  have hp := p.isLt
  have hi := i.isLt
  simp only [Function.comp, mv, ins]
  by_cases h1 : (i : ℕ) < p
  · rw [if_pos h1, dif_pos h1]
    have h1' : (i : ℕ) < N := by omega
    simp [Fin.snoc, h1']
    try rfl
  · rw [if_neg h1, dif_neg h1]
    by_cases h2 : (i : ℕ) = p
    · rw [if_pos h2, dif_pos h2]
      simp [Fin.snoc]
    · rw [if_neg h2, dif_neg h2]
      have h3 : (i : ℕ) - 1 < N := by omega
      simp [Fin.snoc, h3]
      try rfl

theorem e2_at (N : ℕ) (f : BFn (N + 1)) (p : Fin (N + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (N + 1) → Bool,
      f (Function.update x (Fin.last N) (!x (Fin.last N)) ∘ mv p) ≠ f (x ∘ mv p))
    (hnc : ∀ b : Bool, ∃ y y' : Fin N → Bool, f (ins p b y) ≠ f (ins p b y'))
    (h : HasCircuitSize (N + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧ HasCircuitSize N (fun y => f (ins p b y)) s' := by
  have hnc' : ∃ x x' : Fin (N + 1) → Bool, f (x ∘ mv p) ≠ f (x' ∘ mv p) := by
    obtain ⟨y, y', hne⟩ := hnc true
    exact ⟨Fin.snoc y true, Fin.snoc y' true, by rw [snoc_mv, snoc_mv]; exact hne⟩
  have hg := relabel N f (mv p) s hnc' h
  obtain ⟨b, s', hs, h'⟩ := R.gate_elim_two N (fun x => f (x ∘ mv p)) s hdep
    (fun b => by
      obtain ⟨y, y', hne⟩ := hnc b
      exact ⟨y, y', by rw [snoc_mv, snoc_mv]; exact hne⟩) hg
  refine ⟨b, s', hs, ?_⟩
  have e : (fun y : Fin N → Bool => (fun x => f (x ∘ mv p)) (Fin.snoc y b))
      = fun y => f (ins p b y) := by
    funext y; simp only [snoc_mv]
  rw [e] at h'
  exact h'

theorem restrict_any (N : ℕ) (f : BFn (N + 1)) (p : Fin (N + 1)) (b : Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin N → Bool, f (ins p b y) ≠ f (ins p b y'))
    (h : HasCircuitSize (N + 1) f s) : HasCircuitSize N (fun y => f (ins p b y)) s := by
  refine subst_le (N + 1) N f (initR N p b) (ins p b) s (inv_initR N p b) ?_ hnc h
  intro i
  by_cases hlt : i < N + 1
  · have hp := p.isLt
    rw [initR_getD N p b i hlt]
    split_ifs <;> simp [statValid] <;> omega
  · rw [List.getD_eq_default _ _ (by simp [initR]; omega)]; trivial

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def eraseN : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, a => bif Nat.beq x a then xs else x :: eraseN xs a

theorem eraseN_eq : ∀ (l : List Nat) (a : Nat), eraseN l a = l.erase a
  | [], _ => rfl
  | x :: xs, a => by
      rw [eraseN, List.erase_cons, eraseN_eq xs a]
      by_cases h : x = a
      · subst h; simp
      · have h1 : Nat.beq x a = false := by
          cases hb : Nat.beq x a
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h
        simp [h1, h]

def nextF (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := eraseN ws a
    (Nat.ble 1 slack &&
      ((f (tagU ws a false false) (a :: ra) || (Nat.ble 2 slack && f (tagU ws a false true) (a :: a :: ra))) ||
       (let w := Nat.xor a m
        f (tagU ws a true false) (w :: ra) || (Nat.ble 2 slack && f (tagU ws a true true) (w :: a :: ra))))) ||
    ra.any fun b =>
      Nat.ble a b && (let r := eraseN ra b
        (let w := Nat.lor a b
         f (tagB ws a b false false false) (w :: r) || (Nat.ble 1 slack && (f (tagB ws a b false true false) (w :: a :: r) || f (tagB ws a b false false true) (w :: b :: r))) ||
           (Nat.ble 2 slack && f (tagB ws a b false true true) (w :: a :: b :: r))) ||
        (let w := Nat.land a b
         f (tagB ws a b true false false) (w :: r) || (Nat.ble 1 slack && (f (tagB ws a b true true false) (w :: a :: r) || f (tagB ws a b true false true) (w :: b :: r))) ||
           (Nat.ble 2 slack && f (tagB ws a b true true true) (w :: a :: b :: r))))

theorem ble_eq_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    simp [this]
  · simp [Nat.le_of_ble_eq_true h]

theorem nextF_eq (m slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) :
    nextF m slack ws f = next m slack ws f := by
  simp only [nextF, next, eraseN_eq, ble_eq_dec, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_eq_true, ite_false, ite_true, ge_iff_le]
  rfl

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

def keyL (x : List ℕ) : ℕ := x.foldl (fun a e => Nat.lor (Nat.shiftLeft a 64) e) 1

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def tmemK : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → List ℕ → Bool
  | .nil, _, _ => false
  | .node (c, k, _) l r, e, x => (Nat.beq e c && leqL x k) || (if Nat.blt e c then tmemK l e x else tmemK r e x)

def tmem (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (x : List ℕ) : Bool := tmemK T (keyL x) x

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

def tallB (p : List ℕ → List (ℕ × ℕ) → Bool) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) → Bool
  | .nil => true
  | .node (_, k, h) l r => tallB p l && p k h && tallB p r

theorem tallB_memK (p : List ℕ → List (ℕ × ℕ) → Bool) :
    ∀ (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (e : ℕ) (x : List ℕ),
    tallB p T = true → tmemK T e x = true → ∃ h, p x h = true
  | .nil, _, _, _, hm => by simp [tmemK] at hm
  | .node (c, k, h) l r, e, x, ha, hm => by
      simp only [tallB, Bool.and_eq_true] at ha
      simp only [tmemK, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with he | hm
      · exact ⟨h, by rw [leqL_eq x k he.2]; exact ha.1.2⟩
      · split at hm
        · exact tallB_memK p l e x ha.1.1 hm
        · exact tallB_memK p r e x ha.2 hm

theorem allB_nd {p : List ℕ → List (ℕ × ℕ) → Bool} {l r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))}
    {c : ℕ} {k : List ℕ} {h : List (ℕ × ℕ)}
    (hl : tallB p l = true) (hk : p k h = true) (hr : tallB p r = true) :
    tallB p (BinaryTree.node (c, k, h) l r) = true := by
  simp only [tallB, hl, hk, hr, Bool.and_self]

theorem cover_allB {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)))
    (hT : tallB p T = true) : ∀ x, tmem T x = true → ∃ h, p x h = true :=
  fun x hx => tallB_memK p T _ x hT hx

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by simpa [Nat.blt_eq] using h

def spr (n v : ℕ) : List ℕ → ℕ
  | [] => 0
  | g :: gs => (v + spr n v gs * 2 ^ n) * 2 ^ g

def sbit (n : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | g :: gs, p => if p < g then none else if p - g < n then some (p - g) else sbit n gs (p - g - n)

theorem spr_mul (n v : ℕ) : ∀ gs : List ℕ, spr n v gs = v * spr n 1 gs
  | [] => by simp [spr]
  | g :: gs => by
      simp only [spr, spr_mul n v gs]
      rw [← Nat.mul_assoc v, Nat.mul_add, Nat.mul_one, Nat.mul_assoc v]

theorem testBit_lt_false {v n q : ℕ} (hv : v < 2 ^ n) (hq : n ≤ q) : v.testBit q = false :=
  Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hq))

theorem spr_bit {n v : ℕ} (hv : v < 2 ^ n) : ∀ (gs : List ℕ) (p : ℕ),
    (spr n v gs).testBit p = (match sbit n gs p with | some i => v.testBit i | none => false)
  | [], p => by simp [spr, sbit]
  | g :: gs, p => by
      have e1 : (v + spr n v gs * 2 ^ n) * 2 ^ g = (spr n v gs <<< n ||| v) <<< g := by
        rw [Nat.shiftLeft_eq _ g, ← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq, Nat.add_comm]
      simp only [spr, sbit, e1, Nat.testBit_shiftLeft, Nat.testBit_or]
      by_cases h1 : p < g
      · simp [h1]
      · by_cases h2 : p - g < n
        · have : ¬ (p - g ≥ n) := by omega
          simp [h1, h2, this]; intro _; omega
        · have h3 : p - g ≥ n := by omega
          rw [spr_bit hv gs (p - g - n)]
          simp [h1, h2, h3, testBit_lt_false hv h3]; intro _; omega

def xw (A B M w : ℕ) : ℕ := Nat.xor (Nat.mul (Nat.land w M) A) (Nat.mul (Nat.land w M) B)

def accP (A B M : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (xw A B M w) (accP A B M t)

theorem accP_of (A B M p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → (xw A B M w).testBit p = true →
    (accP A B M ws).testBit p = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hx => by
      have e : accP A B M (u :: t) = xw A B M u ||| accP A B M t := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; exact hx
      · right; exact accP_of A B M p t w hw' hx

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  match pD with
  | (A, B) :: (R, M) :: _ :: _ => Nat.beq (Nat.land R (accP A B M ws)) R
  | _ => true

def pairOK (n y : ℕ) : Option ℕ → Option ℕ → Bool
  | some i, some j => Nat.blt i n && Nat.blt j n && (y.testBit i != y.testBit j)
  | _, _ => false

def prsD (m y : ℕ) (pD : List (ℕ × ℕ)) : Bool :=
  match pD with
  | (A, B) :: (R, M) :: (n, K) :: G =>
    Nat.beq M m && Nat.beq m (2 ^ n - 1) && Nat.beq A (spr n 1 (G.map Prod.fst)) &&
      Nat.beq B (spr n 1 (G.map Prod.snd)) && Nat.blt R (2 ^ K) &&
      (List.range K).all (fun p => !R.testBit p || pairOK n y (sbit n (G.map Prod.fst) p) (sbit n (G.map Prod.snd) p))
  | _ => true

theorem dist_sound {m y : ℕ} {pD : List (ℕ × ℕ)} (hp : prsD m y pD = true) {ws : List ℕ}
    (hrb : ∀ i j, m.testBit i = m.testBit j → (∀ w ∈ ws, w.testBit i = w.testBit j) →
      y.testBit i = y.testBit j) : distOK pD ws = true := by
  match pD, hp with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | (A, B) :: (R, M) :: (n, K) :: G, hp =>
    simp only [prsD, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨⟨⟨⟨⟨hM, hm⟩, hA⟩, hB⟩, hRK⟩, hall⟩ := hp
    have hM' : M = m := Nat.eq_of_beq_eq_true hM
    have hm' : m = 2 ^ n - 1 := Nat.eq_of_beq_eq_true hm
    have hA' : A = spr n 1 (G.map Prod.fst) := Nat.eq_of_beq_eq_true hA
    have hB' : B = spr n 1 (G.map Prod.snd) := Nat.eq_of_beq_eq_true hB
    have hRK' : R < 2 ^ K := blt_lt hRK
    show Nat.beq (Nat.land R (accP A B M ws)) R = true
    apply land_of
    intro p hpR
    have hpK : p < K := by
      by_contra hc
      rw [testBit_lt_false hRK' (by omega)] at hpR
      exact absurd hpR (by decide)
    have hq := hall p (List.mem_range.2 hpK)
    rw [hpR] at hq
    simp only [Bool.not_true, Bool.false_or] at hq
    revert hq
    cases hsa : sbit n (G.map Prod.fst) p with
    | none => simp [pairOK]
    | some i =>
      cases hsb : sbit n (G.map Prod.snd) p with
      | none => simp [pairOK]
      | some j =>
        intro hq
        simp only [pairOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
        obtain ⟨⟨hi, hj⟩, hy⟩ := hq
        have hi' : i < n := blt_lt hi
        have hj' : j < n := blt_lt hj
        have hmi : m.testBit i = true := by rw [hm', Nat.testBit_two_pow_sub_one]; simp [hi']
        have hmj : m.testBit j = true := by rw [hm', Nat.testBit_two_pow_sub_one]; simp [hj']
        by_contra hc
        apply hy
        apply hrb i j (by rw [hmi, hmj])
        intro w hw
        by_contra hne
        apply hc
        apply accP_of A B M p ws w hw
        have hv : w &&& M < 2 ^ n := by
          rw [hM', hm']; exact Nat.and_lt_two_pow w (by have := Nat.two_pow_pos n; omega)
        have e1 : (w &&& M) * A = spr n (w &&& M) (G.map Prod.fst) := by rw [hA', spr_mul n (w &&& M)]
        have e2 : (w &&& M) * B = spr n (w &&& M) (G.map Prod.snd) := by rw [hB', spr_mul n (w &&& M)]
        have bi : (w &&& M).testBit i = w.testBit i := by rw [Nat.testBit_and, hM', hmi, Bool.and_true]
        have bj : (w &&& M).testBit j = w.testBit j := by rw [Nat.testBit_and, hM', hmj, Bool.and_true]
        show (Nat.xor (Nat.mul (Nat.land w M) A) (Nat.mul (Nat.land w M) B)).testBit p = true
        have x1 : Nat.mul (Nat.land w M) A = (w &&& M) * A := rfl
        have x2 : Nat.mul (Nat.land w M) B = (w &&& M) * B := rfl
        have x3 : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
        rw [x3, x1, x2, Nat.testBit_xor, e1, e2, spr_bit hv, spr_bit hv, hsa, hsb]
        simp only [bi, bj]
        cases h1 : w.testBit i <;> cases h2 : w.testBit j <;> simp_all

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  prsD m y pD &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · exact dist_sound hp.1 (fun i j hm hw => run_bits h i j hm hw)
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

def hfind (G : List (List ℕ)) (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => tmem T (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → tmem T (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def accN (y q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then Nat.lor (Nat.xor y (Nat.land y w)) (accN y q t) else accN y q t

def badM (y q : ℕ) (ws : List ℕ) : ℕ := Nat.xor y (Nat.land y (accM q ws))

def pbM (y : ℕ) (ws : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | qp :: t => Nat.lor (badM y qp.1 ws) (pbM y ws t)

def mono1OK (m y : ℕ) (pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  ws.length != t || !(Nat.beq (Nat.land y m) y && pM.all (fun qp => Nat.testBit m qp.1)) ||
  pM.all fun qp => Nat.beq (badM y qp.1 ws) 0 ||
    Nat.beq (Nat.land (pbM y ws pM) (accN y qp.1 ws)) (pbM y ws pM)

def Bad (ws : List ℕ) (q p : ℕ) : Prop := ∀ w ∈ ws, w.testBit p = true → w.testBit q = true

theorem tight_nobad {m y s : ℕ} {ws : List ℕ} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    {q p : ℕ} (hq : y.testBit q = false) (hp : y.testBit p = true) (hb : Bad ws q p) : False := by
  have := bits_le h hl p q (fun a ha => by
    cases h1 : a.testBit p
    · exact Bool.false_le _
    · rw [hb a ha h1])
  rw [hp, hq] at this
  exact absurd this (by decide)

theorem bad_succ {a b c q p : ℕ} {r : List ℕ} {conj ka kb : Bool}
    (hc : c = if conj then a &&& b else a ||| b) (hb : Bad (a :: b :: r) q p) :
    Bad (c :: kept ka a (kept kb b r)) q p := by
  intro w hw hwp
  have ha := hb a (by simp)
  have hb' := hb b (by simp)
  rcases List.mem_cons.1 hw with rfl | hw
  · subst hc
    cases conj <;> simp only [Bool.false_eq_true, ite_false, ite_true, ↓reduceIte, Nat.testBit_and,
      Nat.testBit_or, Bool.or_eq_true, Bool.and_eq_true] at hwp ⊢
    · rcases hwp with h1 | h1
      · exact Or.inl (ha h1)
      · exact Or.inr (hb' h1)
    · exact ⟨ha hwp.1, hb' hwp.2⟩
  · rcases (mem_kept _ _ _ _).1 hw with ⟨_, rfl⟩ | hw
    · exact ha hwp
    rcases (mem_kept _ _ _ _).1 hw with ⟨_, rfl⟩ | hw
    · exact hb' hwp
    · exact hb w (by simp [hw]) hwp

theorem slack1 {m y : ℕ} {qs : List ℕ} (hm : ∀ i, y.testBit i = true → m.testBit i = true)
    (hmq : ∀ q ∈ qs, m.testBit q = true) (hyq : ∀ q ∈ qs, y.testBit q = false) {s : ℕ}
    {ws : List ℕ} (h : NatRun m y s ws) (hl : ws.length = s) {q p q' p' : ℕ} (hq : q ∈ qs)
    (hp : y.testBit p = true) (hb : Bad ws q p) (hq' : q' ∈ qs) (hp' : y.testBit p' = true)
    (hb' : Bad ws q' p') : ∃ w ∈ ws, w.testBit q' = true ∧ w.testBit p = false := by
  induction h using Run.fold with
  | done => simp at hl
  | perm hpm _ ih =>
    obtain ⟨w, hw, h1⟩ := ih (hpm.length_eq.trans hl) (fun w hw => hb w (hpm.mem_iff.1 hw))
      (fun w hw => hb' w (hpm.mem_iff.1 hw))
    exact ⟨w, hpm.mem_iff.1 hw, h1⟩
  | @one s a r neg save h ih =>
    have hh := run_len h
    cases save
    · simp only [kept, Bool.false_eq_true, ite_false, ↓reduceIte] at h hh
      simp only [List.length_cons] at hl hh
      have ht : ((if neg = true then a ^^^ m else a) :: r).length = s + 1 := by simp; omega
      cases neg
      · simp only [Bool.false_eq_true, ite_false, ↓reduceIte] at h ht
        exact (tight_nobad h ht (hyq q hq) hp hb).elim
      · simp only [ite_true, ↓reduceIte] at h ht
        have key : ∀ q0 p0, q0 ∈ qs → y.testBit p0 = true → Bad (a :: r) q0 p0 →
            a.testBit q0 = true ∧ a.testBit p0 = false := by
          intro q0 p0 hq0 hp0 hb0
          by_contra hne
          apply tight_nobad h ht (hyq q0 hq0) hp0
          intro w hw hwp
          rcases List.mem_cons.1 hw with rfl | hw
          · rw [Nat.testBit_xor, hm p0 hp0] at hwp
            rw [Nat.testBit_xor, hmq q0 hq0]
            cases h1 : a.testBit q0 <;> cases h2 : a.testBit p0 <;> simp_all
          · exact hb0 w (by simp [hw]) hwp
        exact ⟨a, by simp, (key q' p' hq' hp' hb').1, (key q p hq hp hb).2⟩
    · simp [kept] at hh hl; omega
  | @two s a b r conj ka kb h ih =>
    have hh := run_len h
    have hbs := bad_succ (ka := ka) (kb := kb) (conj := conj) rfl hb
    have hbs' := bad_succ (ka := ka) (kb := kb) (conj := conj) rfl hb'
    cases ka <;> cases kb
    · simp only [kept, Bool.false_eq_true, ite_false, ↓reduceIte] at h hh hbs hbs' ih
      simp only [List.length_cons] at hl hh
      obtain ⟨w, hw, h1, h2⟩ := ih (by simp; omega) hbs hbs'
      rcases List.mem_cons.1 hw with rfl | hw
      · cases conj <;> simp only [Bool.false_eq_true, ite_false, ite_true, ↓reduceIte,
          Nat.testBit_and, Nat.testBit_or, Bool.or_eq_true, Bool.and_eq_true,
          Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h1 h2
        · rcases h1 with h1 | h1
          · exact ⟨a, by simp, h1, h2.1⟩
          · exact ⟨b, by simp, h1, h2.2⟩
        · rcases h2 with h2 | h2
          · exact ⟨a, by simp, h1.1, h2⟩
          · exact ⟨b, by simp, h1.2, h2⟩
      · exact ⟨w, by simp [hw], h1, h2⟩
    · simp only [kept, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] at h hh hbs
      simp only [List.length_cons] at hl hh
      exact (tight_nobad h (by simp; omega) (hyq q hq) hp hbs).elim
    · simp only [kept, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] at h hh hbs
      simp only [List.length_cons] at hl hh
      exact (tight_nobad h (by simp; omega) (hyq q hq) hp hbs).elim
    · simp [kept] at hh hl; omega

theorem accN_of (y q i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit q = true →
    y.testBit i = true → w.testBit i = false → (accN y q ws).testBit i = true
  | [], w, hw, _, _, _ => by simp at hw
  | u :: t, w, hw, hq, hy, hi => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accN y q (w :: t) = (y ^^^ (y &&& w)) ||| accN y q t := by simp [accN, hq]
        rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hy, hi]; rfl
      · have ih := accN_of y q i t w hw' hq hy hi
        cases hu : Nat.testBit u q
        · have e : accN y q (u :: t) = accN y q t := by simp [accN, hu]
          rw [e, ih]
        · have e : accN y q (u :: t) = (y ^^^ (y &&& u)) ||| accN y q t := by simp [accN, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]

theorem bad_of_badM {y q i : ℕ} {ws : List ℕ} (h : (badM y q ws).testBit i = true) :
    y.testBit i = true ∧ Bad ws q i := by
  have e : badM y q ws = y ^^^ (y &&& accM q ws) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_and] at h
  cases hy : y.testBit i <;> simp only [hy] at h
  · simp at h
  refine ⟨rfl, fun w hw hwi => ?_⟩
  by_contra hq
  simp only [Bool.not_eq_true] at hq
  have := accM_of q i ws w hw hwi hq
  simp [this] at h

theorem pbM_of {y i : ℕ} {ws : List ℕ} : ∀ (pM : List (ℕ × ℕ)), (pbM y ws pM).testBit i = true →
    ∃ qp ∈ pM, (badM y qp.1 ws).testBit i = true
  | [], h => by simp [pbM] at h
  | qp :: t, h => by
      have e : pbM y ws (qp :: t) = badM y qp.1 ws ||| pbM y ws t := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨qp, by simp, h⟩
      · obtain ⟨x, hx, h2⟩ := pbM_of t h
        exact ⟨x, by simp [hx], h2⟩

theorem mono1OK_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : mono1OK m y pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hyq : ∀ q ∈ pM.map Prod.fst, y.testBit q = false := by
    intro q hq
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.1 hq
    have := hp.2 qp hqp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  unfold mono1OK
  rw [Bool.or_eq_true, Bool.or_eq_true]
  by_cases hl : ws.length = t
  swap
  · left; left; simpa using hl
  cases hgb : (Nat.beq (Nat.land y m) y && pM.all (fun qp => Nat.testBit m qp.1))
  · left; right; rfl
  have hg := hgb
  simp only [Bool.and_eq_true, List.all_eq_true] at hg
  have hm : ∀ i, y.testBit i = true → m.testBit i = true := fun i hi => land_sub hg.1 hi
  have hmq : ∀ q ∈ pM.map Prod.fst, m.testBit q = true := by
    intro q hq
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.1 hq
    exact hg.2 qp hqp
  have hall : (pM.all fun qp => Nat.beq (badM y qp.1 ws) 0 ||
      Nat.beq (Nat.land (pbM y ws pM) (accN y qp.1 ws)) (pbM y ws pM)) = true := by
    rw [List.all_eq_true]
    intro qp hqp
    have hqm : qp.1 ∈ pM.map Prod.fst := List.mem_map.2 ⟨qp, hqp, rfl⟩
    by_cases hz : badM y qp.1 ws = 0
    · simp [hz]
    have hex : ∃ p', (badM y qp.1 ws).testBit p' = true := by
      by_contra hne
      push Not at hne
      exact hz (Nat.eq_of_testBit_eq (fun i => by simpa using hne i))
    obtain ⟨p', hp'⟩ := hex
    obtain ⟨hyp', hb'⟩ := bad_of_badM hp'
    rw [Bool.or_eq_true]; right
    apply land_of
    intro i hi
    obtain ⟨qp0, hqp0, hbi⟩ := pbM_of pM hi
    obtain ⟨hyi, hbi'⟩ := bad_of_badM hbi
    obtain ⟨w, hw, h1, h2⟩ := slack1 hm hmq hyq h hl (List.mem_map.2 ⟨qp0, hqp0, rfl⟩) hyi hbi'
      hqm hyp' hb'
    exact accN_of y qp.1 i ws w hw h1 hyi h2
  right; exact hall

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(nextF m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !tmem T (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)))
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, tmem T x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → tmem T (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : tmem T (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : tmem T ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !tmem T (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, mono1OK_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [nextF_eq, hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || tmem T (cap :: isort zs) || G.any (fun pi => tmem T (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, tmem T x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => tmem T (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, tmem T x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr

def F7 : BFn 7 := (fun x : Fin 7 → Bool => (340282366920567241794373327251862192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def F_1_0 : BFn 6 := fun y => F7 (ins (0 : Fin 7) false y)
def F_1_1 : BFn 6 := fun y => F7 (ins (0 : Fin 7) true y)
def F_2 : BFn 5 := fun y => F_1_0 (ins (0 : Fin 6) true y)
def F_3 : BFn 5 := fun y => F_1_1 (ins (0 : Fin 6) true y)

namespace L2

noncomputable def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,28,30]
noncomputable def M_ : ℕ := 134217727
noncomputable def Y_ : ℕ := 134180992
noncomputable def XS_ : List ℕ := [9787050,86402252,104364272,130055936,134184960]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000000000200000000000008000000,0x80000000000004000000000000200000000000010000000000000800000000000040000000000002000000000000100000000000008000000000000400000000000020000000000001000000000000080000000000004000000000000200000000000010000000000000800000000000040000000000002000000000000100000000000008000000000000400000000000020000000000001000000000000080000000000004000000),(0x200000000000018000000000000e00000000000078000000000003e000000000001f800000000000fe000000000003f800000000002fe00000000001bf80000000000efe00000000007bf00000000001efa00000000007bd80000000001eee00000000047b700000000011eb8000000000479c00000000011fe0000000000473080000000011a84000000000458200000000010f100000000004f480000000001594000000000064600000000,0x7ffffff),(0x1b,0x57c),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a),(0x1b,0x1a)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,134180992),(1,134180992),(2,134180992),(3,134180992),(4,134180992),(5,134180992),(6,134180992),(8,134180992),(9,134180992),(10,134180992),(11,134180992),(15,134180992)]

noncomputable def G_ : List (List ℕ) := [[0,1,8,9,4,5,11,12,2,3,10,6,7,13,14,15,16,22,23,19,20,25,17,18,24,21,26]]

noncomputable def D_ : ℕ := 0xfffffffffffff3fffff87ffffeefffff99ffffeabffffc47ffff00ffffdfdffffbebfffe7e7fffcf8ffff9e1ffff333fffcfaffff8ffffff1e1fffe303fffc007fff6eefffedd5fffdb33fffb557fff600fffe9d9fffc383fff8007ffedddfffcf9ffff93fffff2667ffe4c8fffc981fff9223fff2007ffe0c0fffc101fff8003ffebd7fffd6fffffad55fff5a23ffeb007ffd4a8fffa141fff4203ffe8007ffc488fff8801fff0203ffe0007ffbbfffff5fffffebd7fffd4fffffa955fff50a1ffe8113ffd0007ff9bfffff0fffffe1c3fffc3057ff840cfff020bffe03ffffc0787ff80ccfff0155ffe0157ffc019fff800ffff0001ffdfffbffbf807ff78f0ffead55ffc0003ff3ffe7fe7ff0ffcff99ff9fc03ff3e7e7fe78f0ffcc999ff80003febffd7fd7ff0ffaff55ff5fc03febc787fd56aaff8fff1ff1fe23fe3f807fc78f0ff776effe1ffc3fc3fc07f87f00ff0f1e1fe1e003fc00007f77feefeeff99fddfeabfbbfc47f77f00feeedddfdddaabfbb2667f756aafee0001fd9ffb3fb3f807f57f00fe0fe01fbffffff7f7effefaf5ffdf0001fbbff77f57faafe87f00fcfff9ff99fffff33fe67e67fc0fccff11f99fe03f33f867e67f00fccf999f99e303f33c007e676ccfcced11f999333f332007e65688fcc0001f91fe23f23f807e27f00fc0ff81f81fe03f03f807d9ff33fb0fe01f55feabeabfd07d57f88faaff01f55fc2beabf807d57eaafaaf141f55e003eabb557d57688faaad55f555803ea80007d47f88fa8fe01f45fc03e83fd07d07f80fa0fe01f21fc43e3ff87fc77f0ef8cff19f19fc33e33f807c57f8af8afe15f15fc03e23fc47c47f80f88fe11f11fc03e23e447c47880f880001f09fc13e0bf817c07ffff80ff11f01fe03e03f88fc07f0ff80fe19f01fc2be03f82fc07f03f80fe01f01f803e03e007c07800f80ec01f00ec03e000007bf7efef7efdf5efdf3f3dfbc787bf76eef7ec999efd5aabdf80007be7efcf7cf1e1ef5fbebdebc787bd76aaf7aad55eddfbbbdbab557a67eccf4ced99dffffffbffcfff7fedffeff53ffdfe0003bf7efef7ba977ef5ffffdebe7d7bd7c7877aa955ef50001de9e7d3bc3cf876fa95feddffffdbbb777b7726676ea955edd0001dabffffb576aaf6ae9d5ed55ebfdaaa7ffb554aaf6aa850ed54089daa0003b336e67622944e80fe01d01e4039ffe7ff3e7fffe7cf9f9cf9f3e39f3e7873e7ccce7cf801cf9e3d39f3c7873e74ece7cc999cf952a39f000073c7cf8e78f1e1ce9e3d39d3c787387cf0e70f1e1ce190039c00007367cece5cd9b9ca8a153933e667267800e4cc999c9800037ffdffebffeffd7affffaf5fbeb5ebe7c6bd78f0d7aedd5af5daab5eb2646bd56aad7aa141af400035e3f7c6bc78f0d70fde1ae1e3c35c2b006b57eead6aad55a91fb231fffffe3ff8ffc7ff1e18fe03ff1fc00063e78fcc7cf1e18f5e3eb1ebc7863c7cf8c78f1e18f112231e000063af8f5c74f1e98e7e3cf1cbc796387fffc70fdf58e1f3f31c3e7863879f5c70f1ff8e1e3d71c3c7a63878f3c70f1e18e1e3831c3c6063878a0c70f1018e1e0031c387063870c0c70e1418e183031c300063850a0c70a0018e102031c14786382850c7001e18e00003183c7062878f0c50f1a18a1a3431414286280000c40f181881e0031030606200000c00f0017ff9ffefbfbf7de7ffffbcfcf9f79f9332f3c387de78000bcccf9971f9c3edffb7fdb77fffb6eeddd6dddbaadbbb665b776aab6eec016ddd3b2dbba665b770e0b6ec9996dd5abadbab555b750a0b6e00016d9dbb2db3b665b576eab6aed556d55aaad999335b076e0b4eed9d69d9b3ad33b665a676c0b4ced11699d332d338605a664ccb4cac016980002cbbb5759576aab2aed11655d282cab8505956400b2aad556540002c23b445807600acdcb9b4fffffe9ff27fd3fe4cca7f01ff4fe00029f327e53764eea6ce9d94d9d3329b326653650a0a6c00014bb937693f267d267fffa4cff99499f3f2933b7752676cca4ce999499b7769333e7d2664ffa4cc99949993229332605266488a4cc901499900293306652660c4a4cc18149982029330005264488a4c88014990202931266526244ca4c4199498811293020652600cca4c0001491932291326652264c4a44c889489831291306052220cca44408948800029032605206400a40c18148000028cf219d1074a0a0cc99941992328332065046488a08c80141112228200005007fffa00c99940192028032005006000a00880140080028000004b576ea96aed552d583025aab554b50000940ed81255daaa4aab5543fe0ff870f1e10e1c3c21c307843070e0860c1810c1428218000042664cc84cc199099830212326442460c0848891109000021130624207fff840f1e1081c30210326642064c0840c181081800210204042020408400001041c2820232444006400800c10100180020000003ff9fff7ff0000bfffffd7fefffaff9bff5ff0000b986f316ccd99a7f89ff4d512aa92224451c3c7823818f03fffffe7ff5ffcffc3ff9ff80003df0ebe77e1cfcebffff9d7d7af3afad5475e1c3cebc0001d757ae38ffffe71f1e3ce3d7af9c787ff38f0e1e71e1828e3c2061c7800038c0e18701fc00cbab5719756aa32aad5461c1838bfc0ff96a815528f021e50bfffca154aa942870f285020a50a000093326612604cc20cc99841912308302061060000204c99840800108002000ff83ff18f061e2fffffc5feb7f8bfd6aa17f01fe2fe00005eab7d0bd56aa16eaddc2dd5aa8556b2a89dd6bb13aad7425f5abc4bab570957fff12afdf4255dbb84abb5509557af12aadfe2555aec4aab5789556ae12aad542555aa04aab44095560012aa95025552804aaa4409552aa12aa15425542804aa840095448812a880025502004a8b5509512aa12a0d5425418284a80550950000128ad50244488842ab55085568a10a8d142141828428000084568810889102100000402b0003fffff07fa1fe0ff13fc1fd4ff83f9bff07f0ffe0fe03fc1fc07803f80cc07f01540fe00001f007e03d00fa07700ee0e1e3c01c287803800f007000000dc03b817c02f82affff05552aa0aa03fc15402a82a8000050f1e00a0014013326602644cc04c4198098033013000002264cc044008808003000fc01f819ffff03301fe06600cc0cc00001878f003000600555aa80aaa5501550aa02aa14005512a80a895501500aa02a000005152a00a2850014448802800000455aa808a8510110022020fffe041e3c0082b5501054a0020a14004102000800500100000011002201ffffc03c38780780ff00f001e01e0000033266006000c00aad540140028023fff80464cc008ad5401152200222440044400008810001010200200440040000005000a006000c003fff8007fcc000fdf4001f3f0003c7800076ee000c998001900000306000056aa000a14000142000022440004480000880000102000020000002f5f00053fe000a554001428000204400037fe0001ffc000387800060a0000818000041400007f80000f0000019800002a800002a8000033000001e00000200000038000006000000a00000100000018000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 27 i)) 134217727
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 10) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 1023)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 10 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (s : ℕ) (h : List (ℕ × ℕ)) (r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := BinaryTree.node (sk s, up (sk s), h) l r
noncomputable def rh : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | r + 1, n => (Nat.land n 255, Nat.land (Nat.shiftRight n 8) 1) :: rh r (Nat.shiftRight n 9)
noncomputable def dh : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _ => []
  | c + 1, n => rh (Nat.land n 63) (Nat.shiftRight n 6) ::
      dh c (Nat.shiftRight n (Nat.add 6 (Nat.mul 9 (Nat.land n 63))))
noncomputable def bldh : ℕ → ℕ → List (ℕ × List (ℕ × ℕ)) → BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ))
  | 0, _, l => (BinaryTree.nil, l)
  | _ + 1, 0, l => (BinaryTree.nil, l)
  | d + 1, n + 1, l => match bldh d (Nat.div n 2) l with
    | (L, (c, h) :: r) => match bldh d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BinaryTree.node (c, up c, h) L R, r2)
    | (L, []) => (L, [])
noncomputable def bqh (n s hs : ℕ) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bldh 12 n (List.zip (dk n s 1 0) (dh n hs))).1
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bqh 32 0xb3852cd9988ecd9948ecd9808eb3971b332ace5d6c4cab3991ad32ace666b14b41ace34760cab38ddd750d06b39edb346106b39f5b345d06d614ace7d6cd1241ace498c10c41ace668a0cab3999fb3f906b39f62632ace7d778f641ace7d6cca541bd2eba9ccae9a9c8ed714b5852c19f48ed69dc8eb39cdb332ace7b6b4cab39f5ab32ace9650c9f41ace9652ccab3a61432580150 0) 0x2e1999b352c0150 [] (bqh 32 0x2b3981b35c906b3999b35c506b39f5b35b506b3aa27d32ace7d894cab39f5f532ace7d7accab39f5dc32aceab23ace9323b5852b39f48eb39dc8eb39d88eb39d08eb39cdb332ace7d6c4cab39f5ab32acead66d6c41ace7d6cd6b41ace7d6cd6a41ace7d6cd6941ace946cd6541ace646cd5b41ace666cd5a41ace666cd5041b3452b3999b353d06ebb4ea232bd2eba80cacfa888ee9a81b352c0150 0)) 0x2b3995b35c80150 [] (ns (bqh 32 0x2b39988eb3991b362506b39f48eb39ec8eb39adb362106b3999b361506b3a8c8eb3999b35f506b3aac8eb39f5b35ed06b3999b35dd06b3a848eb3a5e6632ace6689ccab3999f532ace66770cab3999d232acea323ace9223b3452b39988eb39948eb39908eb39808eb397c8eb39748eb3971b332ace666c0cab3999ac5d506b3999b35d106b3999b35cd06b3999b35c80150 0) 0x2b39f5b062c0150 [] (ns (bqh 32 0x2b3999b35d506b39f5b35b00350ace7b6cd8b41ace666cd8941ace7d6cd8841ace666cd7541ace7d6cd6c41ace666cd4f41b36666cd4b41ace7d6cd1241ace7d6cce741ace665d4cab39f56c34d06d69f5b327d06b36cd8b1cd06b36cd751a506b36cd6c16906666cd75329f5b35b02900942b3a3a7d32ace7d890cab3a8e1f32ace7d769b341ace9e23ace9923ace9123ace7b23ace7a23ace6e23ace6a23ace4f6cccab3999b162c0150 0x2b80c0418000000000000000000002040000000000000000000000000) 0xace376cd8b0680260 [(96,0),(128,0)] (bqh 32 0x2b38ddb36210ab38ddb361d0ab38ddb36190ab38ddb36110ab38ddb35e50ab3999b35d50ab39f5b35b10ab3a51b35910ab38de304303151ace376cd8b42ace376cd8a42ace376cd860bd46b38ddb362c2d51ace496cd8b0b146b3999b35d50ab39f5b35b02951ace377614b42ace9852c9f09546b38ddb36050ab38ddf533ace786cc9f08d46b39f5b327c2251ace37770ceb3985b352c2051ace666cd4b07946b38ddb362c1d51ace376cd8b07146b3999b35d50ab39f5b35b01b51ace4924ace3e24b2a376cd8b0680260 0x6004700980130020000000200c01200c01200c011801401809038100000000000000000300260040010060240e04401809038110060240e04)))) 0xace376cd890c40260 [(96,0)] (ns (ns (bqh 32 0xace6424ace6124ace4b6ccceb3999ae52d0ab38ddde50d0ab38de303ec4351ace376cd8b10946b38ddb327c3951ace376cd4b0dd46b38ddb362d0ab3999b352c3251ace8f8dcceb38de2c6cd0ab3a5e3733ace378b4ceb38ddf533ace37770ceb38ddc333ace9824ace9024ace7824ace6124ace4924ace4624ace3e24b2856b38dc92b38d092b38cc92b38c9b333ace376b58b42ace376cd8a0c40260 0x40180200030020120130024804c0098013002600400003002601c046004c03808c03808c00980130026004c009801) 0xb36666cd4b10c0260 [] (bqh 32 0x2b38ddb35b06251ace376cc9f18146b39f5b35b05a51ace3752c9f16146b39ca376cd0ab3a5e3733ace376cd4b42ace3752c7242ace376cc6515946b38ddb352c5551ace376cd4b42ace376cd0715146b38ddb352c5351ace376cd4b14546b38ddb35d45051ace376cd8342ace37770ceb3985b352c4e51ace378b1b342ace376cd8b13146b38ddb352c4a51ace376cd4b12546b3985b360d0ab3999b35d50ab39f5b35b10ab3999b353d0ab38de2d33ace6124ace37770ceb38ddc633acea224ace906cd4b10c0260 0xc009801000000000000000000)) 0xace376cc9f18c0260 [] (ns (bqh 32 0x2b38ddb352c9151ace376cd4b42ace7d6cd1d24146b3999b35d50ab39f5b35b08c51ace9824ace376cd4b42ace376ccbf22546b38ddb352c8851ace376cd8b21d46b3999b35d50ab39f5b35b10ab38dddc33ace6624ace616cd4b42ace946cd1d21146b3a3e376cd0ab38ddb362c8351ace496cd8b42ace666cd7542ace7d6cd6c1e946b3925b362c7351ace5b8dd4b42ace728dcceb38dd4b27c7251ace3452c9f1c146b3999b35d46951ace3752c9f19d46b396e376cd0ab3a5e3733ace376cc9f42ace3727c721940260 0x60040000000009009801000000000000000000000) 0xace376cd8b2480260 [(96,0),(128,0)] (ns (bqh 32 0xace6124ace37770ceb38ddc333ace9824ace7824ace6124ace4924ace4824ace3c24b2856b38ddb333ace376a8ceb38dd9d52d0ab38ddb35290ab38ddb35250ab3a6a3733ace377ecceb38ddf533ace37778ceb38dddc33ace3724ace346ccceb38dda250d0ab39f5b34750ab38ddfb3ec9651ace376cd4b25546b399092b38ddb362d0ab38ddb35d50ab38ddb356d0ab38cdb333ace376b54b2500260 0xe011c0200e01000000000000000000280200001807011801000000) 0xace377d54b2580260 [] (bqh 7 0xace376cd4326d46b38ddb352c9a51ace376cd4b26546b38ddb352c9851ace376cd4b25d46ebace9833ace378b54b2580260 0)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bqh 32 0x2b39e092b3939b333ace7d6b8ceb3ab5973ed0ab39f5b33e90ab39f5b33d90ab39f5b33d50ab39f5b33d10ab39f5b33cd0ad615ace7d6ccf2428ddb352cef42acdb3474ea42ace3752ce542ace376ccc142ace9824ace376ccceb36ccce2fd0ab38ddb32ec9f51ace376cd4b27946b399892b399092b398492b392492b38ddb333ace376c54b42ace376cd4642ace7d6cd1d27546b38ddb360d0ab38dddc33ace3724ace356cd4b26c0260 0x1c0200038040000000) 0xace7b6ccfb27c0260 [] (bqh 32 0x2b39dc92b39d892b39d092b39c1b333ace7d6c4ceb3ab59b4750ab39f492b39ddb34710ab39f5b34690ab39f5b34490ab38dd4b43d0ab38dd4b4390ab38ddf333ace9852d0c42ace376cd0842ace376cd0742ace376cd0642ace377d4ceb39e1b34150ab38ddb34050ab38de2833ace377ecfe42acea88dcceb38de2d33ace347ecceb39e092b38ddf533ace377b8ceb38ddc833aceaa24ace9024b5a7d6ccfb27c0260 0x2201000)) 0xace7d6cd1d27c0260 [] (ns (bqh 32 0xace3724acdff6ccceb38dda04d50ab38ddb34d10ab38ddee33ace3724acdfe6cd3242ace376cd3142ace376cd3042ace496cd2f42ace377d4ceb39e1b34b50ab3aac92b39f5b34b10ab39f5b34a50ab39f5b34a10ab38ddb349d0ab38ddb34990ab39f5b34950ab38ddf533ace7d24ace786cd2442ace9324ace7d6cd2342ace7d6cd1e42acea89f4ceb39f5f533ace7d7acceb39f5dc33aceab24ace9324b5a7d6cd1d27c0260 0xe01000000000000000000000000000000000) 0xace616cd3527c0260 [] (bqh 32 0xace978dcceb38de2d33ace347ecceb39e092b38dc92b38d1f533ace377acceb38d1de33ace37770ceb38ddc333ace9824ace7824ace6124ace4924ace4824ace3c24b5856ca15ace3724ace3624ace3524ace346ccceb38ddae33ace376a0ceb38d1a250d0ab38ddb35090ab39f5b35050ab38cdb333ace376b54042ace376cd3d42ace376cd3b42ace377713527c0260 0xe011c0201a011c0200000000050040000000000))) 0xacea88dd4327c0260 [] (ns (ns (bqh 32 0x2b38ddb133ace9824ace7d6c0ceb3925af33ace976b8ceb38ddad33ace376b0ceb38ddab33ace6124ace37680ceb38dd9f33ace9866d4b42ace377d4ceb38dc92b38d9b35290ab38ddf533ace7824ace376cd4942ace7d24ace7b24ace7824ace4924ace376ccceb38ddb05210ab38ddb351d0ab39f492b39ac92b3925b333ace376c54642ace376cd4542ace376cd4442baeb3a614327c0260 0x70080000000000000000000000000380400000001c0238040000) 0xace666c54b27c0260 [] (bqh 32 0x2b393492b393092b392c92b392892ca15ace4924ace4824ace4724ace4624ace4524ace4424ace4224ace4124ace3f24b2856b38f892b38f492b38f092b38ec92b38e892b38e492b38e092d715b5856ce15b2856c915b0456b315aba376ccceb38ddb233ace986c54b27c0260 0x7008000e011c0238040007008e010001c0238047008000000000e01007008e01000000000)) 0xace4e6cd4b27c0260 [] (ns (bqh 32 0xace8924ace8824ace8724ace8024b5a7d24ace7b24ace7a24ace7924ace7824ace7524ace6e24ace6d24ace6c24b5a6b24ace6a24ace6924ace6724b366624ace6424ace6324ace6224ace6124ace5e24ace5824ace5724ace5624b365524ace5424ace5324ace5224ace5024ace4f6cd4b27c0260 0x1c02380400001c0200000e01000000) 0xace906cd4b27c0260 [] (ns (bqh 32 0xacea224ace9824ace7824ace6124ace5324ace4924ace4624ace37770ceb38ddd433ace61748ceb38ddc733ace37714ceb39e092b398492b392492b391892b38ddc333ace376fcceb38ddbd33ace376e0ceb38ddb633ace376d4ceb38ddb433aceb124aceaa24acea224ace9e24ace9d24ace9924ace9824ace9624ba6956cd4b27c0260 0x1c0200000000000038040000000000000000000000000) 0xace377ad4b27c0260 [] (bqh 21 0xacea88dcceb3a4092b38de2d33ace3789cceb38de2533ace98858ceb38de1233bd2b3844ceb38ddf633aceaa24ace9824ace7824ace6924ace6124ace4924ace4624ace377d4ceb38ddef33ace377b8ceb38dded33ace787ad4b27c0260 0xe01000000000)))))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bqh 32 0xace6624ace6124ace496cd7542ace616cd7042ace7d6cd6c42ace7d6cd6842ace7d6cd6542ace496cd5b42ace9824ace6124ace536cd5942ace6624ace556cd4f42ace3c6cd4d42baeb3aa8cef4acea833baeb3a88cef4acea133baeb3a60cef415ba6b324ace98a5cceebacc92b3a5e9633bd2eba54ceb3aa092b3a5e7833acea124ace97984ceb3a5e5133ace9c24ace979254b27c0260 0x38040000007008000000001a01000000000000000000000007008e01) 0xace786cd7527c0260 [] (bqh 32 0xb5ab39f4cef615bd2b39d0cef415ba6b324ace789c8ceb39f67133acea28acceb3aa892b3a6092b39e1f333ace7d7a8ceb3a61e36cd0ab39e1b36a90ab39f5b36a50ab39e1b364d0af4acc92b3945b363d0ab39f5b36390ab39edb362d0ab3999b36250ab39f5b36210ab39f5b361d0ab3985dc33ace9824ace9024ace7824ace6424ace616cd8342ace986cd7d42ace4b6cd7642ace986cd7527c0260 0x460200000000000000000000000000000000000000e01000000)) 0xb66b39f5b327c0260 [] (ns (bqh 32 0xace376cd8b35946b3999b35d50ab39f5b35b0d351b76b38ddb342ace376cd9342ace4e24ace376cd4b42ace376ccfb33546b38ddb352ccc51ace376cd4b32d46b38ddd86ccbf51ace376cd8b2f946b38ddb352cb051ace376cd4b2b946b3999b352cad51ace376cd4b2ad46b38ddb352ca951ace376cd4b29546b38f092b38ddb352d0ab38ddb350ca451ace376cd4b28946b38ddb352ca151ace376cd4b28146ddace787d50aebace987cd0af4acea733bd2b3a34ceebb6492f4b6092e515b6ab39f5b327c0260 0) 0xace376cd4b3600260 [] (bqh 32 0x2b38ddd852d0c51ace376cd8141546b38de2c6cd0ab38ddb362d0351ace666cd7542ace666cd4b3f946b3a323733ace378a9b342ace4924ace3e24b2a376ccceb38dda862d0ab38ddb36210ab38ddf533ace7824ace376cd8142ace666cd7542ace7d6cd6c42ace7d6cd123ed46b38ddb362cf951ace7d6cd6c42ace37898ceb38ddde52cf651ace376cd8b3d546b38ddb362cf351ace7d6cd6c42ace7d6cd123c946b39f5b35b0ec51ace7d6cd6c39d46b38dddc33ace6124ace4b6cd4b3700260 0x300200000080049038089038089038080000000000010008000060050060080000000000))) 0xace496cd8b4300260 [(56,0),(72,0)] (ns (ns (bqh 32 0xace666cd7542ace7d6cd6c49146b3a3e376cd0ab38ddb362d2251ace376cd8b47946b3a327d33ace7d761b342ace7d6cd8142ace666cd7542ace7d6cd6c42ace7d6cd6747546b39f5b35b11951ace7d999b342ace4924ace3e24b2a376cd4b42ace376cd4046146b38ddb352d1751ace377cdb342ace377d4ceb3a6092b39e092b39a492b38ddb352d1551ace666cd4b44d46b39f492b39ac92d615ace376cd4b42ace7d6cd1d44946b38ddb352d1151ace7d999b34300260 0x9009801300200000000000038047008e01000000000000000000000000) 0xace376cd814900260 [] (bqh 32 0xace376ccceb38ddab5b10ab38ddb35a90ab38ddb35a50ab38ddf533ace377acceb39e092b38ddb359d0ab3999b35950ab3999b353d4b51ace376cd8152946b38ddb362d0ab38ddb36210ab38ddb36050ab38ddb35b14851ace7d6cd8851946ebace377610ab396e3733ace37761b342ace377d4ceb38ddb36050ab38ddb35b14351ace7b24ace376cd8b42ace376cd6c50146b38ddb362d3e51ace496cd8b42ace666cd7542ace7d6cd6c4dd46b38ddb36052d51ace4924ace376cd8b4900260 0xc0080000000018010003002800500481c0600001807011801)) 0xb5a376cd6c52c0260 [] (ns (bqh 32 0x2b38de2d33ace7824ace377d4ceb38ddeb33ace37770ceb38ddc333ace9824ace9024ace7b24ace7824ace6924ace6124ace4924ace4624ace376cd8142ace376cd8042ace9824ace376cd7b42ace376cd7a42ace666cd7542ace666cd6f42ace376cd6d42ace37894ceb38ddf533ace377acceb38dddc33ace9824ace7d24ace7824ace6b24ace6124ace496cd6c52c0260 0x7008000000000000000000000000000e01) 0xace978dd8152c0260 [] (ns (bqh 32 0x2b38ddda33acea224ace9824ace7824ace6e24ace6924ace6124ace5324ace4924ace37760ceb38ddd733b3e37758ceb3999d133ace3773db342ace5b6cdae42ace37761ad42ace37770ceb3985b36a10ab3999b369d0ab38ddd866d0ab39ec92b399092b392492b38f892ca8ddb333ace376c18b42ace666cd8942ace7d24ace7824ace376cd8842ace666cd8742ace376cd8252c0260 0x48040000240200048049008000000038040007008e011c0238040000000000) 0xace37885b352c0260 [] (bqh 21 0xb4eb3990ced315b3eb3984cef715bd2b324ace7d974cef415ba6b324ace9824ace7824ace6196cceb399a5a33ace5b944ced3ace4b33ace5b924ceb3abc92b3a323733aceaa24ace378a8ceb38de2433ace3788db352c0260 0x1801000000009008001801000000000)))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2f4ace9796d0ab3aa28c8dd0ad3ace378b50aebace378a90ab38de2a7d50ad3ace6133b4c56cface377710aebace9833baeb38dcceb38de1633ace377d4ceb38dddc7610aebace3733ace37771d742baed38ddd642b4eb3a88cef4acea033acea0a60ced3ace9033bd2b3a30ceb3a327833ba6d324baed124bd2cf24b9856e415b4856d115b36b324ace7424ace70999b352c0260 0x180100000000000001280803804000000000000000000000c009801) 0xace7d999b356c0260 [] (bqh 32 0xace667ecceb3999de33ace6674cceb3999b36cd0ab3999b36890ab3999b362d0ab3999b35d57551ace666cd755b946f715bac56e515b7456d915b4c56b3acc92b3ab492b3a5092b39f67d33ace7d9bcceb39f62633ace7d814ceb39f5fb33ace7d7b0ceb39f5de33ace7d6cdb342ace7d6cda242ace7d6cd9b42ace7d6cd8b42ace7d6cd6c5b146b39f5b35b16651ace666cd7542ace7d6cd6c5940260 0x38040000000000000000000000000000000000000000)) 0xace66815b35d40260 [] (ns (bqh 32 0x27d6cd1d27d0a376cd4b2590a376cd8b0c42951ace376cd8b06946376cd4b27c1300d82b3a61f3761b351bdab39f4ced3ace7b33bdeb324ace7d998ceb3999e56cd0ab3999b366d8b51bd2b3999b362546f4ace7d6cd8851b4eb3985b360d46ddace786cd8151bd856f415bac56e615b7456d315b4456b3acc92b3a9492b3a6892b3a5092b39f492b399a6633ace66964ceb399a2833ace6686db35d40260 0x880502803098040000004a027404000000000000000000000a808000001201000) 0x8ddb350c9f0a40360 [] (ns (bqh 32 0x2b38dd4b27c7251ace3752c9f42acd4b27c7a1c546b38ddb352c6b51acdb352c9f1a946b38ddb327c6551acdb352c9f16d46b36cd1d27c5a51ace376cd4b15946b38ddb352d0ab36cd4b1e85451ace37770ceb38ddd833ace616cd4b42ace9852c9f10d46b38dd4b27c3d51acdb352c9f0f146b392492b38ddb362d0ab38ddb33990ab38dd8b34d0ab36cd8b1e831518ddd86ccce376cd81338ddb35b14b428ddf5248dddc24a605678159845649158ddb352c9f0a40360 0x204000000000000000001020204c260248e470021d026130066004c008000000000000050040) 0xacdb352c9f1cc0360 [] (bqh 18 0x2b3761b333acdb3604ceb36cd6c52d0ab3815b33a50ab39c892b37cdb333acdb360cceb36cd7533ace9724acdf524acddc24b6456b36cc92b36a14b33acdb350cceb36cd0727d0ab36cd4b2587a51acdb352c9f1e40360 0x2040408081010202040000000000000))))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0x2b38ddf533ace786ccfb42ace7d6ccf242ace7d6ccec428ddb352ceb42ace3752cda42ace3752cd542ace9824ace7824ace6124ace4e24ace4b24ace4924ace3752cceb38dd4333ace7d474d342ace3752cd242ace3752cc442ace376ccbf42acdb352cb327d46b38ddb352c9d51ace376cd4b26d46b38dddc33ace376cd4b42ace376cd4342ace3752cd325946b38ddb362c9451ace376cd4b24146b38ddb352c8951ace666cd4b21146b36cd4b27c7e51acdb352c9f1ec0360 0x1120a241000000000000000240200000000006047408000000081309803000000408081) 0xace376cd0727c0360 [] (ns (bqh 32 0xace5324ace4e24ace4b24ace4924ace4624ace3e24ace3c24b6456d615b2c56ca15ace3724acdca6ccceb38ddb133ace376b4ceb38dda833ace37680ceb38dd9133acdb357d4b42ace376cd4a42ace376cd4942ace376cd4842ace7d6cd4642ace377d4ceb38dc92b38d1b350d0ab38ddb34ed0ab38ddb34d50ab38ddb34c90ab39f5b34910ad915ace7d6cd1d27c0360 0x1120803a1c0400e87010001a4100743808007023a04d261080001408281000000448201c41000000000) 0xace616cd4b27c0360 [] (bqh 18 0xacea88dcceb38de2d33ace7824ace377d4ceb38ddee33ace377acceb398492b38dddc33ace3770cceb38ddb833aceaa24acea224ace9824ace9024ace7b24ace7824ace6924ace646cd4b27c0360 0x224ea1224101120a2410000000112080022414482890401d0e02)))
noncomputable def U_5 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0xace377d4ceb39e092b38ddb36050ab3999b35d50ab39f492b38ddb35b10ab38ddb359d4b51ace37815b350d46b38ddb362d4051ace37815b34c946b38ddb362d2451ace7d815b342ace7d6cd6c47546b38ddb352d1551ace376cd4b44946b38ddb3604fb51ace376cd4b39d46b38de0533ace37760ceb38dd8133ace375b14b34d46b38ddb352d0ab38dd4b34ccd51ace376cd4b31546b38ddb352ca451b66b39f4cef4ace7233ace987cdb342ace616cd8342ace666cd7542ace7d6cd6c42baeb3a614b27c0360 0x81040408202040409841000409842010261300600001a4140820000000000000008e040000000) 0xace376cd8852c0360 [(97,0),(129,0)] (ns (bqh 32 0x237815b352d0a376cd4b338dd4b34c9f426cd4b27c7a0a40460ace7d999b362d46b38de057d50ab38de057b90ad3ace3733ace37815dc42baeb38ddd842b46b3998ced3ace6133bd2b396cceb3a323733ace378a8ceb399a1b33ace37850ceb38de0c33ace37824ceb38de0733ace9824ace7824ace6124ace4924b6456b38de0533ace37810ceb3a6092b38ddd86cd0ab38de0533ace37761a842ace496cd8b52c0360 0x102763a9d0ac4d180000012a080000812b048104140800a0400000000000000000004098492391c0086) 0xace376cd8b0c40460 [(2,0),(96,0),(97,0),(129,0)] (bqh 11 0xb6456b38ddb333ace376a14b42ace376cd4342ace7d6cd1d42ace3752cd327d46b38ddb352c9651ace056cd4b42acdb352cceb36cce933acd4b34c9f1e80460 0x3029f4d9dce667318340e06240c0a7cee670381850004fa6cee733398c1a07031200002040)))
noncomputable def U_6 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb352ca452ace3c25ace376cd4b43ace376cd4327d4ab38ddb352c9604586b38ddb352c9f04186b38ddb352c9f03d86b38ddb352c9f03986b38ddb352c9f03586b38ddb352c9f03186b38ddb352c9f02d86b38ddb352c9f02986b38ddb352c9f02586b38ddb352c9f02186b38ddb352c9f01d86b38ddb352c9f0000370ace376cd4b27c0660ace37815b352d46b38ddb352d0ab38dd4b34c9f51acdb352c9f1e946376cd4b27c2901582b38de0533ace37761b342ace376cd8142ace376cd6c52d46b38de0552cd351ace377d4ceb38dddc33ace9824ace7824ace616cd4b27c0460 0x12010090092012402480402402000000480402402027d36773999cc60d0381894fa6cee73379ac1a0301129f4d9dce667318340e06253e9b379acce630682c144809f4da3d168741844160a2404fa6cee73379ac1a0301129f409dcde0d038180602253e9b3b9ccde6b3083406022804fa24ee6731834160a03818a4fa6cee733398c1a070312670381834499c0e0610ee67038184) 0x2b38ddb352c9f0480370 [] (bqh 32 0x2b38ddb352ca852ace376cd4b27d4ab38ddb352c8c08186b38ddb352c9f07d86b38ddb352c9f07986b38ddb352c9f07586b38ddb352c9f07186b38ddb35b14b52ace4925ace376cd4b43ace7d6cd1d27d4ab38ddb362c3106d86b38ddb362d4b52ace376cd4b4614ab38ddb362cfb52ace376cd8b43ace376cd5b43ace4925ace3e25b285ab38ddb352c9f52ace376cd8b10d4ab38ddb362c3106986b38ddb352c9f06586b38ddb352c9f06186b38ddb352c9f05d86b38ddb834ace376ccd2b38dda852c9f05986b38ddb352c9f05586b38ddb352c9f05186b38ddb352c9f04c0370 0x140100a048080000280200088040000542002542002000000542002000000000000000)) 0x2b38ddb362d4b0800370 [] (ns (bqh 32 0x2b38ddd86cd0eb38ddb36050eb38ddb35b14b52ace377d4d2b38dddc34ace9825ace7825ace6125ace4925ace376cd4b43ace376cd4343ace7d6cd1d27d4ab38ddb352c9652ace376cd8b0c42961ace376cd4b27c2861ace376cd4b27c2761ace376cd4b27c2661ace377ecd2b38ddde34ace376f0d2b38ddb334ace376894b27c2561ace376cd4b27c2461ace7d8dcd2b38ddfb6cd0eb38ddb362d0eb38ddb35510eb38ddb352d0eb38ddb34dc9f08d86b38ddb352c9f08986b38ddb352c9f08586b38ddde6cd4b0800370 0x1401000000440200000000001c01000000000000000) 0x2b38ddb352c9f0a80370 [] (ns (bqh 32 0x2b38d096b38c9b352d0eb38ddb35190eb38ddb350d0eb38ddb34bd0eb39f5b34749f52ace376cd4b2714ab38ddb352c9652ace376cd8b2314ab38ddb352c8a52ace666cd4b2054ab38ddb362c7a52ace376cd8b10d4ab38ddb362c310c586b38ddb352c9f0c186b38ddb352d0eb38ddb350c9f52ace376cd4b2582f61ace376cd4b27c2e61ace376cd4b27c2d61ace376cd8152d4ab38ddb360d0eb38ddf534ace37770d2b38ddc334ace7825ace6125ace4925ace4625ace376cd4b27d4ab38ddb362c310b186b38ddb352c9f0ac0370 0x120701120701000000200101000a001401202010008000000000002a10060240e05000000000000000) 0x2b38ddb352c9f0c40370 [] (bqh 25 0x2b38ddb362d1d52ace376cd4b4614ab38ddb362d0c52ace376cd8b3ed4ab38ddb362ce952ace376cd8b3994ab38ddb362cd352ace728dcd2b38ddf36cd0eb392496b38ddb362d0eb38ddb360d0eb38ddb35d50eb38ddb356d0eb3a5e3734ace377d4d2b38dddc34ace3770cd2b3a6096b39e096b398496b392496b391896b38f896ca8ddb352c9f0c40370 0x400200002001400e02400280300e0340180701a0090380d000a0090380c9038080240e02000000000000000))))
noncomputable def U_7 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0xbd05aeb16ba05add16b4c5acc16aceb325ace9b25ace9a25ace9425ace7d25ace6625ace4925ace378dcd2b38de3134ace378c0d2b38de0534ace377ecd2b38ddde34ace37710d2b38ddb36cd0eb38ddb36890eb38ddb365d0eb38ddb362d8b52ace376cd8b5fd4ab38ddb362d6452ace5b8dcd2b38ddd86cd0eb392496b38ddb362d0eb38ddb36050eb38ddb35b14b0c40370 0xa830048030046004c00980154180701a00c01180130026004c00980140190c03810c00a00c01200140028005000a001400280240480240480050038090038090038080000000) 0x2b38ddb352c9f0c80370 [(72,0)] (ns (bqh 32 0xace376754b43ace376cd4343ace7d6cd1d43ace377ecfb27d4ab38ddb352c9652ace376cd4b2514ab38dddc34ace6125ace376cd4b2314ab38ddb352c8652ace376cd4b1404361ace376cd4b27c4261ace376cd4b27c4161ace37761b352d4ab38dddc34ace9825ace6125ace5325ace376cd4b27c4061ace376cd4b27c3f61ace376cd4b27c3e61ace978dcd2b38ddb352c9f0f586b3a6096b38ddb352c9f0f186b38ddb352c9f0ed86b38ddb352c9f0e986b38ddb352c9f0e186b38ddb352c9f0d986b38ddb352c9f0d586b38ddb352c9f0d186b38ddb352c9f0cc0370 0x1401280201401280201201007009201000009008000000000000048040000) 0x2b38ddaa52c9f10c0370 [(80,0)] (bqh 32 0x2b38ddb352c9f11986b38ddb352c9f11586b38ddb352c9f11186ebace3734ace37815de43bd2b325ace7d998d2b3a523734ace378c0d2b38ddde34ace37770d2b38ddd834ace37759b343ace376cd8b43ace376cd8343ace376cd8143ace376cd7f43ace376cd6c52d4ab38ddb352d1852ace376cd8b43ace377794b3ed4ab38ddb352ca852ace377d4d2b38dddc34ace9825ace7825ace6125ace5325ace4925ace3e25b285ab38ddb352c9f10c0370 0x620202b0100000000034020140100a00800000000000000005004a04808a048080))) 0x2b38ddb352c9f11c0370 [] (ns (bqh 32 0xace376cd4b27c5d61ace376cd4b27c5c61ace7825ace376cd4b27c5b61ace376cd4b43ace7d6cd1d27c5a61ace376cd4b27c5961ace376cd4b27c5761ace378c5b352d4ab38ddb352c9f52ace376cd4b2005661ace37731b352d4ab38ddb352c9f52ace376cd4b1e85461ace376cd4b27c5261b4eb38ddb343ace376cd8b52d4ab38ddb352cb552ace376cd4b27c5061ace376cd4b27c4f61ace668dcd2b38de3034ace37779b343ace376cd8b52d4ab38ddb352c9f52ace376cd4b2304e61ace377d4d2b38ddb352c9f13586b38ddf36cd0eb38ddb352c9f13186b38ddb352c9f12d86b38ddb352c9f1200370 0x30020000000000000004804c808000000000080300e03240248040) 0x2b38ddb352c9f1780370 [] (ns (bqh 32 0xace376cd4b27c7361ace378c4d2b38ddb352c9f52ace3752c9f2007261ace376cd4b27c7161baeb38dcd2b38ddcc34ace376ccd2b38dd9752c9f1c186b38ddb352c9f1bd86b38ddb352c9f1b986b38ddb352c9f1b586b38ddb352c9f1b186b396e376cd4b52ace376cd4b27c6b61ace6125ace376cd4b27c6a61ace376cd4b27c6961ace376cd4b27c6861ace376cd4b27c6661ace378c5b343ace376cd4b27d4ab38ddb327c8019586b38ddb352c9f19186ddace376cd0eb38ddb362d0eb38ddb35850eb38ddb352d0eb38ddb34750eb38ddb33ec9f18986b38ddb352c9f18586b38ddb352c9f17c0370 0xc008000000000048040000000000000240260040000000000000000) 0x2b3925b352c9f1cc0370 [] (bqh 28 0x2b38ddb35b14b52ace728dcd2b38ddf36cd0eb38ddb360d0eb38ddb35d50eb3a5e3734ace377d4d2b38dddc34ace9825ace7825ace6125ace4925ace3725ace3425bd2316ccd2b3a699752d0eb38ddb350d0eb39f5b34750eb38ddb341c9f52ace376cd4b2587a61ace376cd4b27c7961ace376cd4b27c7861ace376cd4b27c7761ae85ab38dc96378c5b352c9f1d986b38ddb352c9f1d586b38ddb352c9f1d00370 0))))
noncomputable def U_8 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb352cd752ace376cd4b27c8961ace376cd4b27c8761b4eb38ddb352d4ab38ddb352cdc52ace4b25ace376cd4b27c8661ace376cd4b27c8561ace7d998d2b3a523734ace37779b343ace376cd8b52d4ab399896b392496b38ddb352d0eb39f5b34749f52ace376cd4b2308461ace728ddb343ace376cd4b27c8361ace376cd4b27c8261ace5b8ddb352d4ab39ca376cd0eb3a5e3734ace376cd4b27c8061ace376cd4b27c7f61ace376cd4b27c7e61ace376cd4b27c7d61ace376cd4b27c7c61ace3725ace346cd4b27c7b61ace5b8dcd2b38ddd86cd4b1e80370 0x2301009008e0124020120124020000140100a0094090100500500601c0648049009901320264040000000000000) 0x2b38ddb36894b2240370 [(80,0)] (ns (bqh 32 0x2b38ddb352c9f23986b38ddb352c9f23586d3ace377710ed3ace6134b4c5acface3734b4e37814d2b38ddd86cd0eb38ddb36a10eb38ddb36050eb38ddb35b14b52ace376cd4b3714ab3985b360d0eb38ddf534ace6125ace37770d2b38ddc334ace9825ace7825ace6125ace5325ace4925ace4625ace37258de026ccd2b38dda052d0eb38ddb350d0eb38ddb34d50eb39f5b34749f52ace37770d2b38ddb352c9623186b38ddb352c9f22c0370 0x90080380401c02380401c0238047008e01240201201009009201000009009409011201240201201240248040240248040) 0x2b38ddb352c9f23c0370 [] (bqh 32 0xace377ecd2b38ddde34ace37770d2b38ddb36cd0eebace3734ace376cda243ace376cd8b43ace376cd8643ace376cd4b52d4aebace376cd0eb38ddb352d4352ace376cd4b4dd4ab38ddb352d1d52ace376cd4b3ed4ab38ddb352cd352ace37770d2b38ddb352d0eb38ddb350c9f52ace376cd4b2589661b76b38ddb362d4ae816b4eb38ddb343ace376cd8b52d4ab38ddb362d0eb38ddb360d0eb399096b38ddb352c9f25186b38ddb352c9f24d86b38ddb352c9f24986b38ddb352d1d52ace376cd4b3b14ab38ddb352c9f2400370 0x310a01140100000000000000000000c0080380404002481c0401201240248040000))) 0x2b38de056cd4b2580370 [] (ns (bqh 32 0xace376cd4b2914ab38ddb352ca352ace377d4d2b38dddc34ace9825ace7825ace6125ace4925ace376cd4b43ace376cd4343ace7d6cd1d27c9f61bdc5addacc96b39f6376cd4b52ace376cd4b27c9d61bc45aeb16b76b38dcd2b38ddfb6cd4b52ace376cd4b27c9b61baeb38ddfb43baeb38ddde43baeb38dddc43bc85af116bac5add16b4c5acf16aceb325ace7d8dcd2b38de076cd4b2580370 0x2402000000c404028120200000001880b1016202c405880b101000000000) 0x2b38ddb352ca627c0370 [] (ns (bqh 32 0xace376cd4b3194ab38ddb352cc552ace37770d2b38ddb352cc452ace376cd4b30d4ab38ddb352cc252ace376cd4b3014ab38ddb36890eb38ddb352d0eb38ddb335cbf52ace376cd4b2f94addace376cd0eb38ddb364d0eb393896b38ddb352d0eb38ddb33ecbd52ace376cd4b2f14ab38ddb352cba52ace376cd4b2e54ab38ddb352cb852ace376cd4b2dd4ab38ddb352cb652ace376cd4b2d54ab38ddb352cb452ace376cd4b2cd4ab38ddb352cb252ace376cd4b2c54ab38ddb352caf52ace376cd4b2b14ab38ddb352caa52ace376cd4b2a14ab38ddb352ca727c0370 0x460200000000050040000340288040000000000000000000000000000) 0x2b38ddb352cc727c0370 [] (bqh 28 0x2b38ddb352cd952ace9825ace376cd4b35d4ab38ddb352cd652ace376cd4b3554ab38ddb352cd452ace377d4d2b38dddc34ace9825ace7825ace6125ace4e25ace4b25ace4925ace376ccd2eb8dda252d0eb38ddb350d0eb39f5b3474d352ace376cd4b3494ab38ddb352cd152af85ab38ddb3348ddb36894b3414ab38ddb352ccf52ace376cd4b3354ab38ddb352cca52ace376cd4b3254ab38ddb352cc827c0370 0x8c05180800005004000000a008048040000000000000280201401000))))
noncomputable def U_9 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b39e096b39a496b38ddb352cf752ace376cd4b3d94ab38ddb352cf552ace376cd4b3d14ab38ddb352cf352ace7d25ace6b25b585ab38ddb352d0eb39f5b34750eb39f5b33ecf252ace376cd4b3c54ab38ddb352cf052ace376cd4b3b94ab38ddb352ced52ace376cd4b43ace7d6cd1d3b14ab38ddb352ceb52ace376cd4b3a14ab38ddb352ce752ace376cd4b3914ab38ddb352ce352ace376cd4b3894ab38ddb352ce152ace376cd4b3814ab38ddb352cdf52ace376cd4b3794ab38ddb352cdd52ace376cd4b3714ab38ddb352cdb27c0370 0x8c040000000000460200000002301000) 0x2b3a61b352cf727c0370 [] (ns (bqh 32 0xace376cd7543ace376cd5b43ace376cd5443ace978dcd2b38ddf534ace37770d2b3a6096b39e096b39a496b398496b392496b38f896d616b285ab38dc96b38d1b334ace376b8d2b38dda834ace9a65d4b43ace376cd4643ace376cd4343ace376cd4043ace377d4d2b39e096b38ddb34dd0eb38ddb34bd0eb39f5b3474fb52ace376cd4b3e94ab38ddb352cf952ace376cd4b3e14ab38ddf36cd0eb38ddf552cf727c0370 0xd05008001105008000000000000000034140200000000000000000000058220d050100) 0x2b38ddb35fcfb27c0370 [(80,0)] (bqh 32 0x2b38ddb362d0eb38ddb352d0eb38ddb34dd0552ace37770d2b38ddb352d0452ace376cd4b40d4ab38ddb352d0252ace376cd4b4014ab38ddb352cff52ace376cd7543ace376cd4b3f94ab38ddb352cfd52ace376cd4b3f14aebace377ed0ef4ace7d34ace7d998d2b3ab496b3a5096b39f496b39e096b39c896b39be3734ace378c0d2b38ddfb34ace377d4d2b38ddf334ace377c4d2b38dde56cd0eb39f5b365d0eb38ddb362d0eb38ddb360d0eb38ddb3604fb27c0370 0xd05008a008000000000000088280488040000341402581a0200000d050080))) 0x2b38ddfb6cd0527c0370 [] (ns (bqh 32 0xace376cd434714ab38ddb352d1b52ace376cd4b4694ab38ddf534ace377acd2b39e096b38ddb352d0eb39f5b34751952ace7d8ddb343ace376cd4b4614ab38ddb352d1652ace376cd4b4554ab38ddb352d1452ace376cd4b44d4ab38ddb352d1252ace376cd4b4414ab38ddb352d0d52ace7d8ddb343ace9a8dcd2b38de3034ace377ecd2b38ddde34ace376ccd2b38dda252d0c52ace376cd8343ace376cd4b42d4ab38ddb352d0a52ace376cd4b4254ab38ddcc6cd0eb38ddb352d0752ace7d8dcd2b38de306cd0527c0370 0x1200800000000006c040280201401280200001b01000000000341402280201401000000) 0x2b38ddb352d1c27c0370 [] (ns (bqh 32 0xb745ad916b4c5ab3acc96b3ab496b3a5096b39f67d34ace7d9bcd2b39f60534ace7d7ecd2b39f5ec34ace7d778d2b39f5b36cd0eb39f5b36890eb39f5b366d0eb39f5b362d0eb39f5b35b10eb38ddf534ace377acd2b38dddc34ace9825ace7d25ace7825ace6b25ace6125ace4925b585ab38ddb352d0eb38ddb350d0eb38ddb35010eb39f5b34dd0eb39f5b34751d27c0370 0x4804001200a401000) 0x2ebace7d6cd1d27c0370 [] (bqh 28 0x2b38ddfb6cd0eb38ddb362d0eb38ddb352d0eb38ddb34dd2d52ace9825ace376cd4b4b14ab3a5e3734ace376cd4b4ad4ab38ddb352d2a52ace376cd4b4a14ab38ddb352d2552ace7d998d2b3a5096b39f63734ace377edb343ace376cd8b43ace7d25ace4925ace376cd4b43ace376cd374914ab398496b38ddb352d2352ace376cd4b4894ab38ddb352d2152ace376cd4b4814ab38ddb352d1f52ace376cd4b4794af7ace7d6cd1d27c0370 0x110500800000070099011c0202201000000000000000000))))
noncomputable def U_10 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb360d0eb38ddb35d50eb3a5e3734ace7825ace377d4d2b38ddeb34ace37770d2b38ddc334ace9825ace7825ace6925ace6125ace4925ace4625ace3725ace346cd4b43ace377d4d2b38ddb350d3752ace376cd4b4d94ab38de0a6cd0eb38ddb352d3552ace376cd4b4cd4ab38de1634ace37815b343ace376cd4b4c94addacc96b39f63734ace37839b343ace377b8d2b38ddb352d2f52ace376cd4b4b94ab3ab6376cd2d27c0370 0x2c0d0501c08b0341407022c0a010000000000000000002c0d0501c0800000000000001401000000000) 0x2b38ddb364d3727c0370 [(56,0),(104,0)] (ns (bqh 32 0x2b38ddf534ace37778d2b38ddb36cd0eebace3734ace376cda243ace376cd8b43ace376cd8a43ace377d4d2b38dc96b38d1b352d0eb38ddb350d4352ace376cd4b5054ae816b76b38ddb343ace376cd8b43ace7b25ace376cd4b5014ab38ddb352d3f52ace376cd4b4f94ab38ddb352d3c52ace3786db343ace376cd4b4ed4ab38ddb352d3a52ace376cd4b4e54ab38ddb352d3852b76b38ddf543b76b39e0d2dd16b62b325ace728dcd2b38ddf36cd0eb38ddb36a93727c0370 0x5004a008000001a0a010001a01340e02000000000000000016088280e0458220d019a0a0380cd0501c06b0441407022c0d0501c0868280e03) 0x2b38ddfb6cd4327c0370 [] (bqh 32 0x2f616bd05ad3acc96b399a376cd0eb38ddb352d4852bd2b39f4d2f716b76b325ace7d8ddb343ace7d25ace7825ace376cd4b5194aebace9a8dd0eebace377ed0eebace377d50eebace377790ef916bd05af216bc45aeb16b745ad816b4c5ab3acc96b3a6896b39f496b39f096b399896b38de3734baeb38d0d2b38de056cd4327c0370 0x5602c404c808000e01340e021c0200002f01000015808000001401280200074040360264040000))) 0x2b38ddb352d4927c0370 [] (ns (bqh 32 0x2b38ddb35710eb38ddb356d0eb38ddb35650eb38ddb35610eb38ddb355d0eb38ddb35590eb38ddb35550eb38ddb35510eb38ddb354d0eb38ddb35490eb38ddb35450eb38ddb353d0eb38ddb35390eb38ddb35350eb38ddb35310eb3a5e3734ace377d4d2b38dddc34ace9825ace7825ace6125ace4925ace376cd4b52d4af216bac5ad3ace3734ace37779b343ace376cd4b5294af916bd05aebacc96b3a6a376cd4927c0370 0x500402802000000000500402802011080100000000000031010000158080c4040) 0x2b38ddb35754b27c0370 [] (ns (bqh 32 0xace376cd8743ace376cd8643ace376cd8443ace37770d2b398496b38ddb360d0eb38ddf534ace7825ace376cd8143ace378b4d2b3a4096b38ddb35fd0eb38ddb35f90eb38ddb35f10eb38ddb35e10eb38ddb35d90eb399896b38ddb35d50eb38ddb35c10eb38ddb35bd0eb38ddb35b90eb39f496b38ddb35b10eb38ddb35a10eb38ddb359d0eb38ddb35990eb38ddb358d0eb38ddb35890eb38ddb35850eb38ddb35810eb38ddb357d0eb38ddb35794b27c0370 0x28020005004028020000140100a00800005004028025004a009401000280201401000000000) 0x2b38ddb36214b27c0370 [] (bqh 28 0xace376899b43ace786cd9a43ace376cd9943ace376cd9843ace376cd9643ace376cd9543ace376cd9443ace376cd9343ace376cd9243ace376cd9143ace376cd9043ace376cd8f43ace376cd8e43ace376cd8d43ace376cd8c43ace978dcd2b38de2d34ace377d4d2b38dddc34ace9825ace9025ace7825ace6125ace4925ace376ccd2b38ddad62d0eb38ddb36290eb38ddb36254b27c0370 0x3402014012802025014a02000000500400003a15098180000000000501c0400001401))))
noncomputable def U_11 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0xace376cda943baeb38dcd2b38de0534ace376cda843ace376cda643ace376cda543ace376cda443ace376cda343baeb3a60d2ebace3734ace37858d2b38ddf534ace37770d2b3a6096b39e096b39a496b398496b394c96b392496b38ddb36890eb38ddb36850eb38de0a34ace376cda043ace376cd9e43baeb38dcd2b38de1634ace376cd9d43ace376cd9c43acead8dcd2b38ddfb34ace37778d2b3999b366d4b27c0370 0x2802c404000a03808000000a00940128025004000a0094012802501c04500404e0200000001401000000) 0x2b38ddb36a94b27c0370 [(80,0)] (ns (bqh 32 0x2b38ddc634ace4925ace37710d2b38ddc334ace37708d2b38ddc134ace37700d2b38ddbe34ace376f0d2b38ddbb34ace376e8d2b38ddb934ace376e0d2b38ddb734ace9825ace7825ace6125ace4925ace376cdb343bdc5addacc96b39f63734ace376cdb143ace9a25ace9825ace7d25ace666cdae43ba05add16b4eb38dcd2b38ddb36b50eebace376a94b27c0370 0x1c02000681c04680400000000000000001c02000c40400000002602c4040000621402) 0x2b38ddc86cd4b27c0370 [] (bqh 32 0x2b38dde634ace6625ace37794d2b38dde434ace3778cd2b38dde234ace37784d2b38dde034ace3777cd2b3a8896b3a6096b39e096b398496b392496b38ddde34ace37774d2b398496b38dddc34ace3776cd2b38ddd934ace9825ace37760d2b3a8896b38ddd634ace37754d2b38ddd034ace37738d2b38ddcd34ace37730d2b38ddcb34ace37728d2b38ddc96cd4b27c0370 0xd009a014e0200000000038040000000340200001a01000000000000))) 0x2b38dde76cd4b27c0370 [] (ns (bqh 32 0xace3780cd2c416ace37808d2b38de0134ace37800d2b38ddfd34ace377f0d2b3aa896b3a6096b39e096b398496b392496b38ddfb34ace377e8d2b38ddf934ace377e0d2b38ddf734ace7825ace377d4d2b38ddf434ace9825ace377ccd2b38ddf234aceaa25ace377c4d2b38ddf034ace377b8d2b38ddec34ace377acd2b38ddea34ace377a4d2b38dde86cd4b27c0370 0xe0100000000000000d008001a01000000340268040) 0x2b38de046cd4b27c0370 [] (ns (bqh 32 0x2b38de2634ace37888d2b38de2034ace37878d2b38de1d34ace37870d2b38de1b34ace37868d2b38de1934ace37860d2b38de1734ace37858d2b38de1534ace37850d2b38de1334ace37840d2b38de0f34ace37838d2b38de0d34ace37830d2b38de0b34ace6125ace37828d2b38de0934ace37820d2b38de0734ace37818d2b3a6096b39e096b398496b392496b38de056cd4b27c0370 0x4e029c0400004e02027014e029c0400004e020000009c053808000000000038040) 0x2b38de286cd4b27c0370 [] (bqh 28 0x2b3a4c96b3a3c96b3a3496b3a3096b3a2c96b3a2896b3a1896b3a1496b3a1096b3a0c96b3a0896b39fc96b39f896b39f496b39dc96b39d896b39d096b39c896b39c096b39be3734ace378c0d2b38de2f34ace378b8d2b38de2d34ace378b0d2b38de2b34ace378a8d2b38de296cd4b27c0370 0x270144020220100000000000001380a7014e22024402881c0488040000000340201a01))))
noncomputable def U_12 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2cf16b305acb16b285ac816b1c5ac616b145ac416b0c5ac216b005abf16af85abd16af05abb16ae85ab916ae05ab716ad85ab516ad05ab3acc96b3ac896b3ab496b3aac96b3aa496b3aa096b3a9c96b3a9a376cd4b27c0370 0x700803805880800000000000000000000000000000000009c05387409100a201) 0x2d0ace376cd4b27c0370 [] (ns (bqh 32 0xbe05af716bcc5af216bc45af016bbc5aee16bb45aec16bac5aea16ba05ae716b985ae516b8c5ae216b805adf16b785add16b705adb16b685ad916b605ad616b545ad416b4c5ad2ace376cd4b27c0370 0x1880b1016202c405880b1016202c405880b1016202c405880b1016202c4040000000007008000000000e01) 0x2faace376cd4b27c0370 [] (bqh 32 0xbd2b325ace61964d2f4acc96b39f65534ace9a25ace7d25ace66944d2f516bd05aeb16b745ad316b305ab3acc96b3a7c96b3a6c96b3a6896b39f496b399896b39264934ace4990cd2f4ace4034baeb38f0d2ebb6496f4b6096d8b4c96ddb3c96ebb3096d3b1096ebaf896f4ae896fbace376cd4b27c0370 0xd00ab011c020006404700ab07010e011c0238047008e013a0e024e2107019d07010e011c023804d038080620200038047008e01000000))) 0x2f4ace5b6cd4b27c0370 [] (ns (bqh 32 0x2b3acc96b3ab096b3a6896b3a4896b39f496b39e27834bd2b39c8d2f4acc96b39e26f34bd2b39acd2b39f66834bdc5af416ba45ad1acc96b3a6096b3a0496b39f496b39e096b39ae6634b76b3990d2f416bac5add16b4c5ab3acc96b3a9096b3a6896b3a4c96b39f496b399896b3986616cd4b27c0370 0x22010003202000000000000ac05580ab01421d02420202101420e021c0200000002101420200064040) 0x2d3ace786cd4b27c0370 [] (ns (bqh 32 0x2ebace3734ace37771d643ace9a8ddcc43baeb38ddc443baeb38ddbc43b4eb38ddb843bd2b3ab4d2f4acea534bd05ae9ace9a34bd05aeb16b745ad316aceb325aceab25acea325ace9a25ace98a60d2f4ace9734bd2b325ace98a54d2f4ace9434bd85af416ba45ad9acc96b3a627d34b4eb39ecd2f416bac5addace786cd4b27c0370 0x140128020000000000000000000006404000000d008000088040016008002c01) 0x2ebace377614b27c0370 [] (bqh 28 0x2b3acc96b3ab096b3a6896b39f496b39e23734ace378bcd2b38de0534ace377ecd2b38ddf57d50eebace377cd0eebace3734ace377d5f143ace37815ee43baeb38ddec43baeb38dcd2b38de1634ace377d5de43bac5add16b4c5ab3acc96b39f63734ace378b8d2b38de0a34ace37814d2b38ddfb34ace37778d2b38dddc7714b27c0370 0x2201000000000000280288280450040000000620200000002701000000))))
noncomputable def U_13 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb352d153dd86b38ddb35b14b3d986b38ddb35b14b52ace376cd4b448f261ace376cd6c52cec61ace376cd6c52ce761ace37779b343ace376cd8b52cdc61ace37761b352cd761ace37761b343ace376cd8143ace376cd6c52cd361ace376cd4b34ccd61ace37761b352cc561ace376cd4b334bd61ace668ddb352cb561b4eb38ddb352ca861baeb38ddb352ca461bd2ddace7d6cd4ab3a61f36cda252bd2b39f4d2b39f6666cd8b52bd2ebace9a43baeb3ab4d2b3aa27d34acea89be3743baeb38de3043baeb38dcd2b38de167ed0ef416bac5addace377d54b27c0370 0x108080000840401c02000000640406202bc04001380800006804000001880ac01) 0x2b38ddb36054b3dc0370 [] (ns (bqh 32 0xace376cd6c43ace376cd6752d3761ace668ddb362d4ab38ddb362d0eb38ddb35b14b49186b396e376cd4b48986b38ddd86cd0eb38ddb36050eb39f496b38ddb35b10eb38ddb359d4b47586b38ddb36050eb38ddb35b10eb38ddb359d4b46586d3acc96b399a376cd4b46186b38ddb36894b52ace376cd4b4dd1561ace376cd4b4751261ace668ddb352d0c61ace376cd8152d0a61ace37761b352d0361b4eb325ace668ddb362d4ab396e3734ace37761b343ace376cd8143ace376cd6c52d4ab38ddb36053752ace376cd4b4554ab38ddb352d123ed86b38ddd86cd4b3dc0370 0x60040010038080000000000000320200001901000400260049038080000000000) 0x2b38ddb36054b4dc0370 [] (bqh 32 0x2b399a376cd7552bac5ae516b745ad916b4c5ab3acc96b39f63734ace37898d2b38de0534ace377ecd2b38ddec34ace37778d2b38ddb36cd0eb38ddb36890eb38ddb362d0eb38ddb35b16c52ace376cd6c5994ab399a376cd5b52ace5b8dcd2b38ddd86cd0eb38ddb36050eb38ddb35b14b52d86b38ddb36214b51986d3ace376cd8b52ace376cd8b43ace376cd8152d4061b76b38ddb36054ab396e3734ace37761b343ace377d4d2b39e1b36054b4dc0370 0xd83809880b10100062020200100000000024020003804d808d060100000000000a8401207022a090380c0000))) 0x2b38ddb36057f52c0370 [(56,0)] (ns (bqh 32 0x2b38ddd86cda252bd2b325ace7d998d2f616b4c5acf16b32b325ace668dcd2b38ddd86cd0eb38ddb36a18b52bd2b38ddb36214ad3ace376cd8352bd05aeb16b745ad316aceb325ace9a25ace9225ace7d25ace7825ace668dcd2b38de2f34ace37814d2b38ddfb34ace377d4d2b38ddde34ace376cdb343ace376cda243ace376cd8b43ace376cd816054ad3ace376cd7f52c0370 0x38040000010008e013602000a80470080c405500808004036020006c040000000009008000e01) 0x2b3a61d86cda252c0370 [] (ns (bqh 32 0xace3752cd327d4ab36cd4b27c7a528ddb352c9f0a400011c2ebb4eb38ddde52bd2d3accd2d3ace7d9990ed3ace9434ace8c9f4d2b3a326f8dd0ed3ace378c10eb38de2a7ed0eb38de2a7c50ed316b3eb38ddde43b4eb38dddc43bac5add16b4c5ab3acc96b39f63734ace378b0d2b38de0534ace377ecd2b38ddf334ace37778d2b38ddd87610ed3ace3734ace37761d643ace37761b36cd4ab38ddde34ace37761b36a14aebace37761a252c0370 0x1500800180100024020000310100000000000c008001201240200000e01) 0x2b38ddb352c9f0000470 [(129,0)] (bqh 5 0x2b38ddb352c9f06986b38ddb352c9f05986b38ddb352c9f04586b38ddb352c9f03586b38de056cd4b0000470 0x40808242a04242a049448110202080))))
noncomputable def U_14 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0x2dd16b4c5ab3169f637258de05258ddfb258ddde258ddbc258ddb36ccd2376cda2348ddb362cd2376cd54348ddb352d4b438ddb352d37438ddb352d1d438ddb352cfb43ace37258ddb352cd3438ddb352ca8438ddb352c9f27d4a376cd4b27c8c52acc5a376cd4b27c7a528ddb352c9f10d4a376cd4b27c31528ddb352c9f0a42961ace376cd4b27d4a376cd4b27c2909586b38ddb352c9f528ddb352c9f0a42361ace376cd4b27d4a376cd4b27c290800470 0x42a0420000000003802000000000000000680400000004ca150218081010402250a810c0) 0x2eb8ddb352c9f0a40470 [(204,0)] (bqh 25 0x2b36cd4b27c7a14186b38ddb352c9f13986b38de0534ace37779b343ace376cd8b52d4ab38ddfb34ace37778d2b38ddb334ace376894b43ace3752cd327d4ab38ddb352c8c52acdb352c9f1e84361ace376cd4b27c4061ace376cd4b27c3b61ace37815b343ace376cd8b52d4ab38ddb362d0eb392496b38ddb352d0eb38ddb33a50eb38dd4b34c9f52acdb352c9f1e83161ace376cd4b27c2c61ace37815b352d4afb8ddb352c9f0a40470 0x21502020c04ca54258a250218002250a810ce00808929140301024a24068101040204154a350280100408082400e02000408082000))
noncomputable def U_15 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0x2b39f496b399896b38dc96b38c496b381496b37ec96b377896b373096b36cdb334acdb3688d2b36cd9734acdb362cd2b36cd6134acdb352d4b43acdb352d3743acdb352d1d43acdb352cfb43acdb352ce943ace3725acdb352cd343acdb352cb543acdb352c9f27d4ab36cd4b27c8c52acdb352c9f1e87a61ace376cd4b27d4ab36cd4b27c7a1d986b38ddb352c9f52acdb352c9f1e87061ace376cd4b27c6961ace376cd4b27d4ab36cd4b27c7a18986b38ddb352c9f1680470 0x1020204040800000000008100000000001020000000008101040204041008c408083010202041) 0x2b3a69b352c9f1e80470 [(2,0)] (bqh 25 0xace376cd4b2a14ab38ddb352d0eb38dd4b34c9f27d86ebace376cd4b52ace376cd4b27c9661ace376cd4b27c9461b4eb38dcd2b38de056cd4b52ace37770d2b398496d316ace376cd4b43ace3752cd327c8c61ace376cd4b43ace3752cd327c8661ace376cd4b27c8461ace376cd4b27c8061ace37815b352d4afb16bd05aeb16b745ad316ae85ab3acdb352c9f1e80470 0x46a24242a042018cc562308e22a35128540888d42a04900214c23a1c0638050a8125120400042a04944810c00a15024a24086005128540948a04a240e85010400002040000000))
noncomputable def U_16 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0xace376cd373ed4ab38ddb352cf752ace376cd4b3c94ab38ddb352cec52ace376cd4b3854ab38ddb352cdc52ace376cd4b35d4afb16bac5add16b4c5abe16aceb325ace7d8dcd2b38de0534ace377ecd2b38ddde34ace376ccd2b38dda234ace3764cd2b38dd8b34ace3752d4b43ace3752d3743ace3752d1d43ace3752cfb43ace3752cdc43ace3752cd334d4ab38ddb352d0eb38dd4b34cd052ace376cd4b30d4ab38ddb352d0eb38dd4b34cbd27c0470 0x11206092289091a0a340c123512810d1c8d462244018808000000000002351211c0100000000000046a242011a89091206080) 0x2b38ddb352cfb27c0470 [(6,0),(137,0)] (bqh 25 0xace376cd5443ace376cd4b52d4ab38ddb352d4652baeb38ddb343ace376cd4b50d4ab38ddb352d4052b76b38ddb343ace377d4d2b39e096dd16ace376cd4b4dd4ab38ddb352d2f52ace376cd4b4b54ab38ddb352d2452ace7d25b645ab38ddb352d1d52ace376cd4b4654ab38ddb352d1852ace376cd4b4314ab38ddb352d0552ace7d8dcd2b38ddfb6cd0eb38ddb362d0eb38ddfb52cfb27c0470 0x16295050606051206098c0a2414060d120608d268289407438180c0818105028903048903048903048903040a04048a24244828d44818346a240c1a240c12c4da12c52a12c51210281))
noncomputable def U_17 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0xace37808d2b38ddfb34ace377d4d2b38ddf334ace377c4d2b38ddec34ace37794d2b38ddde34ace37770d2b38ddd834ace37758d2b38ddcc34ace37710d2b38ddbc34ace376cdb343ace376cdaa43b4eb38dcd2b38ddb36a10eebace3734ace9825bac5ab38ddb36890eb38ddb36750eb38ddb366d0eb38ddb364d0eb38ddb362d0eb38ddb360d0eb38ddb36050eb38ddb35fd0eb38ddb35d50eb38ddb35b10eb38ddb35854b27c0470 0x13a9909629d0706b14ea652a0e15629d46a24d268288e81c0629629d4c9a4d00e193a9909629d468e81c2a75321275329548889d4ca15022275326934089d07049d4c83834ea6424aa4424ea55228934944a03a051202752a914088c538944a0200025522512808954884994aa4474225512691d028558a55120a11629546a24d251280e8140629629548a14142ac52a91289401432c52a8d449a4a2501d0280c5255228942a045448282) 0x2b38de056cd4b27c0470 [(153,0),(157,0)] (bqh 25 0x2f216bc45aeb16ba05add16b645ad816b4c5acf16b305ac416af85aba16aceb325acead25ace9425ace8425ace7d25ace7225ace6f8dcd2b38de3034ace3786cd2b38de1634ace37838d2b38de0a6cd4b27c0470 0x18cc5623084633158816118cc562308e22b198ac4349842c3318d2511d058563308d21b198469288e82c331984610d8cc24d18446330874380b0ac66104c66104c60b049e4d04b14f1d8358a78ec1a793412c53c76368e8558a7912883b1b4d2511d0480c5ac53c9a44a20ec32c53a0e0d3a0e093c9d4e265222a74740e0d3c9d4e2644))
noncomputable def U_18 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0xaceb325ace7d8dcd2b38de1634ace37838d2b38de058150eb38de058090eb38de057ed0ed3ace3734ace37815de43ace37815b36cd4ab38de0534ace37761b36894ab38de056cd9d52b4eb325ace668dcd2b38de056cd8b52ace37815b352d4b61ace37815b343ace376cd8152d3761ace37815b352d2f61ace37815b343ace376cd6c52d1d61ace37815b352cfb61ace37815b352cd361baeb38ddfb43baeb38ddde43bd2b3a68d2f4ace7d34bd2b325ace7d998d2f4b7496fbace376cd4b27c0470 0x2701000000388200038051a891c8e040102610962a94b234ec6e369b0c248000002040011281080018a89098a71080015cad5606b13b0403181) 0x2c4ace37815b352c0470 [] (bqh 19 0x2b38ddde34ace376cdb343ace376cda243ace376cd8b43ace376cd4b52d4ab38ddb352d3752ace376cd4b4754ab38ddb352cfb52ace376cd4b34d4ab38ddb352c9f27d86b38ddb352c9f23186b38ddb352c9f1e986b38ddb352c9f10d86b38ddb352c9f0c586b38ddb352c9f0a40570bec5aeb16b745ad3ace37815b352c0470 0xcf65a7d3a9b4ca5d2687418440e06359ecb4ba55269143a0c22070316cf65a7d36974aa4d228741944a01103818f67ac53e974aa250e11058280e06319e9f4381c0c2a7d1287058280e061d9ecb4fa6d228b44a1d061105828c44a1c160a03818667b2d3e9d4da651e8d45a250e830882c147b3d969f4da1d0a8340844160a2d9ecb4fa6d1e8b43a15068125120220b051e8f4702804233d969f4da651e8b44a1d0a8340844160a3d0202099ece65b293e9b47a2d0e8541a04220b051e03101000))
noncomputable def U_19 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0xace376cd4b4dd4eb38ddb352d1d53ace376cd4b3ed4eb38ddb352cd353ace376cd4b2a14eb38ddb352c9f27d8ab38ddb352c9f2318ab38ddb352c9f1e98ab38ddb352c9f10d8ab38ddb352c9f0c58ab38ddb352c9f0a42971ace376cd4b27c29095c6b38ddb352c9f0a42371ace376cd4b27c29081c6b38ddb352d1d27d8ab38ddb352c9f0c41b71ace376cd4b3ec9f62ace376cd4b27c4362ace376cd4b27c31069c6d3ace376cd4b27c1671baeb38ddb352c9f045c6f4ace376cd4b27c0d71ace37815b352d4eb38ddb352cd327d8ab38ddb352c9f1e98ab38ddb352c9f0a40001202eb16b745ad316aceb325ace7d8dcd2b38de056cd4b27c0570 0x680400000000000000000007e1202000000018ec662b1186c24fa6cee733899cc60d03819063b193e77399a4ce63288e82e160681c0c7b1d8cc36127d36773999cc6610681c0c727d3c9b4d1dce667318340e062d8ec358a7d3c773b1ccda67318e81a07031ecf65a7d3a9b4ca5d268742a0d021103818f) 0xace376cd4b52c9f0a40480 [] (bqh 32 0x2b38ddb368912b38ddb365d12b38ddb362d12b38ddb352d4b53ace376cd4b4dd4eb38ddb352d1d53ace376cd4b3ed4eb38ddb352ce953ace376cd4b34d4eb38ddb352c9f27d8ab38ddb352c9f2318ab38ddb352c9f2058ab38ddb352c9f1e98ab38ddb352c9f10d8ab38ddb352c9f0c43171ace376cd4b4dc9f62ace376cd4b27c8c62ace376cd4b27c310b1c6fb17bac5edd17b4c5eb3acc9ab39f63735ace37814d6b38ddfb35ace37778d6b38ddbc35ace376cdb344ace376cda244ace376cd8b44ace376cd5452c9f0a40480 0x15060240e04000000015060240e0400001507030120400000000001f809201000420200000001c01000)) 0xace376cdb352c9f0c40480 [] (ns (bqh 32 0xace376cd8b44ace376cd5b44ace376cd4b52d4eb38ddb352d3753ace376cd4b4754eb38ddb352cfb53ace376cd4b34d4eb38ddb352c9f27d8ab38ddb352c9f2318ab38ddb352c9f1e98ab38ddb352c9f10c4371ace376cda252c9f62ace376cd4b27c8c62ace376cd4b27c43101c6b3a6a376cd4b27c3b71bd05eeb17b745ed317b305eb3acc9ab3a6c9ab3a689ab39f49ab39989ab39249ab38de3735ace378c4d6b38de0535ace377ecd6b38ddde35ace37711b352c9f0c40480 0x1a010003812023418023002036090380c0000000240e025412070180a8240e0354120701a0090380d5080240e04000000) 0xace376cda252c9f10c0480 [(112,0)] (bqh 26 0x2b38ddb352d1d53ace376cd4b3ed4eb38ddb352ce953ace376cd4b34d4eb38ddb352cb553ace376cd4b27c9f62ace376cd4b27c8c62ace376cd4b27c7a1e9c6b38ddb352c9f1e87671ace376cd4b27c7a1c1c6b399a376cd4b27c6971ace376cd4b27c7a189c6b39f6376cd4b27c5a71ace376cd4b27c7a141c6b38ddfb6cd4b27c4e71bac5edd17b4c5ecf17aceb326ace8426ace7d8dcd6b38de0535ace377ecd6b38ddde35ace376cdb352c9f10c0480 0x2301009008003f01281202000000281202000000)))
noncomputable def U_20 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb352d4b53ace376cd4b4dd4eb38ddb352d1d53ace376cd4b3ed4eb38ddb352cd353ace376cd4b27c9f62ace376cd4b27c8c231c6b38ddb352cd327c8671ace7d8ddb352c9f211c6b38de316cd4b27c8071bec5ef417bac5edd17b4c5eba17aceb326ace9a26ace7d26ace6626ace378dcd6b38de3135ace37814d6b38ddfb35ace37778d6b38ddcc35ace376cdb344ace376cda244ace376cd9744ace376cd8b44ace376cd6144ace376cd4b52c9f1e80480 0xc00806004c0098013002502404ac04000000000000900a301000000000000000000) 0xace376cd8352c9f2300480 [(72,0),(112,0)] (bqh 32 0xbac5edd17b4c5eb3acc9ab39f63735ace37814d6b38ddfb35ace37778d6b38ddb36cd12b38ddb368912b38ddb362d12b38ddb352d4b53ace376cd4b4dd4eb38ddb352d1d53ace376cd4b3ed4eb38ddb352cd353ace376cd4b27c9f27dc6ebace376cd4b27c9671b76b38ddb352c9f251c6eb17b745ed317aceb326ace7d8dcd6b38de0a35ace37814d6b38ddfb35ace37778d6b38dddc35ace376cdb344ace376cda244ace376cd8b52c9f2300480 0x1f8092010002402000000700400000000007e024805f848089009201240248059848089009201240248049009c09011201)) 0xace376cd4b34cbd27c0480 [] (ns (bqh 32 0xace376cd4b4614eb38ddb352cfb3ed8ab38ddb36894b53ace376cd4b4dd4eb38ddb352cfb3dd8ab38ddb352d1d53ace376cd4b3ecf262ace376cd4b474ec62ace376cd9752ce162ace376cda252cd762bec5eeb17b745ed317af85eb3acc9ab39f63735ace37814d6b38ddfb35ace37778d6b38ddb36cd12b38ddb368912b38ddb364d12b38ddb362d12b38ddb352d4b53ace376cd4b4dd4eb38ddb352d1d53ace376cd4b3ed4eb38ddb352cdc53ace376cd4b34cd362ace376cd4b34cd062ace37779b352cc327c0480 0x2d015a02b4380403f01000000280201401000380201401000000000000) 0xace376cd4b474fb27c0480 [] (ns (bqh 32 0xace376cdb344ace376cda244ace376cd8b44ace376cd6c44ace376cd4b52d4eb38ddb352d3753ace376cd4b4751d62ace376cd4b4dd4eb38ddb352d1d4658ab38ddb362d4b4318ab38ddde6cd4b4158af417bac5edd17b605ed317aceb326ace9a26ace7d26ace6b26ace6626ace378dcd6b38de3135ace37814d6b38ddfb35ace37778d6b38ddb36cd12b38ddb368912b38ddb365d12b38ddb362d12b38ddb352d4b53ace376cd4b4dcfb27c0480 0xe0080000000000000e0341403000000016068280602c0d0500d6084341404441a0a01a20d0500c0000000582411050100000) 0xace37779b352d1d27c0480 [] (bqh 7 0x2d917b4c5eb3acc9ab39f63735ace37814d6b38ddfb35ace377b1b352d1d27c0480 0x3f01017054080000))))
noncomputable def U_21 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0x2b38ddb36cd12b38ddb368912b38ddb362d12b38ddb352d4b52d8af4ace376cd4b5198aebace376cd4b50d8ad3ace376cd4b5018af417bac5edd17b4c5eb3acc9ab3a689ab39f49ab39e09ab39989ab38de3735ace378c4d6b38de0535ace377ecd6b38ddf535ace37778d6b38ddb36cd12b38ddb368912b38ddb362d12b38ddb360512b38ddb352d4b53ace376cd4b4dd3762ace37815b352d2f62ace9a8ddb352d2d62ace668ddb352d2462baeb38ddb352d1d27c0480 0xe02804000e0581403000000702c0a0180e0581403702c10868280ae0441a0a03815c0b03414070280000000000000000b02804b0421407023f01) 0xace37779b352d4b27c0480 [] (bqh 32 0x2b38ddb3689a253ace37815b36754eb39f6376cd9b53bd05eeb17ba05edd17b4c5eb3acc9ab3a689ab3a509ab39f49ab399a3735ace378c0d6b38de0535ace377ecd6b38ddde35ace376cdb344ace376cda244ace376cd8b62d4eb38ddb362d7f53bd05eeb17b745ed317aceb326ace9a26ace7d26ace6626ace378dcd6b38de0535ace377edb352d4b27c0480 0x140101280b80a84c0df80bf0170140201600ab128542608940560942806944215098200880400003402014012210027e0200001108010084221003221002000)) 0xace376cdb36894b27c0480 [(80,0)] (ns (bqh 32 0xbc85eeb17b745ed317aceb326ace7d8dcd6b38de3035ace37814d6b38ddfb35ace37779de44ace37779d644bac5edd17b4c5eb3acc9ab39f63735ace37814d6b38ddfb35ace37778d6b38ddb36cdb353b76b38ddb36a94ed3ace376cda853bac5edd17b4c5eb3acc9ab39f63735ace37814d6b38ddfb35ace377ccd6b38ddde35ace37761b36894b27c0480 0xfc05f809a010004e020000006805f8094010004a02000000500407e140228025004a00940128025005105008a009401) 0xace377edf16cd4b27c0480 [(104,0)] (ns (bqh 32 0x2f717bac5edd17b4c5eb3acc9ab3ab49ab3a509ab39f67d35ace7d9be3744bec5eeb17b745ed317b105eb3acc9ab39f63735ace37858d6b38de0e35ace378160544ace378160244bd05ef117bac5edd17b4c5eb3acc9ab3ab49ab3a689ab39f63735ace378c0d6b38de0535ace377edfb6cd4b27c0480 0xf405e8e04406e01c04b0040000440203f010000004e02cc0400003a1b027e02fc05c06808058029c05387436069c040000) 0xaceb3ace376cd4b27c0480 [] (bqh 7 0x2eb17ba05edd17b4ed326bac5edd17b4eb3ace376cd4b27c0480 0x1e80bd011c0203d01000))))
noncomputable def U_22 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bqh 9 0x2f217bc45eebbac9af717bd05ef117bac5ee817b76ddace376cd4b27c0480 0x3d18813d188131016202cc622d037a02f42804f4040)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (ns U_0 0xace346cd4b26c0260 [] U_1) 0xaceb08dd4b27c0260 [] (ns U_2 0xba2b3991b352c0260 [] (ns U_3 0xace5b6cd4b1e80360 [(2,0)] U_4))) 0xbd2b3a5d4b27c0360 [] (ns (ns U_5 0xace496cd4b27c0460 [(6,0),(7,0),(56,0),(58,0),(119,0)] (ns U_6 0x2b38ddb362d370c40370 [] U_7)) 0x2b38ddb36054b1e80370 [] (ns U_8 0x2b38ddb352cda27c0370 [] (ns U_9 0x2b39f6376cd2d27c0370 [] U_10)))) 0x2b38ddb366d4b27c0370 [] (ns (ns (ns U_11 0x2b3a52376cd4b27c0370 [] (ns U_12 0x2d3ace377d54b27c0370 [] U_13)) 0x2b38ddb352c9f06c0470 [(129,0)] (ns U_14 0x2b38ddb352c9f1400470 [(2,0),(129,0),(141,0)] (ns U_15 0x2b38ddb352cb527c0470 [(6,0),(141,0)] U_16))) 0x2b38ddb356d4b27c0470 [(10,0),(137,0),(149,0),(177,0)] (ns (ns U_17 0x2f7ace376cd4b27c0470 [(58,0),(198,0)] (ns U_18 0x2b38ddfb6cd4b27c0570 [(6,0),(7,0),(14,0),(15,0),(17,0),(131,0),(135,0),(151,0),(157,0),(159,0),(177,0),(207,0)] U_19)) 0xace376cd4b4dc9f1e80480 [] (ns U_20 0xb76b38ddb352d1d27c0480 [] (ns U_21 0xbcad3ace376cd4b27c0480 [(244,0)] U_22)))))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem c_5 : tallB P_ U_5 = true := by decide +kernel
theorem c_6 : tallB P_ U_6 = true := by decide +kernel
theorem c_7 : tallB P_ U_7 = true := by decide +kernel
theorem c_8 : tallB P_ U_8 = true := by decide +kernel
theorem c_9 : tallB P_ U_9 = true := by decide +kernel
theorem c_10 : tallB P_ U_10 = true := by decide +kernel
theorem c_11 : tallB P_ U_11 = true := by decide +kernel
theorem c_12 : tallB P_ U_12 = true := by decide +kernel
theorem c_13 : tallB P_ U_13 = true := by decide +kernel
theorem c_14 : tallB P_ U_14 = true := by decide +kernel
theorem c_15 : tallB P_ U_15 = true := by decide +kernel
theorem c_16 : tallB P_ U_16 = true := by decide +kernel
theorem c_17 : tallB P_ U_17 = true := by decide +kernel
theorem c_18 : tallB P_ U_18 = true := by decide +kernel
theorem c_19 : tallB P_ U_19 = true := by decide +kernel
theorem c_20 : tallB P_ U_20 = true := by decide +kernel
theorem c_21 : tallB P_ U_21 = true := by decide +kernel
theorem c_22 : tallB P_ U_22 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xace346cd4b26c0260)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xaceb08dd4b27c0260)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xba2b3991b352c0260)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xace5b6cd4b1e80360)) [(2,0)] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0xbd2b3a5d4b27c0360)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0xace496cd4b27c0460)) [(6,0),(7,0),(56,0),(58,0),(119,0)] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x2b38ddb362d370c40370)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0x2b38ddb36054b1e80370)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0x2b38ddb352cda27c0370)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0x2b39f6376cd2d27c0370)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0x2b38ddb366d4b27c0370)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0x2b3a52376cd4b27c0370)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0x2d3ace377d54b27c0370)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0x2b38ddb352c9f06c0470)) [(129,0)] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0x2b38ddb352c9f1400470)) [(2,0),(129,0),(141,0)] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0x2b38ddb352cb527c0470)) [(6,0),(141,0)] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0x2b38ddb356d4b27c0470)) [(10,0),(137,0),(149,0),(177,0)] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0x2f7ace376cd4b27c0470)) [(58,0),(198,0)] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0x2b38ddfb6cd4b27c0570)) [(6,0),(7,0),(14,0),(15,0),(17,0),(131,0),(135,0),(151,0),(157,0),(159,0),(177,0),(207,0)] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xace376cd4b4dc9f1e80480)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xb76b38ddb352d1d27c0480)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0xbcad3ace376cd4b27c0480)) [(244,0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4))) s_4 (allB_nd (allB_nd c_5 s_5 (allB_nd c_6 s_6 c_7)) s_7 (allB_nd c_8 s_8 (allB_nd c_9 s_9 c_10)))) s_10 (allB_nd (allB_nd (allB_nd c_11 s_11 (allB_nd c_12 s_12 c_13)) s_13 (allB_nd c_14 s_14 (allB_nd c_15 s_15 c_16))) s_16 (allB_nd (allB_nd c_17 s_17 (allB_nd c_18 s_18 c_19)) s_19 (allB_nd c_20 s_20 (allB_nd c_21 s_21 c_22)))))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L2

namespace L2
theorem low_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2 t → 9 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 7, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L2
theorem N_2 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2 s → 9 ≤ s := fun s h => le_trans (by norm_num) (L2.low_2 s h)
theorem N_1 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 (8 + 1) := size_mono h (by omega)
  have h2 := restrict_le 5 F_1_0 (0 : Fin 6) true 8 ⟨pt 6 34, by decide +kernel⟩ ⟨pt 5 7, pt 5 0, by decide +kernel⟩ h1
  have := N_2 8 h2
  omega
namespace L2
theorem low_4 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3 t → 9 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 7, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L2
theorem N_4 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3 s → 9 ≤ s := fun s h => le_trans (by norm_num) (L2.low_4 s h)
theorem N_3 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 (8 + 1) := size_mono h (by omega)
  have h2 := restrict_le 5 F_1_1 (0 : Fin 6) true 8 ⟨pt 6 34, by decide +kernel⟩ ⟨pt 5 7, pt 5 0, by decide +kernel⟩ h1
  have := N_4 8 h2
  omega
theorem N_0 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 F7 s → 12 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 7 F7 11 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 6 F7 (0 : Fin 7) 11 ⟨pt 7 36, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 6 14, pt 6 0, by decide +kernel⟩
      | true => ⟨pt 6 14, pt 6 0, by decide +kernel⟩) h1
  cases b
  · have := N_1 s1 h2
    omega
  · have := N_3 s1 h2
    omega

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567241794373327251862192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567241794373327251862192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := N_0

end PEqualNP.Outside.V_meta_114325__k12_aux

theorem PEqualNP.Outside.V_meta_114325__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567241794373327251862192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567241794373327251862192128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114325__k12_aux.upper, PEqualNP.Outside.V_meta_114325__k12_aux.lower⟩
