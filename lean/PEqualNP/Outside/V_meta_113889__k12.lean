import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113889__k12_aux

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

def F7 : BFn 7 := (fun x : Fin 7 → Bool => (340282360186482918994684080452381179904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def F_1_0 : BFn 6 := fun y => F7 (ins (0 : Fin 7) false y)
def F_1_1 : BFn 6 := fun y => F7 (ins (0 : Fin 7) true y)
def F_2_0 : BFn 5 := fun y => F_1_0 (ins (0 : Fin 6) false y)
def F_2_1 : BFn 5 := fun y => F_1_0 (ins (0 : Fin 6) true y)
def F_3_0 : BFn 5 := fun y => F_1_1 (ins (0 : Fin 6) false y)
def F_3_1 : BFn 5 := fun y => F_1_1 (ins (0 : Fin 6) true y)

namespace L2

noncomputable def L_ : List ℕ := [5,6,7,10,11,12,13,14,17,18,19,22,26,28,30]
noncomputable def M_ : ℕ := 32767
noncomputable def Y_ : ℕ := 31936
noncomputable def XS_ : List ℕ := [1365,24222,26855,28920,32512]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000,0x80000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000),(0x200000018000000e00000078000003e000001f00000078000001c8000026600001930000061800001ac000007e000001500000,0x7fff),(0xf,0x1a4),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe),(0xf,0xe)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,31936),(1,31936),(2,31936),(3,31936),(4,31936),(5,31936),(8,31936),(9,31936)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x7ffffffdfff7ffc7ff7ffcfff83fefffbaff5ffeabfcf7f98ff0dfe03fb0ff55fea1fd17fa0ff40fe31fc53f83ff01fe01fbfff7f7ef8fdcffb7ff6f7ebefd3df803efffdf8fbcff557e807bebf5ffebebd77faaaf401e3ffc7f78f8f1cfe383c0077f8ebfbd7e3aeef555ea01d3f3a7c71f9e3f1c3ff87ef0f8e1e1c3a387070d8e151c2638287000dfcfb7df6f3edd7daabb40367bece7d3cfa3ff47be8e7d1cda397471e8e2d1c1a31f4516886d08ba0032fae555c1e183970706000bfbf7e7efcf5f55be017bfef6fdedebd3f7a7af4e5e9abd317a5af475e8abd0d7a02f0a5e00bbbf727ad45589ead315776aec5555a9bb5372a6c549ca93143e286c5098a0013a1a6ebcdc79aab335e66b4cc7998d325a64348e7918f231a44348008bab1252040377966d2bd9d2baa55543fe8585080206140c08080f8f97ff2eba5c60b80169e2c30557490410f820303ffc7ab8f071e003a787030d571404239c40387000bfe177c2ae85570aaa15502a885500a8a15042a005140a201414280049e08aa11502280445082810000a08101020003fc07c00e701540278030805500a0011402000180020001c00300050008000c0010000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 15 i)) 32767
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 8) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 255)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 8 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (s : ℕ) (h : List (ℕ × ℕ)) (r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := BinaryTree.node (sk s, up (sk s), h) l r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) × List ℕ
  | 0, _, l => (BinaryTree.nil, l)
  | _ + 1, 0, l => (BinaryTree.nil, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BinaryTree.node (c, up c, []) L R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xaf8f23c1857a32a49423a88e7032cf856e32cf8f6432c6946132cfa55632c6a8532741cf94632441cfa8552341cf946132cfa8531b41cf946132cfa85332cfa8521a41cf94601941cfa8511841cfa49432cfa88e32cf946132cfa85332cfa8521741cf946132cfa8531641cf94630b41cfa8550a0250cf946531cf986131cfa85831cfa85731cfad530140) 0xa59a7a270250 [] (bq 32 0xcfb2947c41e2a823cfa59b32e2b09432cfb08f32cfc2857a41b1a823a89c947041cf857a6f41cfcc23c6a89432cf8f7a6a41cf947a6941cfa8946741cfa8946641cfae23cf999432cf946632cf94646141cfcba832c6a89432cfa57a5d41cfa87a5c41cfa8945a41cfa8945941cf94615641cfaea832cfa89932cfa86432cfa85a32cfa8565341cfb67a270250)) 0xcfa89d7c0250 [] (ns (bq 32 0xcfa8945d42cfa89433cfa88333cfa87a5342cf946133cfa853271751cfa894831651cfa89d33cfb2947a42cfa8946442cfa8945642cf9460170b51cfa89d33cfb2947a42cfa8946442cfa8945642cfa851170a0360cfa856270450d8cf23cfbca85641cfa85632cfa84b32cf56342741cf946132cfa85332d8a8511741a856271241cfa8560b0350cfa89832cfad948341cfa89d32cfb2947d0250) 0xcf947a61170360 [] (ns (bq 32 0xcfa87a512351cfa8947a2251cfa8947a2151cfa8947d42cfa8947c42cf947a6142cfa87a531d51cfa894271c51ddcfa89442cfa8948342cfa8947d42cf15c6a8947a42cfa8946042cfa894511b51ddcfa89442cfa8948342cfa8947c42cf15c6a89433cfa8937a42cfa8946042cfa894511a51cfa8947a1951cfa8947a1851e1cfa89442cfa8948342cfa8947d42cfa8947c42cfa8946a42cfa89433cf948361170360) 0xcfa89473230360 [] (bq 32 0xcfa8945e42e3cfa833cfa89433cfa8855642cfa89d33cfa8945542cfa87a5442cfce24cfcda833cfa87d33cfa87a33cfa8705342cfa87c33cfa87a5242cfcba833c6a89433cfa57a5142cfa8944e42cfa8943c42cf947a3842cfa8943242cfa87a2e2751cfa8947a2651cfa8947a2551cfb224cfa89433cfa88f7a42cfa8947742cf947a602451cfa89d33cfa824cfa5947a230360)))) 0xcf8f7a60270360 [] (ns (ns (bq 32 0xcfa89433cfa88f7742cfa8947642cfa8947542cfa8947442cfa824cfa5947342cfa8947242e115dd15dc15db15c7a824a8a29433a8948c7042cfa8946e42cf857a6c42cfa8946b42e5cf24cfa89433cf94856442cfb224cfa8946342cf947a6242cfce24cfcd9433cf947d33cf947c33cf947a33cf94706142cfcc24c6a89460270360) 0xcfa89478270360 [] (bq 32 0xda15d515d415d015cf15c615c1a824cfa724cfa624cfa524cfa424e2a09433cf15c6a89333cfa89233cfa89133cfa89033cfba24cfb824cfb324cfa824cfa08f33cfa88e33e2a824cfa58a33cfc524cfba24cfb924cfb824cfb724cfb5857a42cfa89479270360)) 0xcfab947a270360 [] (ns (bq 32 0xcfa8947a3051cfa8947a2a51cfa8947a2951cfa8947a2851cfc7b7a842cfc7b833cfca24cfc924cfc724dd15c7c6a89442c6a8948342cfa8947d42cfa8947c42cfa8947b42e2cfba33e3cfb833e5cfb733cfc324cfb7a833cfba24cfb7a533cfa59e33cfa89d33e3a89a33cfa89833cfa89733cfc424cfb824cfb224e5af24cfad947a270360) 0xcfa8947a3a0360 [] (ns (bq 32 0xcfb294837a51b0a824a89b947a7051cfa8947a6f51cfce24cfcda89442e5cf24cfa89433cf94857a42cfa894706a51cfa8947a6851d8cfa89442cfa8948342cfa8946a6451cfb324cf9e947a42cf947a6a6151cfce24cfcda89442e3cfa833cfa89433cfa8857a42cfa894705d51cfa8947a5b51d8cfa89442cfa8948342cfa8945d5651cfb3a833cfa89e7a42cfa87a5d5351cfa8947a4f51cfa8947a480360) 0xcfa89d837a0360 [] (bq 3 0xcfa8948842cfa89b33cfb094857a0360)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bq 32 0xcfa8947a1b51cfa8947a1a51cfa8948342d8a8947a42cfa851271751bca8947a42a89e24a8947a33a87a5133a8944633a87a3e33947a34271251a8947a270f51cfa89e7a0b0460cfc7b0a842cfc7a89b9451cfaea833cfa899948351cfb3a833cfa89e947d51cfb3a833cfa89e947c51cfb7b0a842d8cfa89d42e3cfa89b42d8cfb233e5cfb033cfc224cfb124cfb0a833cfa89c33cfb89b947a0360) 0xcfa8947a230460 [] (ns (bq 32 0xcfa8947742cfa8947342dda8947042cfa8946442cf947a6142cfa87a5d42cfa89e33cfa89433cfa87a5642cfa87a5342d815cfa87a5142cfa87a4c42cfa89e33cfa89733d815cfa89433cfa8514642cfa87a3f42d815cfa87a33cfa8463e42cfa87a3b42cfa87a3942cf9e24d815cf947a33cf7a5133cf944633cf7a3e3442a8947a2b2751cfa8947a240460) 0xcfba857a270460 [] (bq 31 0xcfa8947a5d51cfbca87a42cfa87a5d5151cfbca8944651cfbca87a3e51cfbc947a3451cfc7a89442cfa8947d42cfa8947c42cfb7a833cfa89e33cfa89d33cfa89933cfa89733cfa89533cfb824cfb224cfae24d815d715d615d215cf15c615bb15b5a824cfa59433cfa89333cfa88f33cfa88d33cfa88c7a270460)))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xcfa8947a170b61cfb3a834cfa89e947a52cfa8947d43cfa8947a43cfa87a512752cfa8947a1d52cfa8947a170a61cfa8947a270961cfa8947a270861cfa8947a270761cfa8947a270661cfa8947a270361cfa8947a27000470cfa8947a270660cfbca8947a51cfa89e33d815cfa8947a42cfa87a5142cfa8944642cfa87a3e42cf947a342751a8947a27120560d8cf24cfbca89e42d815cfbc24bcbb24cfb0a833cfa89b9442cfbca88d7a0460) 0xcfa8947a1d0b0470 [] (bq 32 0xd8cfa89443cfa894837a52cfa89d34cfb225cfa8947a271d61cfcea8947a52cfa8947a271b61cfcda8947a52cfa8947a271a61d8cfa89443cfa894837a52ddcfa89443cfa8948343cfa8947a43cfa8946043cfa89451271761cfa8947a271661cfa8947a271561cfa8947a271461cfa8947a271361cfa8947a271261cfa8947a271161cfa8947a271061cfa8947a270f61cfa8947a270e61cfa8947a270d61cfa8947a270c61cfb3a834cfa89e947a52cfa8947c43cfa8947a43cf947a60270b0470)) 0xcfa8947a271e0470 [] (ns (bq 32 0xcfa8947a4752cfa89734cfa8947a43cfa87a514652cfa8947a4552cfa8947a4452cfa8947a4352cfa8947a4252cfa8947a4152cfa8947a4052cfa8947a3f52cfa8947a3e52cfa8947a3d52cfa8947a3b52cfa8947a3952cfa8947a3752cfa8947a3652cfa8947a3552cfa8947a3452cfa8947a3352cfa8947a3152cfa8947a2f52cfa8947a2d52cfa8947a2c52cfa8947a2b52cfa8947a272761e5cfa8947a52cfa8947a272461e3cfa8947a52cfa8947a272361cfa8947a272061cfa8947a271f0470) 0xcfa8947a49270470 [] (ns (bq 32 0xcfa825a8a09434a8948a7a7052cfa8947a6d52cfa8947a6c52cfa8947a6a52cfb3a89443cfa8947a6452cfa89434cf94837a6152cfce25cfcda89443e5cf25cfa89434cf94857a43cfa894706052cfa8947a5f52cfa8947a5d52cfa89e9443cfa8947a5652cfa89434cfa8837a5352cfce25cfcda89443e3cfa834cfa89434cfa8857a43cfa894705152cfa8947a5052cfa8947a4d52cfa8947a4c52cfa8947a4a270470) 0xd8a8947a70270470 [] (bq 28 0xcfa8948943cfa8948743cfa8948643cfbaa834cfa89e34cfba25cfb325cfa825cfa09434cfa88a8543cfa8948443cfa8948343cfa8948243cfa8948143cfa8948043cfa8947f43cfa8947e43cfa8947d43cfa8947c43cfa8947a7a52e5cfa89443cfa8947a7752e3cfa89443cfa8947a7352cfa8947a7152ddcfa89443cfa8948343dda8947a70270470))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xcfaf25cfae25cfac25cfaa25cfa925cfa8a834e3cf25cfa8a534cfa8a334cfa8a234cfa8a134e5cf25cfa8a034cfa89f34cfa89e34cfa89d34cfa89b34cfa89a34cfa89934cfa89734cfa89634cfa89534cfa8949443cfcda834cfa8949343e5cfa834cfa8948f43cfa8948d43cfa8948c43cfa8948b43e3cfa834cfb8948a7a270470) 0xcfb0a8947a270470 [] (bq 32 0xd916d816d716d616d316d216d116cfcf25cfce25cfcd25cfcc25cfcb25cfc825cfc725cf16ce16cdc625cfc525cfc025cfbf25cfbe25cfbd25cfbc25cfbb25cfba25cfb925cfb825cfb725cfb525cfb425cfb325cfb2a8947a270470)) 0xdbcfa8947a270470 [] (ns (bq 32 0xd8cfb3a843cfb0a8a043d8cfa89e9452cfa89b948a52cfb3a834cfa89e94837a61cfa8947a6a6061cfa8947a5d5161ddcfce34ddcfcda843cfc7a8a09452cfc7a8948a52cfce25cfcda8948352e3cfbaa843cfb7a8a043e3cfa89e43e5cfba34e5cfb334e816e716e616e516e416e316e216e116e016df16de16dd16dccfa8947a270470) 0xcfa8947a270a0570 [] (bq 27 0xdd16d816cfcf25cfce25cfcd25cfbc25cfba25cfb325cfa8a834cfa8a034cfa89e34cfa8949443cfa8948a43cfa8948543cfa8948343cfa8947a7a52cfa8947a7052cfa8947a6052cfa8947a5152cfa8947a4652cfa8947a3e52cfa8947a3452cfa8947a272761cfa8947a271d61cfa8947a271761cfa8947a271261cfa8947a270b0570)))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 1 0xe5cfa8947a270570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0xcfa89b947a0360 [] U_1) 0xcfa8947a6a0460 [] (ns U_2 0xcfa8948a7a270470 [] (ns U_3 0xe3cfa8947a270570 [] U_4)))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xcfa89b947a0360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xcfa8947a6a0460)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xcfa8948a7a270470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xe3cfa8947a270570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4)))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L2

namespace L3

noncomputable def L_ : List ℕ := [1,2,4,7,9,10,12,13,14,15,16,17,18,19,20,23,24,26,30]
noncomputable def M_ : ℕ := 524287
noncomputable def Y_ : ℕ := 451456
noncomputable def XS_ : List ℕ := [43673,439082,312268,459760,523264]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x20000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000,0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000),(0x2000000001800000000c000000006800000003600000001b80000000dc00000002e00000000700000000788000000ac6000000723800000301c000000a4e0000001b70000001ff8000002b6c000000c92000000,0x7ffff),(0x13,0x2ac),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,451456),(1,451456),(2,451456),(3,451456),(4,451456),(5,451456),(6,451456),(10,451456),(11,451456),(12,451456),(16,451456)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x7ffffffff9fffebfffcffff0fffddfff77ffe67ffc0fff77ffcabff907ff08ffe01ffa67ff487fe88ffd01ff823ff007fd6fffacdff357fe48ffc33ff823ff03ffe01ffc00feeddfd003f9ff7f000fd7fbfafc3f54cfe800fafddf0ff3e1f87c3ccf8001efcefddfdfb3faf67e1eccabd8007abf9f57e1eaee7d54cfa800f47f1e8fc3c1fc783f0efaefd77dfabfff57f6eaacdd5003a7faf4ff0e8fe9d0fd39ff9f2bf1e1fe3c2fc781fff03f6e07ebc0fcf81f8703e0e07a1c0f0381d870320e0521c058380006ff2fdf801befff7c006f72ede7ddbcf3379d56f32ede655bc00361f66c3ccd7777aecab5d4ceb800d67ffacfab59ddeb3bad6755accef5997eb32ad6651acc8359846b300d6411ac4ab58916b000d5773aaec3554cea3b8d4761a8ea351d06a328d4641a0ca3199163122c224580fc301f0603c0c076180e83019060000b9fbb3ff3e75eecebcc9d7333aa6674004e3cc987ff30f7261e7cc3cc9879130f0261c44c308985113000255eccab999553328c2241e448388906112000221e6443c4883891051201e8403c08060100001fe1fbfc0077d76eaae5be7bb3fff67866cf0018a11303f0600608cca918111fcdf3ddba7ba64d74c94fff299aa53000a22210c11201a03fffc7f4f8fc0f1f8003ba74754e8c3cc180182c02855ff8abbb155762aa7c554c8aa98155202aa2455440aa80154102a26454488a8091500028a64514c0a290145102882050000829810510208204000054060980a10f30206203c03055320aa441448828110112200ffc01f8003cc0065400a640148002800040000598006a800330001e0001c000300005000080000c000100000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 19 i)) 524287
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 9) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 511)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 9 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (s : ℕ) (h : List (ℕ × ℕ)) (r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := BinaryTree.node (sk s, up (sk s), h) l r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) × List ℕ
  | 0, _, l => (BinaryTree.nil, l)
  | _ + 1, 0, l => (BinaryTree.nil, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BinaryTree.node (c, up c, []) L R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xe45aa18c9f8f22378ad50864e44411b91087b32721ece06c41723352864e44a22cd482b5511b0c882e43d9b0c482e43d9c0c9447b3619391086a18a0b91066c17a0b90f66c12a0b90f26c1220b90f646e43d1b04682e43d9c0c9c87b23721e88de2793608905c87b3608505c8793819391066c06a0b90f6700120390f644e43d113c4f270317221c89c8852278a0cd80140) 0xe45aa20d80250 [] (bq 32 0x1c8b5421b03ea2e45aa50621a51722d5286c0ba8b916a943605945c8b54a1b02aa2e45aa50e084e467a50cdc8b5421b109c879360881aa2e45aa7ce082f267a50d882e43d9b0440350722d54a64e4539ecea82e45aa9ce682e45aa7cc9c8b54c193916a973278ad52864e45aa2cc9c8b5237227c8dc8943d9c105c8ca4f993919e98327233d2e64f26f11bf1ba46f167a50c9c8d3235aa891664e44a228d80250)) 0x1c8cf4a1b03e0360 [] (ns (bq 32 0x3916a94360b145c8b54a1b054a2e45aa50d82951722d53066e45aa5ccde2b54a19b91287b3609d45c8b54a1b04ca2e45aa7ccdc8b54c19b916a9433722d4f26c12a8b916a943609145c8b54a1c109c8b54f99b916a9733722d4916aa24a19b91287d33722d4f26c11a8b916a9f38213916a9f33722d53066e45aa5ccde2b54a19b916a8b33722d491c89f2472250f66c42721ecd8311128b916a9f3608545c8b54a1c03e0360) 0x1c8b5489b05a0360 [] (bq 32 0x1c8da247236491c8d024722d491c8ad4a19b916a923372250f26a42722d5286942722d54e68427c2d491c8b24a199096aa23617d09c8b54a17509c8c124722d5285c42722d5285b42722852866e4421b0b084b54a1b0a884e44a1b09884e45a9b09484e45aa50703151722d5286c1828b919e48f115722d52866e45aa48cdc8943c9b109c8b54a1a85ea2e45aa50d82e51722d491c8b24a1b05a0360))) 0x1c8b54a1ac620360 [] (ns (ns (bq 32 0x722c4916aab245aaa4916aa24a19b916a9333722d52466e45a92391649133722d52066e45aa38cdc8b54699bd56a8c337e39091c8b54219b919e48e45aa0ccdc8b54099b916a803372250fc66e41551250fa66e44a1f0cdc8d4247229c91c898247225091c88c3d99b912e48e44a1e8cdc8d3245aa8891e2943c9b0620360) 0x1c8b24a1b0620360 [] (bq 32 0xe45aa5ccdc8b54b19b916a95337237891c8d9247e35c91c8cf247232891c8c8247230491c8c024722fc91c8be24722f091c8bb24722e891c8b824722dc91c8b624798abc455de2aed15748ab9c55ca2ae415710ab8055b8b524722d091c8b34a1b0620360)) 0x1c8b54c1b0620360 [] (ns (bq 32 0xf25aa50e284e45aa7ce06c51722d5287533a8b916aa733722d52866e45aa30d86451722d5286c31a8b916a9f3618945c8cd4a19b91288b3616145c8b54a1b0a4a2e45aa50d84651722d5286c22a8b916a94360e945c8b54a1b072a2e45aa50d83451722d5286c19a8b916a94360c945c8b55025109c8b54f99b916a9433722d4f27042722d5286d42722d55066e45aa94cdc8b55219b91b248e45aa8ccdecb5245aa8d4466b55127ccdc8b54c9b0620360) 0x1c8b54a1c8d80360 [] (ns (bq 32 0xe45aa9d3e7551793916a66e45aa7d2870517232d6a9f42723416a9842723416a97427e3c9a066f27233ccdf8e46699b91ba48f168123919c48e466ad4cdc8cf4fa5109c8d45a99b916aa7337e39091c8b54a19b916a8c45a13916a9444a13c9c8b533722d53e66e45aa2d0884e468250cdc894459ed09c8b54c19b916a973378ad52866e44a1ecea84e45aa50e684e45aa8ccdc8d94a1c8d80360) 0x1286c1e0c4240460 [] (bq 11 0x3916a94360b545e4b54a1b04ea2e45aa50d82551722d5286c11a8b916a9f3621390f26c188894586b54a1b1096a94244a1e4d866b54a13ccd6a6c218c4240460)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x1c8b54c19b916a97337236491c8cf247230491f02af115720ab5d6a48e459123916048e457922d5449433722d52466e45aa44cdecb54619b916a843372250fa66e44a1eccdc8943c9b109c8b54a1a909c8b54a19b91287927a1391286c24213918248e45a92390f26c33722d49e434272250d866e44a13ccdc86c218f109c894360d8620460) 0x1c8b5519b0620460 [] (bq 32 0x3912879360c549c8b54a1b04ea4e45aa50d82206b0b916a94360c418c2e45aa50d83105b0b916a94360c414c2e45aa50d83104b0b916a94360c410c2e45aa50d83103b0b916a94360c4000470722d5286c1881981c8c35aa50d8a2e45aa50cdc8943c9b109c8b54a13d09c8b53610d09c894360f062a2b54a1b0621202b03919a48e461ad52884e45aa511684e461a50cdc894459e509c8b54a1c8d8a2e45aa50d864517230d6a9427a8b9186b53610d45c8c34a1b078a2e46c2d4cdc8b55325109c8b54a1d109c8b54a1c0620460)) 0x3916a94360c41a0470 [] (ns (bq 32 0x3916a94360c446c2f2722d4d1c8b54fa50d8a4e45aa50e086e45aa7cd1c8b54a1a3916a79360c444c2e45aa50d83110b0b916a94360c440c2e4682d52886e45aa50ea6c52722d52e68e45aa50d83152722d5286c13a93916a94360883ec2e45aa50d8310f30b916a94360c43ac2e45aa50d8310e30b916a94360c436c2e45aa50d8310cb0b916a94360c430c2e45aa50d8310a30b916a94360c426c2e45aa50d8310930b916a94360c422c2e45aa50d8310830b916a94360c41ec2e45aa50d8310730b91a0b54a21b916a943a9b149c8b54c1a3c56a94360c41a0470) 0x3916aa74a1b0460470 [] (bq 15 0x1c8b54a1b06ca4e45aa50d83552722d5286c188c585f8e45aa50d8a4e45aa50d83117b0be5c8b54a1b149c8b54a1b0622d61722d5286c188ad85c8b54a1b0622861793916a68e45aa7d286c527233c95c8b54a1b0622761723516a9436293916a94360c44a0470)))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe45aa50d859527236895c8d025722d495c8ad4a1a39128793621b916a943316149c8b54a1b0aea4e45aa50d85652722d5286c2aa93916a943614d49c8b54a1b0a2a4e45aa50d85052722d5286c27a93916a943613949c8b54a1b09aa4e45aa50d84b52722d5286c24a93916a943612149c8b54a1b08ea4e45aa50d844527230495c8b54a1a39128793610d49c8b54a1b084a4e45aa50d84152722d5286c20293916a94360fd49c8b54a1b07ca4e45aa50d83d52722d5286c1e293916a94360ec620470) 0x3916a9436168620470 [] (ns (bq 32 0xfc7212b916a9434722d5187943722d5287843722d5287743722d5287643722d5287543722d5287443722d5287243722d5287143722d5287043722d5286f43722d5286e43722d5286c36293f1c8b54a21b916a94361a949c8b54a1b0d0a4e45aa50d867527cb916a9443722d54668e46c92b916a94345aa51186c33293916a943619549c8b54a1b0c8a4e45aa50d86252722d5286c30a93916a943618149c8b5539a3916a9434722d5186c2fa93916a9436178620470) 0x3916aa73c9b0620470 [] (bq 32 0x722d54c68e45aa8cd1c8b5255aa9d4468e45aa84d1c8b54f9a3916a9e34722d53a68e45aa70d1c8b54d9a3916a9a34722d53068e45aa5cd1c8b54a2510df8e45a9a3916a944921be5c8b534722d5289143722d5288f437b3916a68e45aa7cd1c8b54a2310dc8b54a22d0dc8d05a9a3916a944221b916a944121b916a943fa1b916a4ae453a50fa86e45a92b913e943da1b91a8b53c9b0620470))) 0x3916aa74a1b0620470 [] (ns (bq 32 0x7235c95c8d6257235495c8d4257234c95c8d2257234495c8d0257233c95c8cd257233095c8cb257232495c8c7257231895c8c5257231095c8c3257230895c8c125722f495c8b925722d56a68f97212b916ab234722d56068e45aabcd1c8b5571a3f1c84ae45aab4d1c8b5561a3916aaa4a1b0620470) 0x391b0b54a1b0620470 [] (ns (bq 32 0xfc72368d1f8e4681a3f1e44b00167f8b3f859fa2cfc167d8b3e859f22cf8167b8b3d859ea2cf416790b3c459e02cee16760b3ac59d42ce816730b391c84ae47192b91c24ae46f92b91b64ae46d12b91b2b54a1b0620470) 0x3916aa74f9b0620470 [] (bq 16 0x1c8b54a1b0622761722d5286c1888985c8b54a1b0621f61722d5286c1884985c8b54a1b0620d02b83c9c8d05aa1b919ab556a1b91a0b54fa5149c8b54a22cf2a4f2722d4d1c8b54fa50ea6c61722d528723619985c8b54a1b0c85f61722d54e943aa93d9c8b553a1b91a8b54f9b0620470))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 24 0x3f059f22cf616790b391c84ae46d12b91a84ae46812b91864ae45aad4d1c8b5569a3916aa734722d53e68e45aa512886e45aa511886e45aa50f286e45aa50ea86e45aa50d86c52722d5286c33293916a943617d49c8b54a1b0b0a4e45aa50d84f52722d5286c21a93916a94360f0620570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0x1c8b54a1b05e0460 [] U_1) 0x3916a94360dc620470 [] (ns U_2 0x3916a94360c4620570 [] U_3))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x1c8b54a1b05e0460)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x3916a94360dc620470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x3916a94360c4620570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 c_3))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L3

namespace L5

noncomputable def L_ : List ℕ := [1,2,5,6,8,11,12,13,14,15,16,17,18,19,20,22,24,27,30]
noncomputable def M_ : ℕ := 524287
noncomputable def Y_ : ℕ := 500608
noncomputable def XS_ : List ℕ := [141989,439082,312268,459760,523264]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x20000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000,0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000),(0x2000000001800000000e000000007800000003c00000001e80000000f400000003a00000000d000000002880000008460000006638000003a1c000000f4e000000b370000002bf800000096c000000392000000,0x7ffff),(0x13,0x2ac),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,500608),(1,500608),(2,500608),(3,500608),(4,500608),(5,500608),(6,500608),(10,500608),(11,500608),(12,500608),(14,500608)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x7ffffffff9fffebfffaffff0fffddfffb7ffe67ffc0fff5fffcabff907ff08ffe01ffa97ff507fe84ffd01ff883ff007fd7bffab5ff357fe42ffc33ff81fff017fe01ffc00feef5fd003f9ff7f000fd7fbfaf33f552fe800faff5f0ff3e1f87c3ccf8001efcefde007bbfff7001edcebd9fd7b3f0f6755eccebd9957b000f07f1e0fc3a7faf3ff3e57ebcafc395d2f2aa5e5001c8fc381fff03f4e07e7c0fc381f0703c0e0741c0c83815070000dfe5fbefbf79f76f3ccde655bc00375f6eebccdd75bbaa9774006e3ecdc799b0fb361e66bbafd7655aea975c006b3ffd67d5acebf59d76b3aad6677accbf59956b328d6641acc2359806b220d6255ac42b58006abadd5719aaa9751d66a3a8d4719a8e2351946a308d06518af9715d2e2aa5c464180f8301d060320c00017f57eeeefdd7ffbafbd7556aea005cfddb9f9971f72e1ee503f0a07a14074280a84ffcf9d79b33f3665e6cc3ff987bd30f7661e7cc3cc9879130f1261e04c38c9861130a1260a44c000966152c42a4885483cc9079120f0241c648388906112000201e2403c08060100001fe1fbfc006f9eedbbd5b752b3fff67d6ecf0cd9e0032eb56556ac0fc180182feaf5d55a9ba95181122bff4575e8aadd1557a2aa5455488aa85155022a84455008a8811452a2885450428a0011152a22a44454088a111110220004054880a810110200003f9be53ffca66a94c00288a0450488608903f0201a03fffc7e078fc001a81430f3060060b32a1601413014206203c030554a0aa141442828050110a00ffc01f8003cc0065400a940142002800040000568006a800330001e0001c000300005000080000c000100000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 19 i)) 524287
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 9) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 511)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 9 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (s : ℕ) (h : List (ℕ × ℕ)) (r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := BinaryTree.node (sk s, up (sk s), h) l r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) × List ℕ
  | 0, _, l => (BinaryTree.nil, l)
  | _ + 1, 0, l => (BinaryTree.nil, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BinaryTree.node (c, up c, []) L R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0x1e0be46993317c893620b91a2c732723097c64e4612a0c9c8c24e993917c9132722f91a64e45f21cc9c8c23617505c8bc46993918446cc5f1748082e45f2307882e45f1746882e45f174c9c8be2e0cd05c8be2d8c905c8c223722f8ba64e45f170c9e0be2d8c505c8be2e8c105c8be4619391845b06a0b91845d01203917c8f31722f91c62f05f230c5c8c22e98b91845c3178308b60140) 0xe45f240d80250 [] (bq 32 0xe45f274801e51722f8d8400e28b917c9d3605d45c8be4e9b02ca2e45f274d81551722f9609d42723093a66e45f234d884e45f16c620d51792f9609d4172309506c41722f8ba3101a83917cab5420b917cb050a0b917cb05020bc9bc46f96eaf8c9e0be581939178ae4ea0b917cb432722f13a9441722f93a93417cbc97c8d417233d8e64e468b14c9c8c2541939184a132723094064f061274c9c8c223662f92864e45f244d80250)) 0x1c89d36100480360 [] (ns (bq 32 0x1c8be4e9b070a2e45f284cdc8be5019bc17c9d36213917c9d2e8d945c8be4e9b06aa2e45f2a0cdc8be5099b917c9d36213917c6c2d8d145c8be5419b917ca0337230891c82acc5f274d884e45f274be84e45f1b0b63351722f93a6c1928b918448e45f2a0cdc8be5099b917ca033782f93a66e45f250d884e45f2a0cdc8be4e99b917c6c2ea13917c5d200c545c8be541b060a2e45f2c13a84e461274cdc8be469b05c0360) 0x1c8be4e9b0720360 [] (bq 32 0xe45f274c084e415662f93a5f42722f93a5e42723457c66e45f2d4cdc8be5099b917c9d33722f92a5d42722f94066e45f274b884e45f2d0cde0be24722f13a66e461123317c6c2da1391969d33722f91a58425f274d8544272274d84a2028b917c9d360fd45c8be4e9b07ca2e45f274cdc8be4d9b109c8be4e9a47aa2e45f2c13a84f015722f891c8bc4e99b917c9a36213917c9d2d8f145c8be4e9b0760360))) 0x1c8be36188800360 [] (ns (ns (bq 32 0xe215700ab7055aa2ad315662f891c8bd24722f091c8bb247c2e13a66e45f270cdc8be4d99b917c48e45e268cdc8be4c99b917c9733722f92c66f45f254cdc8be4699b917c8c33662f90866e44e9e0cdc89d3b99b913a7636213917c9d35a13917c9d35213917c48e45c274cdc8be4d9a509c8be4e9a109c8bc4e99109c8be3618c800360) 0x1c8be4e9b0800360 [] (bq 32 0xe45f274f284e44e9f0ee84e45f274e684e45f274e484e45f274e284e45f274de84e45f274dc84e45f274da84e469123919e48e467123919a48f61566b317c66e468ae8cdc8c224662f95066e45f288cdc8be5099b917ca033722f93e66e45f278cdc8ca247230891c8bf24798abc055de2aed15748ab9855cabe4e9b0800360)) 0x1c8be4e9e8800360 [] (ns (bq 32 0x391a2be33722f93a66e45f2551284e45f2751084e45f2a10e6c517231d7c66e45f2c53a84e45f275285d51722f95c9d42722f93a942c28b917c9d3614545c8be4e9b098a2e45f274d84b51722f93a6c23a8b917c9d3611945c8be4e9b086a2e45f274d84251722f93a6c20a8b91b0cd5f21391bc48e46c123e5aebe337236891c8d85e19b9178b133722f96066e45f2accdc8be54a7509f2e45f23509c8be5823109c8be4e9f109c8be4e9ec800360) 0x1c8be4a234d80360 [] (ns (bq 32 0x1c8d8622f909f2f25f2c509e4e45f2c109f2e45f2b909c8be582a13aa2f9722f93a94517233588be42723458e66e4612f8cdc8be562a109c8c75f19b917cb150a13918ebe33722f962a042793918466e46e923c18e48e462923918848f261af8cdc8c75c99bc17cb133722f95e66e45f2b8cdc8c25427509c8d15f19b917cb533722f93a66e45f2552884e45f2752484f2722f8cdc8be54234d80360) 0x13a6c20084240460 [] (bq 11 0x722f89c4014a8b913a7e36213913a6c3372274b666e44e9388084e4361005221515f274fc6c425f274d866be4e96ccd7c9d27101097c6c200a4240460)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x7234091c8c6247230891f02af015720ab5c5598be24722f13a66e45f26ccdc8be4d19bd97c9533722f91a6c42722f93a6942722f93a6742722f93a6642722f93a5f42722f93a5d42722f93a5b42722f93a5342722f93a4e42722f93a452028b917c9d360f545c8be4e9b078a2f25f274d83651722f93a6c1a28b917c9d360cd45c8be541b109c8be2d90062a2e45f1f8d884e45f1f0cdc8be36100520460) 0x1c8d94e9b0800460 [] (bq 32 0x722f93a5b20293917c9d360d949c8be4e9b0620d61722f93a6c2003185c8be4e9b0800b61722f93a6c2002985c8be4e9b0800961722f93a6c2002185c8be4e9b0800761722f93a6c2000008e0e45f274d84003303917c9d3f1b145c8be4e9b109c8be4e96d09c8be4e93880a2e45f1b080295172274d84010a8af93a6c200480ac0e4622f8cdc8be5727509c8be4ea5109c8be4ea2509c8be4e9f8d8a2e45f2752884e45f274fc5b51722f93a7e2728b91b0be33722f9609d42722f93a7c42723357c66e45f284cdc8be501b0800460)) 0x3917c9d361001a0470 [] (ns (bq 32 0x1c8be4e9b0802d61722f93a6c200b185c8be4e9b0802b61722f93a6c200a985c8be4e9f10dc8be4e9b10dc8be4e96c802961722f93a6c200a185c8be4e9b0802761722f93a6c2009985c8be4e9b0802561722f93a6c2008d85c8be4e9b0802261722f93a6c2008585c8be4e9b0802061722f93a6c2007d85c8be4e9b0801d61722f93a6c2006d85c8be4e9b0801a61722f93a6c2006585c8be4e9b0801861722f93a6c2005185c8be4e9b0801361722f93a6c2004985c8be4e9b0801161722f93a6c2004185c8be4e9b0800f61722f93a6c2003985c8c75f1a3917cb14e9b149c8be509a3c17c9d361001a0470) 0x3917c9d360c45c0470 [] (bq 15 0xe468af93a6c52722f93a6c200cd85e4e45f1a3917ca84e9b149c8be541a391844ae45f274d886e45f1b0b64018b0b917c9d3610060c2e45f274d84017b0b918ebe34722f9629d36293917ca034722f93a6c20293917c9d360d85c0470)))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe45f274d85952723697c68e45f2c53a86e45f12b91709d3621b917c9d3221b917c9d2d96149c8be4e9b0aea4e45f274d85652722f93a6c2aa93917c9d3614d49c8be4e9b0a4a4e45f274d85052722f93a6c27a93917c9d3613949c8be4e9b09aa4e45f274d84952722f93a6c24293917c9d3611549c8be4e9b088a4e45f274d8402030bf1c8be4e9b149c8be4e9b0803d617cb917c9d36293917c9d3610078c2e45f274d8401d30b917c9d361006ec2f2722f8d1c8be54274d8a4e45f2c13a86e45f274d8401b30b917cb54e9b0680470) 0x3917c9d36168800470 [] (ns (bq 32 0x391a2be34722f93a68e45f2550886e45f2750686e45f2750486e45f2750286e45f2750086e45f274fe86e45f274fc86e45f274fa86e45f274f886e45f274ea86e45f274e886e45f274e086e45f274d86c527e3917c9d43722f93a6c34a93917c9d3619d49c8be4e9b0cca4e45f274d865527cb917c9d43722f93a6c32293917c9d3618549c8d15f2750dc8be4e9b0bea4e45f2a13a86e45f274d85d527cb917c9d43723457c68e45f2d4d1c8be4e9a3917c953616c800470) 0x3917c9d429b0800470 [] (bq 32 0x1c8be589a3917cb034722f95c68e45f2b4d1c8be561a3917caa34722f95068e45f29cd1c8be531a3917ca534722f94868e45f28cd1c8be509a3917ca034722f93a9d437e3917c68e45f2753686f9722f8d1c8be4ea690dc8be4ea610dece45f1a3917ca834722f8957cb84ea550dc8be4ea510dc8be589a3917c9d46a1b917c9d45a1b917c9d4521b917c9d44a1b917c9d43a1b917c9d431b0800470))) 0x3917cb24e9b0800470 [] (ns (bq 32 0xe46c92b91b04ae46b92b91ac4ae46a12b91a24ae46812b919a4ae41668b3095c8cb257232495c8c8257231c95c8c6257231095c8c3257230895c8c1257230095c8be5f1a3e5c84ae45f2f0d1c8be5d1a3917cb9347e39095c8be5c1a3917cb734722f96c68e45f2d4d1c8be5a1a3917cb34e9b0800470) 0x391b4be4e9b0800470 [] (ns (bq 32 0xe466af97086e468af8d1c8be5aaa10dc8d1639a3e5e44b00167f8b3f859fa2cfc167d8b3e859f22cf8167b8b3d859ea2cf416790b3c459e02cee16760b3ac59d42ce816738b391c84ae47192b91c24ae46f92b91b6be4e9b0800470) 0x3d9c8d15f1b0800470 [] (bq 16 0x722f93a6c200b985c8be4e9b0802961722f93a6c2008585c8be4e9b0801261722f93a6c200340ae0f27231d7c86e4622f97086f2722f96286e463af8d1c8be58aa13aa4e45f27512843630b917cae4e9b0c8c2e45f275286c2db0be5c8da5f21b91b0be5c21be5c8be58a74800470))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 24 0xfc167c8b3d859e42ce47212b91b44ae46892b918e4ae45f2f8d1c8be5c1a3917cb534722f96268e45f2a0d1c8be4ea750dc8be4ea550dc8be4ea110dc8be4e9f90dc8be4e9b0d8a4e45f274d86452722f93a6c2da93917c9d3616149c8be4e9b09ca4e45f274d8402030b917c9d361006c0570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0x1c8be2d900520460 [] U_1) 0x3917c9d36100680470 [] (ns U_2 0x3917c9d36100620570 [] U_3))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x1c8be2d900520460)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x3917c9d36100680470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x3917c9d36100620570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 c_3))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L5

namespace L6

noncomputable def L_ : List ℕ := [2,7,8,9,10,11,12,13,14,15,17,18,19,21,22,24,26,27,28]
noncomputable def M_ : ℕ := 524287
noncomputable def Y_ : ℕ := 521088
noncomputable def XS_ : List ℕ := [145066,219955,287682,492540,523264]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x20000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000,0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000),(0x2000000001800000000e000000007800000003e00000001f80000000fe00000003f00000000f800000003c80000008e6000000633800000189c00000060e00000019700000006f80000001ec000000052000000,0x7ffff),(0x13,0x2ac),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,521088),(1,521088),(2,521088),(3,521088),(4,521088),(5,521088),(6,521088),(10,521088),(11,521088)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x7ffffffffdffff3fff9fffeafff85fff03ffddfff33ffe61ffc0bff807feaaffd51ffa0bff407fe22ffaabff333fe1effc03ff803ff003fdffffb33ff001fdffbfb557f400fc7fdf8ff3f1e17e3c0fc001f75f7edfffdbfcfb777f6ddfed99fd800f97fbf0ffbe1fe7bcfdf6ffdedff3dbdd7b6aaf6801e9ff3d1ff7a3fcf3ffbe4ffbc9fe783fff07fbe0ff3c1f8783e8f0781e0ee3c198782a8f0001dffefbdf9f7bc2ef767deccfbc00763f2ec785d6fcfad99f03f0d6dddadaab3bf5677c2cef559daab3a00673e2ce78598fab31e1637eac6d5580fa2feabdedddbd7af72ffee4aadc800b07f960f52c0aa4fccf9cf9d38f1a53ffca4cc9480120332402247fc38c7ff18f0e31e1463c08c70518c0a314146000887851050211e1420c08078100001fe1fbdf3f7b67ef6cdddf5fbb6be73ffee70f5ce00383fc70078dfeedbf99b7eaa6f800deeedbdd9b7b336ef74d6ffdadddb5bb36b67ed6ccdad9935b306b644d6c09ad8035a226b262d6445ac003533268664cdee99b55333b263666c6cc58c18b13ba62664c4cc181dc3033060000adab93f55a77aa4ed549ce8939c1253aa4a64494c091bffa37bb46f548dafd1b55a36aa46d508da891b412368046c448d2a11a4423400465548ca891941222aa42d5485aa10a14213334264484aa90954212a242444840010154202204000062054ac8994911108181fffc3e0187c000c78418e08300105b330b6061600c240084302080000daa81b410348a0680409220120002282040000700401ff803fc0078400ccc0180002aa005000080800aa800cc0007a0001c000300005000080000c000100000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 19 i)) 524287
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 8) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 255)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 8 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) (s : ℕ) (h : List (ℕ × ℕ)) (r : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ))) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := BinaryTree.node (sk s, up (sk s), h) l r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) × List ℕ
  | 0, _, l => (BinaryTree.nil, l)
  | _ + 1, 0, l => (BinaryTree.nil, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BinaryTree.node (c, up c, []) L R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xe6c2ac6a42e6c28d5742e6c28d4b42e6c22f1c1451ddccc26a41ddd5c24441e6c22f220350e6c2a732e6c58d7641e6c2ac7141e6c28d5c41e6c28d5841e6c68d5541e6c2b85041e6c28d4e41e6c28d4c41e6dc6a4441e6be8d32e6c28b2f41e6c6c232e6c2a832e6c25732e6c24e32e6c24b32e6c23a32e6c23232e6c22f32e6c22e2241e6c2391c41e6c24a140250e6c24d31e6c5220140) 0xe6c28d6a180360 [] (bq 32 0xf5e6c28d42e6c28d7642e6c28d7142e6c28d6d42e6c28d5e42e6c28d5542e6c28d502f51e6c28d762e51e6c28d5742e6c28d4b2d51e6c28d442951e6c26a442351e6cfc233e6c2ad6a42e6c26a5042e6d9c233e6c2b933e6c27133e6c26a33e6c2614442e6c26a3c42e6c28d33e6c27633e6c26a33e6c2442f2251e6c28d442051e6c28d441f51e6c2b84442e6c28d3a42e6c28d321c51e6c28d6a1a51e6c28d6a190360)) 0xe6c28d6a300360 [] (ns (bq 32 0xe6c28d5642e6c28d4b42e6c28d4a4451e6c28d33e6c28c6a42e6c28d684351e6c28d6a4251e6c224e6bf8d6a42e6c28d664151e6c28d6a4051e6c28d6a3e51e6c28d6a3d51e6c28d7142e6c28d6d3c51e6c28d6a3b51f4e6c28d42e6c28d7642e6c28d7142e6c28d6a42e6c28d543a51e6c28d6a3951e6c28d6a3751e6c28d6a3651e6c28d443451e6c28d443351f4e6c28d42e6c28d7642e6c28d6d42e6c28d6a42e6c28d543251e6c28d6a310360) 0xe6c28d57440360 [] (bq 32 0xe315e0c224e6c124e6c024e6bf24e6be24f6bb24e69b24e69a8d33e6df24e6de24e6c224e6bb8c33e6c28b33e6bf8833e6df24e6de24e6dd24e6db8333e68d786a42e6c28d6942e6c28d33e6c28c6842e6c28d6742e6c224e6bf8d6642e6c28d6542e6c28d6342e6c28d6242e6c28d6042e6c28d5b42e6c28d5a440360))) 0xe6c28d6a440360 [] (ns (ns (bq 32 0xe6d5c233e6c2b733e6de24e6c2b633e6c2b18d42e6c28d7f42e6c28d7e42e6c28d7242e6c28d7142e6c28d7042e6c28d6d42e6c28d6c42e6c28d6b42f6e6df33f7e6de33fae6dd33e6ddc233e6df24e6ddbf33e6c2b333e6c2a733e6c2a533e6c29633e6c28e33e6de24e6d124e6c824e6c524e6c324f115ed15e7c28d6a440360) 0xe6d7c28d440360 [] (bq 32 0xe6cd24e6ccc233e6c2ae33e6c2ab33e6de24e6c2aa33e6c2a38d42e6c28d7c42e6c28d6f6a51e6d9c233e6c2b98d42e6c28d6a42e6c28d615e51e6c28d6a5d51f0e6c28d42e6c28d7642e6c28d5e5751e6c28d6a5251e6d9c233e6c2b98d42e6c28d6a42e6c28d615051e6c28d6a4f51f0e6c28d42e6c28d7642e6c28d504b51e6c28d6a4851e6c28d6a4751e6c28d6a4651e6c28d6a4551e6ddd5c242e6e4c28d440360)) 0xe6e1c28d6a0360 [] (ns (bq 32 0xe6c28d4b4451e6c28d6a4351e6c28d6a4151e6c28d6a3a51e6c28d6a3251e6c28d762f51bb8d6a442d51c28d6a442651e69d8d6a42e6948d33e815e615bb8d24e67a6a442551e6c26a442251e68d6a441e51c29d8d6a42c2948d33c28d24c27a6a338d6a5444428d6a44251151c28d6a44100460e6d5ccc242e6c2b6aa8d51e6c6c233e6c2a88d7651e6cfc233e6c2ad8d7151e6cfc233e6c2ad8d6d51e6ddccc26a0360) 0xe67a6a54440460 [] (bq 1 0xbb8d6a54440460))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe6c224c2bb948d42e6c2947a42e6c28d7142e6c28d6d42e6ddc233ddc2bb33e6de24e6ce24e6ca24f215ee15e815e615db15d415cbc224e6bf24e6bd24e6bc24c2bb24e6b024e6988d33e6c28c33e6df8333e6c224c2bb7a6a42e6c28d6842e6c28d6642e6c28d5742e68d6a5542e6948d54440460) 0xe6ca948d440460 [] (bq 32 0xe6c28d6a440d61e6c28d6a440c61e6c28d6a440b61e6c28d6a440a61e6c28d6a440961e6c28d6a440861e6c28d6a440761e6c28d6a440261e6c28d6a44000470e6c28d6a440660e6c29d8d6a51e6c2948d42e6c224c2bb8d33e6c27a6a42e68d6a544451e68d6a442551c28d6a44110560e6c29d948d51e6ccc233ccc2bb33e6c2aa33e6c224c2bb9d8d42e6c29d7a6a51e6c28d6a5e51e69d8d6a42e68d6a5e5451e6c28d6a5051e6d5c233d5c2bb33e6c2b68d440460)) 0xe6c28d6a440e0470 [] (ns (bq 32 0xe6c28d6a442861e6c28d6a442761e6c28d6a442661e6c28d6a442561e6c28d6a442461e6c28d34e6c2766a442261e6c28d6a442161e6c28d6a441e61e6c28d6a441d61e6c28d6a5052e6d9c234e6c2b98d43e6c28d6a43e6c28d614452e6c28d442f1c61e6c28d6a441b61e6c28d6a441761e6c28d6a441661e6c28d6a441561e6cfc234e6c2ad8d6a52e6c28d7143e6c28d6a4452e6c28d6a3c52e6c28d6a2f52e6c26a441c1461e6c28d6a441361e6c28d6a441261e6c28d6a441161e6c28d6a441061e6c28d6a440f0470) 0xe6c28d6a442a0470 [] (bq 13 0xf4e6c28d43e6c28d7643e6c28d6a43e6c28d54442f61e6c28d6a442e61e6cfc234e6c2ad8d6a52e6c28d6d43e6c28d6a4452e6c28d6a3c52e6c28d6a2f2d61e6c28d6a442c61e6c28d6a442b0470)))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe6c28d6a5f52e6c28d6a5e52e6c28d6a5952e6cfc28d43e6c28d6a5752e6c28d6a5552e6d9c234e6c2b98d43e6c28d6a43e6c28d615452e6c28d6a5352e6c28d6a5152e6c28d6a5052e6c2ad8d43e6c28d6a4b52e6c28d6a4952e6c28d6a444461fae6c28d6a52e6c28d6a444361f7e6c28d6a52e6c28d6a444161e6c28d6a443f61f0e6c28d43e6c28d766a52e6c28d6a443c61e6c2b98d6a52e6c28d6a443a61e6c28d6a443861e6c28d6a443561e6d9c28d6a52e6c28d6a443261f0e6c28d6a2f0470) 0xe6c28d6a61440470 [] (ns (bq 32 0xe6c28d8743e6c28d8643e6c28d8543e6c28d8443e6dfc234e6df25e6c225e6bb8d34e6c2888343e6c28d8243e6c28d8143e6c28d8043e6c28d7d43e6c28d7b43e6c28d7a43e6c28d7943e6c28d7743e6c28d7643e6c28d7543e6c28d7443e6c28d7343e6c28d7143e6c28d6e43e6c28d6d43e6c28d6a6a52fae6c28d43e6c28d6a6852f7e6c28d43e6c28d6a6652e6c28d6a6452f4e6c28d43e6c28d7661440470) 0xe6c28d886a440470 [] (bq 32 0xe6c2af34e6c2ad34e6c2ac34e6c2aa34e6c2a934e6c2a834e6c2a634e6c2a434e6c2a234e6c2a134e6c2a034e6c29f34e6c29e34e6c29d34e6c29c34e6c29934e6c29834e6c29734e6c29534e6c29434e6c29334e6c29234e6c29134e6c29034e6c28f34e6c28d8d43fae6c234e6c28d8c43e6c28d8a43e6c28d8943f7e6c234e6de8d886a440470))) 0xe6c2b08d6a440470 [] (ns (bq 32 0xe6da25e6d925e6d825e6d625e6d525e6d425e6d325e6d225e6d025e6cf25e6ce25e6cc25e6cb25e6ca25e6c925e6c725e6c625e6c425e6c2c234f7e625e6c2bf34e6c2bd34e6c2bc34fae625e6c2bb34e6c2ba34e6c2b934e6c2b834e6c2b634e6c2b534e6c2b434e6c2b28d6a440470) 0xe6dbc28d6a440470 [] (ns (bq 32 0xf4e6c2b98d52e6c2b68d8852e6d9c234e6c2b98d7652f7e6dfc243e6ddc2bb43fae6df34fc16fb16fa16f916f816f716f616f516f416f316f216f016ef16ee16ec16eb16ea16e916e816e6e625e6e525e6e225e6df25e6de25e6ddc28d6a440470) 0xe6d5c2bb8d440470 [] (bq 14 0xe6c28d6a442f61e6c28d6a442d61e6c28d6a442561e6c28d6a441c61e6c28d6a441461e6c28d6a44110570f0e6cfc243e6ccc2bb43f0e6c2ad8d52e6c2aa8d8852e6cfc234e6c2ad8d766a61e6c28d6a5e5461f4e6d9c28d440470))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 23 0xfa16f716f416f016e6e625e6df25e6d925e6cf25e6c2c234e6c2bb34e6c2b934e6c2ad34e6c29d34e6c29434e6c28d8d43e6c28d8843e6c28d8343e6c28d7a43e6c28d7643e6c28d6a6a52e6c28d6a6152e6c28d6a5452e6c28d6a44440570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0xe68d6a54440460 [] U_1) 0xe6c28d766a2f0470 [] (ns U_2 0xe6c28d6a443c0570 [] U_3))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xe68d6a54440460)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xe6c28d766a2f0470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xe6c28d6a443c0570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 c_3))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L6

namespace L2
theorem low_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_0 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 13, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L2
theorem N_2 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_0 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L2.low_2 s h)
namespace L3
theorem low_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_1 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 13, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L3
theorem N_3 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_1 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L3.low_3 s h)
theorem N_1 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 9 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 5 F_1_0 (0 : Fin 6) 9 ⟨pt 6 20, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 5 13, pt 5 0, by decide +kernel⟩
      | true => ⟨pt 5 13, pt 5 0, by decide +kernel⟩) h1
  cases b
  · have := N_2 s1 h2
    omega
  · have := N_3 s1 h2
    omega
namespace L5
theorem low_5 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_0 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 13, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L5
theorem N_5 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_0 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L5.low_5 s h)
namespace L6
theorem low_6 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_1 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 13, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L6
theorem N_6 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_1 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L6.low_6 s h)
theorem N_4 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 9 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 5 F_1_1 (0 : Fin 6) 9 ⟨pt 6 20, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 5 13, pt 5 0, by decide +kernel⟩
      | true => ⟨pt 5 13, pt 5 0, by decide +kernel⟩) h1
  cases b
  · have := N_5 s1 h2
    omega
  · have := N_6 s1 h2
    omega
theorem N_0 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 F7 s → 12 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 7 F7 11 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 6 F7 (0 : Fin 7) 11 ⟨pt 7 48, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 6 26, pt 6 0, by decide +kernel⟩
      | true => ⟨pt 6 26, pt 6 0, by decide +kernel⟩) h1
  cases b
  · have := N_1 s1 h2
    omega
  · have := N_4 s1 h2
    omega

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482918994684080452381179904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨⟨[⟨.and, [1, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [17, 16]⟩], 18⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482918994684080452381179904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := N_0

end PEqualNP.Outside.V_meta_113889__k12_aux

theorem PEqualNP.Outside.V_meta_113889__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482918994684080452381179904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482918994684080452381179904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113889__k12_aux.upper, PEqualNP.Outside.V_meta_113889__k12_aux.lower⟩
