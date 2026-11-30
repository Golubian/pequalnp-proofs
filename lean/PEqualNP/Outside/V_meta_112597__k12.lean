import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112597__k12_aux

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

def F7 : BFn 7 := (fun x : Fin 7 → Bool => (340277173435636863643200036897583792128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def F_1_0 : BFn 6 := fun y => F7 (ins (0 : Fin 7) false y)
def F_1_1 : BFn 6 := fun y => F7 (ins (0 : Fin 7) true y)
def F_2_0 : BFn 5 := fun y => F_1_0 (ins (0 : Fin 6) false y)
def F_2_1 : BFn 5 := fun y => F_1_0 (ins (0 : Fin 6) true y)
def F_3_0 : BFn 5 := fun y => F_1_1 (ins (0 : Fin 6) false y)
def F_3_1 : BFn 5 := fun y => F_1_1 (ins (0 : Fin 6) true y)

namespace L2

noncomputable def L_ : List ℕ := [0,4,7,9,11,12,14,15,18,19,21,22,23,24,25,26,27,29]
noncomputable def M_ : ℕ := 262143
noncomputable def Y_ : ℕ := 252560
noncomputable def XS_ : List ℕ := [218780,105428,138470,254200,261888]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x40000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000,0x2000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000),(0x400000000c00000001c00000003c0000000380000000b40000001ac0000001980000005f40000005280000014940000017e8000001110000009ce400000870800000b0d000000df600000,0x3ffff),(0x12,0x264),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,252560),(1,252560),(2,252560),(3,252560),(5,252560),(6,252560),(8,252560),(10,252560),(13,252560)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x3ffffffffbfffcfffe3fff6fff9bffe0fff73ffd4fff43ffc4ffe73ff98ffe53ff90ffe13ff80ffd8fff2bffc8fff22ffc67ff10ffc1fff03ffc07ff00ffbfbfefcffbe3fee6ffa73fe00ff3fffcfeff3f3fcf8ff3dbfce6ff353fc9cff003fbfcfefe3fbd4fec03fafcfebe3fa00fe3f3f8f8fe343f8c4fe003f79dfdc03f6fcfdbe3f69cfd803f4fcfcbf3f2f8fa7efe8fafa3e3e73bf93efe3f9f8be3e0fff83efe0f9f83e3e0f0f8383e0d8f8343e098f8243e000f7ffbdfdcf7f53df9cf7c03defef7b73de9cf7803dcfef7373dbdcf6f53db00f5b73d69cf03e3c0d8f0343c098e7fdb9fe6e7f539f00e7bdb9cf6e739b9cd0e70039bf4e6f5398d0e03c37effddaff5f9fd7bff5efed7bf35ef8d7bdb5ee6d7b735ed4d7b135ebed7a7b5e9cd7a635e94d78035cfed739b5c98d70035afcd6a7358dcd5bff56fcd5aff56bed5a7f569dd5a735698d5a535690d5a135600d5273529cd4a635294d0a6340f8d02634000c7bdb1ee6c7a531e00c73db1694bb5aebde7af39a7f2f9f3fe7cef9f3ba7ce69f0ae7c00993fe642b990026028973ba44088f39e1fe787b9a1cff873fa1cf6873be1ce78739a1ce4873821cc4873021c86872121c808718a1c268708a1c068700218e48638218c48600214e48521214008318a08e28108a00e08020200007fc7dff007ef75fb007adede3ff78c65e30078061bbf767f5d9bff66fdd9bf666f5d9bd566f519bd066f119b9466e419b1466c419b0066b519ad066a5198d46634198c466001939464b51831060341800054a71429c508611ad446b111a944680118d444a51120040240bf672a7fca9632a400a8622858ca10128180894018024202307ffc1f0707c001e06073981cc6071981c06070001b04063fc18e60635018c40630018840601018000581010840240c08e60218808400200808000100c0301003fc00f80039800d400300009c0018c002b000640007000180005000100003000080000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 18 i)) 262143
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
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xed136c2e48a0eaa2289a8c8a26a1228e09c304dc69f2a98bb178450755950c5e626ee5c948c5d8c62279ae4a262ed63113bd7844f35d1142556450a54938c644271c4f934c6449f2618c893e4b319128c8a44a12518c3d56452252124c61ebc22912cc8663226c0f8c5e6e72291368780140) 0x772e4aa0140 [] (bq 32 0x1225a2acca1e28de5591c3d487f3287aace6650f5591c8948723287aacde4341913cdd064f37391c89b647226d2acca449f218f90644f3750f105e6de3f993cd724e329127c94394177aac8de6a927194893e453287aac8e44a421993cdce47226d0e43c82ef5591bcd524e0d20bb972451c4f954c5e6b92918c893e4d012043d98ab31762ecaa0140)) 0x10f632ac860250 [] (ns (bq 32 0x1da28d95591bcc51dea92379aa08de6a23f993bd5646f3549f0c9deab2379aa4e64e41913cd786522148e3cd56652279a94ca44ab501948a4247228d11c8a0847227991c898c472255a7cca449f3f994893e5526a0c89e6ab2620c89e6ab25a0c8a2247227c11c3de6ab32913cd484a41914495649419144978650f692ac860250) 0xef559fc9c0250 [] (ns (bq 32 0x914288e26f355993b156732a20c89e6472277318ca44f36119489e6c132913cd78653114913cc8de6c65c993cd72ab3279ae4fe64f3531ccc9e6b92a9490644f363193b15646f3531fca2832f79b18ca68f35e194d2144717148abcc8e3429177791bbd8c46f36191bcd80ab328d3cc8de6c62379b0d5264f2559fc9c0250) 0x12285aaca80250 [] (bq 32 0xee5caacca450b2389bcd54651c79a94ca4518521948a34a3329146942651c55a80ca452123914808e451f23914788e451d23910a48638471c8d11c8a1c471c8211c71e647227311c89ca47226991c718c46ec5c91c715647135327cc9dcb9238e27cfe64ec5511bb94c47014f9ccaa832279af0a80250)))) 0xf371aacaa0250 [] (ns (ns (bq 32 0x244291c1487bcc8e44ef23913b88e72ec2379b9c8e44da5e19489e6bb32913cd74653114980a4bc520c29027991cc4524428f37711bcdd046ee632e4ca44f3599944e2247188791c8a1a47221487c288e730723913f08e44fb2389be08e38290c79aacaa0250) 0x122852f0aa0250 [] (ns (bq 32 0x48a429f2aa0c89e6c62920bbd5646f3549fc9c832279aac9a831379aac94832279aac8c830f559fc8683227e154688322799546283225e91c8978551520bcd4c550aa0bcd78550780d4244f36719489e6cd5e20c8a22470f79b48ca4512682ad061ecb559fd0644fc559610644f372194b9e647227711c89da47307611c89b0c632983cc8e44ee6119489dcc132913cd7c652279af4aa0250) 0x10679a98aa0350 [] (bq 32 0x91449564342913cdd4390f28c89e6ab2aa1489e6ab2a0754644f3559550a44f35594838a32279aacaa1b51913cd7867228512489e6ab2aa14d1e6ab270694644f3559542ca32279aacb085227e12489e6ab2a8554644f35595428a32279aacaa1351913cd56550928c4de6ab2aa1489e6ab250414644f35e1541ea32279b18aa0a01b0489e6bc2a8114244f35e2310644ee6319489e6bd32913cd78653179ae4ca450a23913f08e38290579aacaa0350))) 0x244f3559103c0360 [] (ns (bq 32 0x489e6ab2a8c94644f35e15462a2f35caacaa3051913cd7a672279af0aa2a51913cd56551428c89e6ab2a89d4644f3559544ca32279aacaa2551913cd7a672279aacaa2451913cd565511a8c89e6ab2a8854644f35595440a32279aacaa1f51913cd9cab42913cd7867228512488561ef324913bc9244ee2479b9c9244da5599c89e6aa33913cd52672279a90ce45044f9550a44f3559510a44f3559490a68f3559390a44f3559143c0360) 0x244fc55954680360 [] (ns (bq 32 0x122521fcaa84ec559fc9c4351913ccfe5520a8c89e67f33913cce6552028c89e6eb33913cdd4672279b5d56852279aacce44f34f9550a44f3559390a44f35590c7ca32279aacaa3d51913cd78672279aacaa3c51913cd56551da8c89e6ab2a8e94644f3701fd0a44f36319c89e6c233913cd82672279af0ce44f35c99c89e6b833914693e66f37392489b47f2aa1489e6c63379a98fe4e42913cd564a1ca8c89e6c62a8dd4644f35e154680360) 0x21eab3f954860360 [] (bq 16 0x2449f3f9548aa32289348ce4512632ad0a4512249144492451024910ac4a1e490f7992489c0ab3391449487f429144956734291449567242913cd78672285aacce44c64f954860360)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0x978ac41e6493415910abcdde48f374aacce682b2279923cd56a93fa14d1e6ab3e214d1e6ab39a1489e6bc3391428922c2b1379923cd8448f35caaccddeab2479aa4fe552728c8a4249228d1248a08f333913cd8cab42913cd567f42913cd565526a8c8a24f355a1489e6ab2fa1489e6ab33912ad3e5542913cd564e2528c89e6ab2a9254644f355954900360) 0x266f3559fc9c0360 [] (bq 32 0x489e6bc3021489e6bc3389bcc91e6b95597d09e6ab399790a44f35e154aaa3228d3ccce44f3632ad0a44f324913b156672279aa8fe852279aacfa852279aace6545198c89e6c64291469e6672279b1956852279b18ce44f324913b956672279a98fe852279aacf2852279aace6852279b18aa5251913cd567f28a8c89e6ab3f9414644f3559fc9ea3348d3ccce44f36919cd1e6c655a1489e6ab4ea14e05668f3559fc9c0360)) 0x1e6ab3f988aa0360 [] (ns (bq 32 0x489e6ab3b21489e6ab3aa1489e6ab3a21489e6bc339142892442b0f1580bcc9244ef24913b89272ec2479b9c9244da5599c89e6aa33913cd52673179a98ce44f35219c8a089f39a1488561ef35599c89e6a43921489e6ab38a1489e6ab3821488561ef3559bd0a44f35e1b50a44f35e1b10a44f3559ad0a44f3559a90a44f35e1a10a44f35e19909e6ab3f990aa0360) 0x244f3559dcaa0360 [] (bq 32 0x913b15467227992489dea933913cd5067307992489dca633910ac3de6a433913cd46672279a88ce44f35099c8a424922821248a064922811248a0249227f92489ba9f3fa1489e6ab3f21489e6ab33913cd547d42913cc9244ef2479b9c9244da5599c89e6a93e21489e6ab3da1489e6ab3d21489e6bc33913cc9244ee559e50a44f3559e0aa0360))) 0x244f3551fcaa0360 [] (ns (ns (bq 32 0x12279ab8ce44f35699c89e6ac33914289244fe24913f09244f724913d49244f424970acb056522b2815930ac9056462b22158e0ac3de649227912489e049227792489dc492276924c1d848f373923cdbc49226d9248855ceda24913649244d8559fcaa0360) 0x244f3579fcaa0360 [] (bq 32 0x9144c92450b24913495667228d2993e852279aacce44f34fa750a44f355a710a44f355a6d0a44f355a690a44f355a650a44f3632610a44f355a550a44f355a4d0a44f355a490a44f355a450a44f355a410a44f355a3d0a44f355a390a44f35e2310a44f355a250a44f355a1d0a44f355a150a44f355a110a44f355a0d0a44f355a090a44f355a050a44f355a010a44f36e19c89dcc633913cd7a672279af0ce62f35c9fcaa0360)) 0x2451655a7caa0360 [] (ns (bq 32 0x244f35a19c89e6b255a148a34f333913cd8caa4291469e6672279b18ce44f361aa50a44f35e19c4de6ab532148a42f333913cd8ca54291469e6672279b19488522909248a34ab502148a431a339148492451a8219c8a42f3339148492451a24914109244f324913b18c672279b08ce44f36099c89e6bc33913cd726722822e0ce4521249146892451855a7caa0360) 0x244f35aaacaa0360 [] (ns (bq 32 0x12271368ce44f36999c89e6d233913cda2672279b40ce44f36799c89e6ca33913cd8e672315910ac70561ef324913bc9244ee2479b9c9244db24913698c672279b14ce44f36219c89e6c333913cd84672279b04ce44f36019c89e6bf33913cd7a672279af0ce622b2279923cdd8b933913cd70672279adcce44f35b2acaa0360) 0x2451a6d2acaa0360 [] (bq 21 0x1228a9248a284939159144c92350f249143892450b2491428924508249141c92390424913f1e667228d1248a2eef3391469dc67228c3b0ce34f37399c89e6e633913cdca672279b88ce44f370aacaa0360)))))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x24518249144892450424913cde6672279bb0ce44f37519c89e6d733913cdaa672279b18ce44f35e2f10a63227999cc5e6c633913cd78b942914622467228d444ce73228599c8a34fd3391469f06722909248a4049228f9248a3c49228e9248856431c249146c92462b22158e468924519249146092451779aacaa0360) 0x2451a79af0aa0360 [] (bq 32 0x489e6ce632ad4644f36f99c3de6d733913cd9c672279b34ce451265aacfea32279b38ce44f366aace6a32279b39567251913cd567f2ca8c89e6ab3f9614644f3559fcaea3228d3cd56852279aacfe5651988acc0565f2224914189245027999cc644492279bb8ce44f37419c89e6c933913cd90c64298c89e6c24298c89e6c1429c8acdc56682b31159148892452079af0aa0360)) 0x2451a79b39560360 [] (ns (bq 32 0x244f35595460a32255a30fe85228d124898cab33912ac9156a63f99c89567333912acbe5542911fcaa341528c89e6ab2aa14895655150914644f355a310a44f35599bcd56a62aa1489e6551a214895655150794644f35595434a32279aacaa852279954681551913cd56550828bcd568c3fa1469e648f3632accde6ab4219bcd567f3379aace666f35597caa84f33f9546884ab3f9545484f3559543c0f5179aacfe550501182451279b49560360) 0x244f32f954680460 [] (bq 32 0x245044f9fd0a44f3559f50a44f3559f10a44f3559e50a44f35e19c89e6ab39a1489e6ab39213cd4c7f36a1489e6ab3021489e6ab3379aad4c5f42913cd565e2aa8c89e6ab3f9514644f3559fca4a33479aacfe4e5191469e6ab42913cd567f42913cd56552528c89e6ab3f9154644f35595488a322892acfe4351913cd56551f28c89e6c63379a98fe551ca8bcd567f2a8d54644f3461fd0a451a7999c89e6c633958ac89e648f3531fcce44f339954680460)))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bq 32 0x913cd84672279b04ce44f35e19c89e648f3632e4ce44f35c2ad09e6c62479b0956a642913cd8c67228d2ad3e852279aad3a852279aad24852279aad08852279af0ce6c2b3315958ac8856262b0f1580bcc9244f124913bc9244ee2479b9c9244da249132c91e6b95599c89e6aa33913cd52672279a9ccde6ab531fcaa0460) 0x244f3632acaa0460 [] (ns (bq 32 0x489e6ab3f9540cc12279aad187f5191469e6672279b1956852279aaccde6ab531fd0a44f3559cd0a44f35597caaa322799fcaa3451912acfe551528c89e6ab2a87945e6ab3f9541e056091469e6672279b1956852279aad248c51913cd9cab42913cd5666f355a99187f51913cd568c39a8c89e6ab4617d46632279b190a45212491468924518249145892442b1a899248a1649228312489f449227c3ccce44f3692acaa0460) 0x489e6ab3f954000470 [] (bq 32 0x913cd56551a29489e6ab2a8a94a44f3559543c1e61913cd567f43913cd56732aa9489e6ab2a9394a44f3559543c1a61913cd567f2a8658644f3559fcaaa52279aacaa1e0c30c89e6ab3f9542ec32279aacfe5552913cd56551a0558644f3559fcaa116191469e6ab43913cd567f2a84186451a799a489e6c655a1c89e6ab4221c89e6ab3fa1c89e6ab399554a44f3559543c0f61913cd567f2a8398644f3559fcaa0d61913cd567f2a8318644f3559fcaaa52279aacaa1e05b0c89e6ab3f95414c32279aacfe5504b0c89e6ab3f95410c32279aacfe5503b0c89e6ab3f9540c0470)))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x12279aacfe5552913cd5655150918644f3559fcaa22619c8b4dc5a682d3216988b48a444b228d12c8a244b228592c8a084b227d12c89e6f334913cdd8692279ba8d244f36b9a489e6c634913cd82692279aad56872279aad4c872279aad3e872279aad18872279aacfe872279aace6872279aacda872279aacd0872279aacbe872279aacaa5552913cd56552729489e6ab2a90c3c0470) 0x489e6ab3f954520470 [] (ns (bq 32 0x12279b1956872279aacfe551f30c8a34f334913cd8cab43913cd569d43913cdd4692279b18d244f3559a489e6a634913cd3e7f43913cd56732aa9489e6ab3f93872c32279aacfe551c30c89e6ab3f9546ec32279aacfe551b30c89e6ab3f9546ac3228d3ccd244f3632ad0e44f3559fd0e44f3559ccaa3461913cd567f2a8cd8644f3632ad0e44f3559fcaa3061913cd567f2a8bd8644f3559fcaa2e61913cd567f2a8b58644f3559fcaa2c61913cd567f2a8ad86451a799a489e6c655a1c89e6ab3fa1c89e6ab39954540470) 0x489e6ab3f9547e0470 [] (bq 32 0x913cd567f43913cd56732a95586732279aacfea52279aacfe552a30c89e6ab3f954a6c331913cd567f52913cd567f2a949866922799a489e6d7559fd4a451a799a489e6c655a1cdc5a682d227992bcdd8ab3479aad4c7f43913cd56732a93986451a79aad0e44f3559fcaa4a61913cd567f2a9158644f3559fcaa446191449e6ab3fa948a34f334913cda4692279b195687228912c89e64b22762acd244ab4f9fd0e44f3559ccaaa52279aacfe4e21b0c89e6ab3f954840470))) 0x489e6c655954aa0470 [] (ns (bq 32 0x2451279aad0e44f3559fce4a52279aacfe6e5291469e6692279b1956872279aacfe872279aace66d52913cd567f43913cd56733629489e6ab3f9a54a451a799a489e6c655a1c89e6ab3fa1c89e6ab399a14a44f3559fccea52279aacfe872279aace66652913cd567f32a9489e6ab3f98d4a44f3559fcc2a52279aacfe872279aace6605291469e6692279b1956872279aacfe872279aace65f52913cd567f2f29489e6ab3f9754a44f3559fcb8a52279aacfe5b52913cd567f2d2948a34f355954aa0470) 0x489e6ab399ccaa0470 [] (ns (bq 32 0x913cd568643913cd568443913cd567f3fa94e644f355a1c89e6ab3f9f54a6922799a489e6ea55a1c89e6ab3f9f14a632279aad0e44f3559fcf2a539169b8b4d05a622d229112c8a344b228c12c8a244b228212c89e6f334913cdd8692279ba8d244f36b9a489e6d534913cd8c692279af0d244f355aad0e44f355a990e44f355a7d0e44f355a310e44f35e1a489e6ab3f9ccaa0470) 0x489e6ab441fcaa0470 [] (bq 28 0x489e6ab5521cd244f334913cd56a943913cd56a74398c89e6692279aad4c872279aad4a8722893ccd244f355a910e44f355a810e4504799a489e6c6349146896450425913cc9644ec559a489e6a64fa1c89e6ab4f21c89e6ab4ea1c89e6ab4c21c89e6ab4ba1c89e6ab4b21c89e6ab4a21c89e6ab4921c89e6ab46a1c89e6ab4621c89e6ab45a1c89e6ab451fcaa0470))))
noncomputable def U_5 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x98c889644f3771a4e6444b2279bb0d244f3759a489e6ea34913cdd2692279ba0d244f32579ba9ce692279b80d244f36e9a489e64b2275368d244f36b9a489e6d634913cdaa692279b50d244f3691a489e6ce34913cd96692279b24d244f3641a489e6c634913cd84692279b04d244f35e1a489e6b934913cd70692279ac4d244f3581a489e6ab559fcaa0470) 0x489e6ef559fcaa0470 [] (bq 32 0x12d16958b4a85a4e2d251691488964521259146896451825914589645132591448964511259144096442d128792c8a164b228312c8a084b228192c8a044b228092c8a004b227f92c89fa4b227d12c89f24b227c12c89ec4b2279bccd244f3789a4d244ef559fcaa0470)) 0x4be44f3559fcaa0470 [] (ns (bq 32 0x913cdd6692279ba8d244f36b9a489e6c66321c89e6c65ca1c8a34f334913cd8cab55a948a34f334913cd8c692279b0956a65291469e6ab52a9489e6c655a814a451a799a489e6c634913cd70ab4fa948a34f334913cd8cab43913cd569246294c644f36321cf05a762d3a169c8b4e05a6e2d36169a8b4d05a662d3216988b4c244f3559fcaa0470) 0x489e6ec632acaa0470 [] (ns (bq 32 0x913cd567f2a8798644f3559fcaa0f02b848a24f36baacfec32279b39567f3430cec5a722d37169a0b4c45a4522259148496451a8d1a48a3513349146a2469229092c8a35043491469e6f3439146896451679bb10e451a79ba90e451a79b5d0e762d39169b8b4d05a622d229112c8a424b228d12c8a244b228212c89e6f3632acaa0470) 0x489e6ab3f954540570 [] (bq 16 0x244f36b9a489e6c634913cd56ab43913cd56a643913cd569f43913cd568c43913cd567f3fa9489e6ab3f9cd4a44f3559fcdaa52279aacfe6852913cd567f2fa9489e6ab3f954aac32279aacfe552730c89e6ab3f95486c32279aacfe551cb0c89e6ab3f954680570))))
noncomputable def U_6 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 10 0x2722d37169a0b4c45a4522259146896451225914109644f3799a489e6ec559fcaa0570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0x244f3559548e0360 [] (ns U_1 0x2451679aacaa0360 [] U_2)) 0x244f3521fcaa0460 [] (ns (ns U_3 0x489e6ab2a8e43c0470 [] U_4) 0x4e644f3551fcaa0470 [] (ns U_5 0x489e6ea559fcaa0570 [] U_6)))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem c_5 : tallB P_ U_5 = true := by decide +kernel
theorem c_6 : tallB P_ U_6 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x244f3559548e0360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x2451679aacaa0360)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x244f3521fcaa0460)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x489e6ab2a8e43c0470)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x4e644f3551fcaa0470)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x489e6ea559fcaa0570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 (allB_nd c_1 s_1 c_2)) s_2 (allB_nd (allB_nd c_3 s_3 c_4) s_4 (allB_nd c_5 s_5 c_6)))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L2

namespace L3

noncomputable def L_ : List ℕ := [2,3,4,5,9,10,11,12,17,18,19,21,22,24,25,26,29,30]
noncomputable def M_ : ℕ := 262143
noncomputable def Y_ : ℕ := 253120
noncomputable def XS_ : List ℕ := [85338,169571,202892,254192,261888]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x40000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000,0x2000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000),(0x400000000c00000001c00000003c0000000780000000f40000000ec0000000dc0000004b8000000c70000000de4000000ecc000000898000008430000009d6000000afc000000ca800000,0x3ffff),(0x12,0x264),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,253120),(1,253120),(2,253120),(3,253120),(4,253120),(5,253120),(8,253120),(9,253120),(13,253120)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xffffffffcfffeffffafffcffff0fffbfffdeffe97ff9cffe33ff84ffe03ff7bffdcfff63ffd83ff5affd43ff42ffd03ff0fffc23ff05ffc03feffff803fdfeff403fbbdfe3f3f8f8fe3c3f88cfe003f6f3fdbc3f663fd803f2f5fc3c3edfafb7c3ed5afb403e9fcfa3e3e8f0f9fcfe4f2f93c3e0fff83c3e0e0f8343e080f8183e050f8003dffff7defdf63f7d6bdf00f59cfd663f35ebcd5af3403c0f0f01c3baade7bbf9eece7baf9ee3e7b839ecee7a339e6be798f9e4ae78039ceee733b98ece623396e3e598f8ceae0383799cd777b5ddcd776b5dd0d773b5d8cd756b5d42d74035cded733b58dcd623354d2d376b4d5ad03431f8fc733b1c8cc63ff18ccc623f188cc62231884c62031808c60031080c22230080c0002f7f7bddcee0f0afebeb6e7acbfeb2a5ac802a0a0a7dbe9e6fa5bfe96efa5b9e966fa599e9663a598a9660a590a9640a58029462a48869060a198e8462a11828442a0182800086232144284212100080001efff7bdedef00783c17f9f5b77969ff5a6716900582415f5f575794dff537794d5f535794d5a535614d52535414d4a535094d40534214d0053169491852161455251149445051109405050001188c43129088c42021080040000ff7f3fc00e7ff39dcce700383c0e0702888496632198c611013568455a11548208407ffc1f0f07c00188c060301603048140d0a02430070f01c0c04420100000ff003c000a500270008c001cc00630016800400003c0007000180005000100003000080000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 18 i)) 262143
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
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xbb7f684141c1a3824041c1a38232c182633f41c182633e41bf826832c1826532c1826432c187633c41dd9b823b41dd9b823741c1b623ddb0823141c1b68732c1b623ddb0821241c1b6870240bba922c0a322db9b9931bbad9631c1a39531c1a79231bfad22c1a89131dd9b9031dda08c31d9ad22dda28931c1b622ddb08731d496680140) 0xbe8268410250 [] (bq 32 0xddc1b732ddc123c1b9b632ddc1b532ddc1b332ddc1af8741c1b6878241e9d723ebd523f0d49932ddc18f32e9d78b32c1b68732bb9623bf9123d914c989826841c191826541c192826341dd89826241dd89825e41dd8c825b41c1b623ddb0825841f0d4ad32ddc1a132e9d79e32c1b68732bba923c0a323db9b8232bb7f66440250)) 0xddc1b8870250 [] (ns (bq 32 0xe914dd14db14d9c123ddc023ddbf23f0bb23c1b623ddb0ad32ddc1ac32ddc1ab32ddc1aa32ddc1a932ddc1a832e6c1a732ebc1a532efc1a332ddc1a232ddd2a032ddd79e32dddc9b9941ddc1ad9841ddc1ad32ddc1aa9741ddc1ad9641ddc1ad9541eec1ad9141ddc1ad9041ddd79e8b41dddaad8941ddc1ba32ddc1b9870250) 0xddcdad990250 [] (ns (bq 32 0xddc1b733ddc124c1b9b633ddc1b533ddc1b333ddc1af8242c1b6826842c1b6824442c182633c1251ddc1ad99100360ddc1ad9941ddd568440450ddc1ad9941ddc1a59341ddc1b98741ddd59332ddd5726841ddd5a532ddd623ddd523f0d36832ddd54d4441c182633f41c182653c41ddc1ad2541ddc1992241ddad991c41dd68441441c1b6821241c1ad9932d56844100350ddd5ad990250) 0xddc1b882120360 [] (bq 32 0xddc182683551ddc1ad9942ddc18733ddcb24ddc424c9c1826842ddc1825e3451ddc168443251ddc1ad9942ddc1ba33ddc1b9823151ddc199683051ddc1ad992f51c18268442b51ddc1ad992951dd8268442751ddc1ad992551ddc182442451ddc1998242ddc182442351ddc1ad992251ddc182682151ddc182682051ddc1ad8242ddc1826842ddc182231f51ddc1ad991c51ddc168441a51ddc1ad9942ddc1b98742ddc1ba33ddc1b982120360)))) 0xddc18268360360 [] (ns (ns (bq 32 0xddc17f6842ddc182664151ddc1ad8242ddc182684051ddc1ad8242eb15ddc1826842e615ddc18233c182686342c18263443f51ddc182683e51ddc1ad9942ddc18733ee15e415e315e215cac124c1bc24c1b7826842e415ddc18233c182686542c18265443c51ddc1ad8242ddc182683b51ddc182683851ddc1ad8242ddc1826842ddd224ddc1825b370360) 0xc1bb8268410360 [] (bq 32 0xdd82766842ddc1826742ddc124f0bb8233ddc17f6642ddc1826542ddc1826442ddc18733e615e515e2c124c1b8826342ddc1826242ddd2826042ddc1825f42ddc1825e42ddc1825d42ddc1825c42ddc18733ddd224ddd124ddc4825b42ddc1685942ddc1ad5742c182685242dd8268514451ddc182684351ddc182684251ddc1ad8242eb15ddc124f0bb8268410360)) 0xddd57a68440360 [] (ns (bq 32 0xf0d424f0d324ddcd24ddc624ddc324ea15e915e115de15dd15db15d915c9c124ddc024ddbf24f0be24f015cbbb24c1b624c1b124ddb08233ddc18133ddc18033ddd724ddd524eb15e915ddc124f0bb7f33ddd77c33e915ddd77a68440360) 0xddd58268440360 [] (ns (bq 32 0xddd524eb15ddc1a533ddc1a433ef15e6c1a333ddc1a233ddd2a033ddd724e915ddc19e33ddc19d33ddc19c33dddc24ddd29b8242ddc1ad33ddc1aa7f42ddc1ad7c42ddd79e7a42ddc1826e42ddc1826c42ddc1826b42ddc1826a42ddc1826942ddc19f33ddc18d33ddc18733ddc18633ddc18433ddc18333e9d724ebd58268440360) 0xddc1a682440360 [] (bq 4 0xddc1aa33ddc1a933ddc1a833e6c1a782440360)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe6c199826351ddc199826251ddc199825e51ddc1ad9942ddd299825b51ddc1ad9942ddc1ba33ddc1b9825851ddc1ad995651ddc1ad994d51ddc182684951ddc182684751ddc182684651ddc182684551ddd4c1ad42ddc1ad9a42ddc1ad9942ddc1ad9442ddc1ad8e42ddc1b933ddc1ad8742ddc1b433ddd524ddcd24e915dd15dbc124ddc024f0bb24c1b624ddb0ad33ddc1ac82440360) 0xddc1ad99630360 [] (bq 32 0xdd15d915c9c124ddbf24f0bb24c1b624ddb09933ddc19833ddc19733ddc19633ddc19533ddd524ddcd24ddc19333ddc19233ee15e4c19133ddc19033ddc18c33e915ddc18b33ddc18a33ddda24ddcc898242ddc19933ddc1977f42ebc1997d42ddc1997b42ddd79933ddd78b7a6851ddc199826651ddc19982650360)) 0xe9c19982680360 [] (ns (bq 32 0xddc1bb33ddc1ba33ddc1b933ddc1adad42ddc1ada342ddc1ad9b42ddc1ad999951ddc1ad999151ddc1ad998951ddc1ad998751ddc1ad33ddc1a633ddc1a533ddc19e9942ddc1ad33ddc1a59342ddc1ad33ddc19e8b42ddc1b9878251ddc1ad997d51ddc1ad997a51ddc1ad997251ddd4c133ddc1ae33ddc1ad33ddc1a733ddc1a09942ddc1b933ddc1998742ddc1b233ddd524ddcd9982680360) 0xddc1c1ad990360 [] (ns (bq 32 0xddad8233ddd724dd8224dd7d6833dd824d4442dd6844291c51ddc1684442dd68441c1951ddc168441351ddc1b9821251c1998233c182726842c1ad8233d7c124c18524c18224c17d6833c1824d4442c1684429428268441c100460f015ef15ee15eb15e615e415dddd24dddc24ddda24ddd724ddd224ddccc1ad990360) 0xdd8272681c0460 [] (bq 30 0xddc17e33ddd524ddc17d33ddd77a6842ddc1826642ddc1826542e6c1826342ddc1825e42ddd2825b42ddd7c133ddc18233ddc17d4d4451ddc182684151ddc182683f51e4c182683c51ddc182683751ddc168442a51ddc19933ddc1726842ddc1ad33ddc16833ddc14d442951ddc168442851ddc182682551ddc1824442ddc144292351ddc182442251ddc1826842ddc168291f51dd9982681c0460))))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xddd7c133ddc18233ddc17d726851ddc1998242ddc182724d51ddc1ad9942ddc1ad33ddc1a633ddc1a533ddc19e33ddc19a8242ddc1a57d42f0ddd733ddd7d233ddd7cc33ddd724ddd524ddd424ddd324ddc5c133ddc1a033ddc18e33ddc18733ddc18533ddd524ddcd24ddc724e915dd15c9c124f0bb24c1b68268440460) 0xddc1937d680460 [] (bq 32 0xddc18268441161ddc199826852ddc1ad8243ddc18268441061ddc18268440f61ddc18268440e61ddc18268440d61ddc18268440c61ddc18268440b61ddc18268440a61ddc18268440961ddc18268440861ddc18268440761ddc1826844000470ddc18268440660ddc1998242ddc182726851ddc1ad8242ddd7c133ddc18233ddc17d6842ddc1824d4451ddc168442951dd8268441c51c1826844100560ddc1ad998251ddc1ad827251ddc1ad9942ddc1ae33ddc19933ddc19333ddc18b82680460)) 0xddc1826834120470 [] (ns (bq 32 0xddc18268442961ddc18268442861ddc18268442661ddc199826852ddc18268442561ddc182684452ddc18244292361ddc1ad8243ddc18268442261ddc182684452ddc18268291f61ddc18268441e61ddc18268441d61ddc199826852ddc1ad8243ddc18268441c61ddc18268441b61ddc18268441961ddc18268441861ddc18268441761ddc18268441661ddc18268441561ddc18268441361ddc1b934ddc199826852ddc1b934ddc1ad8243ddc18734ddc1826843ddc1826343ddc1825b4452ddc182683c120470) 0xddc1ad8244290470 [] (bq 18 0xddccc134ddc199826852ddc1ad8243ddc182684452ddc182683c3461ddc18268443361ddc1ad8243ddc18268443161ddc18268443061ddc199826852ddc1ad34ddc1a68243ddc18268442f61ddc18268442e61ddc18268442d61ddc18268442c61ddc18268442a61ddc1998268290470)))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xddcd25ddc182685652ddc182685552ddc182685452ddc182685352ddc182685052ddc182684f52ddc182684e52ddc1ad8243ddc182684d52ddc182684c52ddc182684b52ddc182684a52ddc182684852ddc1ad8243ddc18268444461f0ddc1826852ddc18268444161e6ddc1826852ddc18268443f61ddc18268443d61e4ddc134ddc199826852ddc1ad8243eb16e416ddc125c1bb826843c1826863443c61ddc18268443a61ddc18268443961ddd2c18268370470) 0xddc1ad8256440470 [] (ns (bq 32 0xddc1827943ddc1827843ddc1827743ddc1827543ddc1827443ddc1827343ddc1827243ddc1827143ddc1827043ddc1826f43ddc1826d43ddc182686852f0ddc18243ddc182686652e4ddc18243ddc182686552e6ddc134ddc1ad8243e616ddc182686352ddc182686152ddc182686052ddccc18243ddc182685e52ddd2c134ddc1ad8243ddd225ddc1826843ddc182635b52ddc182685a52ddc182685852ddc1826857440470) 0xddc17d7a68440470 [] (bq 32 0xddc1ad34ddc1a734ddc1a634ddc1a534ddc1a334ddc1a034ddc19e34ddc19b34ddc19a34ddc19934ddc19434ddc19334ddc19134ddc18e34ddc18b34ddc18934ddc18834ddc18734ddc18534ddc1828243f0ddc134ddc1827f43ddc1827e43ddd525eb16ddc1827d43ddc1827c43ddc1827b43ddd7c134ddd725e916ddc1827a68440470))) 0xddc1ae8268440470 [] (ns (bq 32 0xddd225ddd125ddd025ddcf25ddce25ddcd25ddcc25ddcb25ddca25dd16ccc925ddc825ddc725ddc525ddc425ddc225ddc1c134ddc1be34ddc1bd34ddc1bc34f0dd25f016ddc1bb34ddc1ba34ddc1b934ddc1b834ddc1b734ddc125c1b9b634ddc1b534ddc1b334ddc1af8268440470) 0xddd3c18268440470 [] (ns (bq 32 0xf0ddd734ddd7d234f0eb25ebe625f516f416f316f216f116f016ef16ee16ed16ec16eb16e916e816e716e616e516e416e316e216e016df16dddd25dddc25ddda25ddd825ddd725ddd525ddd4c18268440470) 0xddc1ad9968440470 [] (bq 28 0xddc19982685861ddc19934ddc19382685661ddc19982684d61f016ef16eb16e616e416dddd25dddc25ddd725ddd225ddcc25ddc1c134ddc1bb34ddc1ba34ddc1b934ddc1adad43ddc1ada343ddc1ad9b43ddc1ad9943ddc1ad828252ddc1ad34ddc1a5827d52ddc1ad34ddc19e827a52ddc1ad8272440470))))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bq 32 0xddc18268443461ddc18268442f61ddc18268442961ddc18268441c61ddc18268441261ddc1826844100570f016ee16eb16e616e416dddd25ddda25ddd725ddd225ddcc25ddc1c134ddc1bb34ddc1ba34ddc1b934ddc1ad34ddc1999943ddc1999143ddc1998943ddc199828252ddc19934ddc193827d52ddc19934ddc18b827a52ddc199827252ddc19982686861ddc1998268630470) 0xddc18268443c0570 [] (bq 23 0xf016eb16e616e416dddd25ddd725ddd225ddcc25ddc1c134ddc1bb34ddc1b934ddc1ad34ddc19934ddc1828243ddc1827d43ddc1827a43ddc1827243ddc182686852ddc182686352ddc182685b52ddc182685652ddc182684d52ddc1826844440570))

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0xddc1ab82440360 [] U_1) 0xddc17f68440460 [] (ns U_2 0xddc1826844370470 [] (ns U_3 0xddc19982685b0470 [] U_4)))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xddc1ab82440360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xddc17f68440460)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xddc1826844370470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xddc19982685b0470)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4)))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L3

namespace L5

noncomputable def L_ : List ℕ := [0,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,30]
noncomputable def M_ : ℕ := 16777215
noncomputable def Y_ : ℕ := 16222336
noncomputable def XS_ : List ℕ := [5548714,15125746,8851260,16256960,16773120]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000,0x2000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000),(0x100000000000300000000000700000000000f00000000001e00000000003d00000000007b00000000007700000000016f00000000035e00000000073c0000000007f8000000001671000000003562000000007344000000007f080000000067910000000056a20000000034c400000008f0080000000979900000000a6aa00000000c4cc0000000,0xffffff),(0x18,0x450),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,16222336),(1,16222336),(2,16222336),(3,16222336),(4,16222336),(5,16222336),(6,16222336),(8,16222336),(9,16222336),(10,16222336),(12,16222336),(13,16222336),(14,16222336),(19,16222336)]

noncomputable def G_ : List (List ℕ) := [[0,6,2,8,4,10,1,7,3,9,5,11,12,19,14,21,16,17,23,13,20,15,22,18]]

noncomputable def D_ : ℕ := 0xfffffffffffeffffeaffffc0ffffbeffff3cfffefafffcf2fffc30fffaaafffa80fffa28fff8a2fff880fff30dfff0c3fff03ffff001fff000ffaffeffa000ff0ffcff0fc0ff0000fefcf3feeffafecff2fe0fc0fcafeafcaaaafca000fc8fc0fc0fc0fb0fd4f91fc5f90fccf80fd5f80fcdf80fc0f80cc0f80a80f7effef7e000f70ffcf70ec0f6eefaf6ecf2f6eaaaf6e000f6cef2f6ccf2f4aeeaf00fc0f00ec0f00cc0f00a80e7fcffe7dcf7e7cffee7cf3ce7cdf6e7ccfee7ccf2e7c000e78ffee78ce2e70ffce70cc0e6cfffe6cefae6ccffe6ccf3e6ccf2e6cce2e6ccc0e6ccb2e6cc30e6c8a2e6c880e6c000e68cf2e48ce2e488a2e00cc0d7afbed7af3cd7aaaad7a000d78fbed70fbcd70f3cd70a80d70000d6aebad4afaac78fbec78f3cc788a2c78000c70fbcc68cb2aff57fab55559f3f3d87ff3f870fff870ffe870fbe870f3f870f3d870f3c870f28870f00870e38870c3c870c30870a28870a0087082087053c87030c87003c870000860e38860c30860000840f287ff0ff7cfaeb79f3cf78ffff78f0c378f00064c8e260ccf260c0c25dbbaf57fabf57aabe54afff54aaaa54aaa854aaa254aa8054aa2854a8a254a88054a000548aaa548aa2548a805488a2540aa850aaaa50aa8250a082500a80500000448aaa4488a24480004008801ff33f193fff19330d19300018300110220807ffff07f03f07f000070f3c070a3c07033c07003c07000006c03204a02a040a2804082004000003501503001401300d01030c00f003000fff000f3c000cf2000aaa000a0000030d0000c300003f000007000006000005000004000003000002000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 24 i)) 16777215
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
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0xb69c8032b17e5a3c41b1805a3941a2895a32a2794e3741a08023a27b4e3541b6888032b6887732b6776f32b48023b67823b67723b6765a32aa8023b6774e2c41b6a29d32b69d9332b6756f32b6936932a29e23b69423b69323b69223b6915a32a29823b6934e32b6862c290250b6776d31b6853331b6872c31b69c290140 0x38040000000) 0xb6ae853c0250 [] (ns (bqh 32 0xb6a29a33b6a29933b6a29833b6a29733b6a29533b6a224b69b9333b693805a42b6a29b4e42b6a28633b6935a3c42b6755a2c2951b6b2803c1f51b6a2803c1d51b6a2803c1c51b6a2803c1b51b6a2803e42b6a28b33b6a2803c1a51b6a2803c1951b6a2803c1251b6b2807241b6b28a32b4a2803c41b6775a2c41b6935a290350b6b28a32b6b2807241b6ac806d41b6a78c32b6b28a32b6a2873c0250 0x38040009038080000009008e01000000000000000000000) 0xb6a29b5a290360 [] (bqh 32 0xb6a2795a42b6a2805542b6a2804e3751b6a2805a3651b6a08033b6a27b5a42bfa2804e3551b6a2805a3451b6a2807042b6a2805a42b6a2804e3351b6a2805a3251b6a2805a3151b6a2805a42b6a2804e2f51b6a2805a2e51b6b3807442b6ac806f42b6b524b6ac24b6ab24b6aa24b6958033b6ac24b680775a42b6ac804e42b6868033b6775a3c2c51b6a28e7442b6a2806f42b6a29b6942b6a29f5a290360 0x7404e809d013a0e023a0274040000000000000000000000000000))) 0xb6a1805a370360 [] (ns (ns (bqh 32 0xb6a2805542b6a28033b6a27b5442b6a2805342b6a2805242b6a2805142b6a2805042b6a2804f42b6b224b6a28a33b6b224b6ad24b6a824b615aaa224a2988033b6a27b33c1a27933b6a2774e42a2804e4442b6a25a4342b6a25a33b6a24e423c51b6a2805a3b51b6a2805a3a51b6b324b6a28033b6a27e5a42b6a2805842b6a2804e3951b6a28e33b6a2805a370360 0x380400000000004e0200000000000000002701000) 0xb6a28a553c0360 [] (bqh 32 0xb6b224b6a28a33c1a28933b6a28233b6a28133b6b224c5b124b6ad24b6a924b6a824b6a724b6a624b6a524b6a424b6a324bb15b715b615b4a224a29e8033b6a27f33b6b37e33b6a27d33b6a27b33b6a27a33b6a27833b6a27733b6a2765a42b6a2805942b6b2805842b6a2805742b6a280563c0360 0x9c040000000000000000000000000000000000000000000)) 0xb6a28b5a3c0360 [] (ns (bqh 32 0xa2805a33a2804e33a280453c42a25a3c2442805a3c1f0e0460b6b280725a51b6b280724e51b6b28e33b6b28a33b6a2888042b6a2887742b6a28a33b6b2807442b6a28a33b6b2807242b6a2807042b6a2806f42b6a2806e42b6a2806d42b6a2806c42b6a2806942b6a2806842b6a2806742b6a2806642b6a2806542b6a2805f42b6a2805e42b6a2805d42b6a2805c42b6a2805b42b6a29633b6a28f5a3c0360 0x380403a0200000000048040000000000000) 0xa2805f3c0e0460 [] (bqh 24 0xb6a2804842b6a2804642b6a2804542b6a280443c51b6a2805a3951b6a2805a3751b6a2805a3351b6ac805a2c51b6a29b5a2951b6a27433b6a25a33b6a24e33b6a2453c2451b680625a42b6b38033b6807433b6805a33b6804e33b680453c42b65a3c241f51b6a2803c42b6803c1f1a51b6a2803c0f51a280743c0e0460 0x60400004e8201d8ea740c0000000000000000000000000))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bqh 32 0xb6a2805a3c0961b6a2805a3c0861b6a2805a3c0761b6a2805a3c000470b6a2805a3c0660b6a2807442b6a2805a42b6a2804e42b6a280453c51b6a25a3c2451b6805a3c1f51a2805a3c0e0560b6b5a28042b6a2807442b6a2807342b6a2807242b6a2807142b6a2806f42b6a2806942b6a2805f42b6a28a33b6b224be15b6a224a2898033b6a27c33b6a27b33b6a2775a42b6a2805542b6a2805442b6a28a33b6b2804e3c0460 0x380401c02027d3677399bcd6690680c04501806020d3e9b3b9ccde6b348340602293e9b3b9ccde6b348e41a03011669010471030402440c100000020403b0275328401a41000000007209941007209a472380c0) 0xb6a2805a3c0a0470 [] (bqh 32 0xb6a2805a3c2761b6a2805a3c2661b6a2805a3c2561b6a2805a43b6a2804e3c2461b6a2805a3c2361b6a2805a3c2261b6a2805a3c2161b6a2805a3c2061b6b3a28043b6a2805a43b6a2804e3c1f61b6a2805a3c1e61b6a2805a3c52b6a2803c1f1a61b6a2805a3c1861b6a2805a3c1761b6a2805a43b6a2804e3c1661b6a2805a3c1561b6a2805a43b6a2804e3c1461b6a2805a3c1361b6a2805a3c1161b6a2805a3c1061b6a2805a3c0f61b6a2805f43b6a2805a43b6a2804e3c0e61b6a2805a3c0d61b6a2805a3c0c61b6a2805a3c0b0470 0x380400000000000001c0238040000000000)) 0xb6a2805a3c280470 [] (ns (bqh 32 0xb6a2804e3c3c61c5b6a2805a52b6a2805a3c3961b6a2805a3c3861c1b6a2805a52b6a2805a3c3761bfb6a2805a52b6a2805a43b6a2804e3c3561b6aea2805a52b6a2805a3c3361b6a2805a3c3061b6a2805a3c2d61b6a2806f43b6b325b6ac25b6a2805a43b6a2804e3c52b6a2805a352c61b6a2805a3c2b61b6a2805a3c2a61b6a29b8043b6a280745a52b6a2806943b6a29b34b6a28e34b6a28034b6a27934b6a2755a43b6a2804e3c52b6a2805a3552b6a2805a2c290470 0x74053808000000000088040000000000000401202000401202) 0xb6a2805a3c3c0470 [] (ns (bqh 32 0xbf16b6b625b6aca234b6a29b34b6a28e34b6a28a34b6a2808043b6a2807943b6a2807443b6a2807243b6a28a34b6b225b6a2805a43b6a2804e4e52b6a2805a4d52b6a2805a43b6a2804e4c52b6a2805a43b6a2804e4b52b6a2805a4a52b6a2805a4952b6a2805a4852b6a2805a4752b6a2805a43b6a2804e4652b6a2805a43b6a2804e4552b6a2805a4452b6a2805a4152b6a2805a4052b6a2805a3f52b6a2805a3d3c0470 0xc4040013808e011c02000012011c0200e011c0200000e011c020008c04046028c040000000000) 0xc1b6a2804e3c0470 [(196,0)] (bqh 17 0xb6a2807243b6a2807143b6a2806f43b6a2806b43b6a2806a43b6a2806943b6a2806443b6a2806343b6a2806143b6a2806043b6a2805f43b6a2805a5a52c1b6a28043b6a2805a5552bfb6a28043b6a2805a5452c3b6a2804e3c0470 0x2402a82404000000000000000c4040620238040))))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bqh 32 0xb916b816b6b625b6b525b6b025b6af25b6ac25b6ab25b6aaa234b6a29f34b6a29b34b6a29a34b6a29934b6a29834b6a29734b6a29534b6a29034b6a28e34b6a28d34b6a28a34b6a28934b6a28434b6a28334b6a2808043b6a2807c43bfb6a234b6a2807b43c1b6a234b6a2807943b6aca234b6a2807743b6a280745a3c0470 0x27010004e02027014e029c05380809c4a049c040000000000000620203101000000) 0xbab6a2805a3c0470 [] (ns (bqh 32 0xb6a28e34b6a2808043b6a2807943b6a2807443b6a2805a5a52b6a2805a4e52b6a2805a4c52b6a2805a4552b6a2805a3c3c61b6a2805a3c3561b6a2805a3c2c61b6a2805a3c2961b6a2805a3c2461b6a2805a3c1f61b6a2805a3c1661b6a2805a3c0e0570b6b3a234b6a28e807452c1b6a28e43c5b6b334c816c716c616c416c316c216c116c016bf16be16bd16bcb6a2805a3c0470 0x9d4ca551222552212752a910d529542828446a2424aa451a891c8e0646a24246a2420102810104cd4f2250251150202090a8108040a040412150210003101000000620203101620203101620203101) 0xb6a29b805a3c0570 [(14,0),(156,0),(157,0),(158,0)] (bqh 5 0xc316c116bf16b6b625b6aca2805a3c0570 0xc66104c662b118423198ac41c85854f26824f1942)))

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns U_0 0xb6a2804e3c0460 [(57,0)] (ns U_1 0xb6a280735a3c0470 [] U_2))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xb6a2804e3c0460)) [(57,0)] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xb6a280735a3c0470)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd c_0 s_0 (allB_nd c_1 s_1 c_2))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L5

namespace L2
theorem low_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_0 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 11, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L2
theorem N_2 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_0 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L2.low_2 s h)
namespace L3
theorem low_3 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_1 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 11, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L3
theorem N_3 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_2_1 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L3.low_3 s h)
theorem N_1 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_0 9 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 5 F_1_0 (0 : Fin 6) 9 ⟨pt 6 12, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 5 11, pt 5 0, by decide +kernel⟩
      | true => ⟨pt 5 11, pt 5 0, by decide +kernel⟩) h1
  cases b
  · have := N_2 s1 h2
    omega
  · have := N_3 s1 h2
    omega
namespace L5
theorem low_5 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_0 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 11, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L5
theorem N_5 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_0 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L5.low_5 s h)
namespace L3
theorem low_6 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_1 t → 8 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 5 11, pt 5 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end L3
theorem N_6 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 F_3_1 s → 8 ≤ s := fun s h => le_trans (by norm_num) (L3.low_6 s h)
theorem N_4 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1_1 9 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 5 F_1_1 (0 : Fin 6) 9 ⟨pt 6 12, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 5 11, pt 5 0, by decide +kernel⟩
      | true => ⟨pt 5 11, pt 5 0, by decide +kernel⟩) h1
  cases b
  · have := N_5 s1 h2
    omega
  · have := N_6 s1 h2
    omega
theorem N_0 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 F7 s → 12 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 7 F7 11 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 6 F7 (0 : Fin 7) 11 ⟨pt 7 40, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 6 22, pt 6 0, by decide +kernel⟩
      | true => ⟨pt 6 22, pt 6 0, by decide +kernel⟩) h1
  cases b
  · have := N_1 s1 h2
    omega
  · have := N_4 s1 h2
    omega

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435636863643200036897583792128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435636863643200036897583792128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := N_0

end PEqualNP.Outside.V_meta_112597__k12_aux

theorem PEqualNP.Outside.V_meta_112597__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435636863643200036897583792128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435636863643200036897583792128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112597__k12_aux.upper, PEqualNP.Outside.V_meta_112597__k12_aux.lower⟩
