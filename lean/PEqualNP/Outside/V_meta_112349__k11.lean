import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112349__k11_aux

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

def F7 : BFn 7 := (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def F_1 : BFn 6 := fun y => F7 (ins (6 : Fin 7) false y)
def F_2_0 : BFn 5 := fun y => F_1 (ins (0 : Fin 6) false y)
def F_2_1 : BFn 5 := fun y => F_1 (ins (0 : Fin 6) true y)

namespace L2

noncomputable def L_ : List ℕ := [0,5,7,9,10,11,12,13,14,16,17,18,20,21,24,26,27,30]
noncomputable def M_ : ℕ := 262143
noncomputable def Y_ : ℕ := 245152
noncomputable def XS_ : List ℕ := [74926,231732,143814,246264,261632]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x40000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000000040000,0x2000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000),(0x400000000c00000001c00000003800000007400000006c00000015c00000013c0000001f8000000874000000b6c000000d580000001340000019e8000012850000014b20000018dc00000,0x3ffff),(0x12,0x264),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11),(0x12,0x11)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,245152),(1,245152),(2,245152),(3,245152),(4,245152),(6,245152),(9,245152),(14,245152)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x3ffffffffbfffcfffe7fff8fffdbfff0fffbbffe8fff1bffc0ffefbffb8ffd47ff34ffcc3ff04ffc03fecbffabbfea8ffa1bfe80ff8e7fe24ff883fe07ff807fe00fe7fbf9f8fdfeff7f8fd7fbf5f8fc7fbf1f8fc71bf000fb7fbedf8f97fbe5f8f92bbe400f87fbe1f8f7fe7df79f6fe7dbf8f6dd7d3f9f47e3cff9f3fe3cf3df2fe7c9fcf27e3c934f2003c7f9f17e3c1fff07f3c1f9f07e3c1f0f07a3c1c0f06e3c130f02a3c000efcdfbe00ef7fbbdc6ef4d3bcaeef003b9f6ee7c3b9e6ee71bb9b6ee4dbb934ee003b1f6ec71badbeeb6e3adb6eb6bbad36eb4d3acaeeb003a9b6ea6c3a934e96fba4aee27ff89f4e26f389b4e24df8934e24c38924e24138824e200381f8e07c381b8e06c38134e04c38000cd7bb35e8cd79b35c6cd6bb34aecd00331eecc79b31e0cc71b25eec96bb25a8c92bb01e8c078301a8c0492ffdbbfd5efe00bef5edbffb6d46da00b07e2c150a24d289109df3e3fc78e71a35c68c7fe31c78c71a31c48c70a31c08c61a31048c21a30008871a21868471a11c08450201f88071201c080412010080001fefb7f8fdfe007bafdcfff738e5ce00707e1c038624d188305dbbd3eaf4d2b92cae497fd24af492b924ac492a924a8492992486490912400482b920a6412b904a8410a101f8402b100a840091002040000ca111fb3c77ff1db2c76c81d80052411182441f8103203fff0f81c3e000d80c31c60c3083006092b8248a090182086080001a01038040804007fc01f8007180151004d000cb002b80080000e40007000180005000100003000080000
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
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0xfae623e5bba232faeb23eabb9d32faf023efbb9c32e2907632e2a2735f41faee23edbbac32faf023efbba932faf523f4bba632e2907a32e2ac7232e2995f32e28f5c32e28f5432e2ab4f3b41e28f5f32e29023e28f5c3841e28f5f3041e2a15f2b41e29082140250e2998331e29a8231e2a17b31e2a27a31e2ab7731e2ac760140) 0xe2ac77720250 [] (bq 32 0xe2905f3a41e28f5f32e2905c3841e25f3b240350e2bbaaa241e2bbac9f41e2bba832e2bba032fae223e2bb9a32e2bb9232fae923e8bb9032e2a28932e2ac8832e29a23e290878341e2bba28141faeb23eabb908041e2bbac7f41faf523f4bb907e41fae223e2bba232e2a2887b41fae223e2bbac32e2ac897741e2aca232e29a837441e2a27b730250)) 0xe28f5c3b0350 [] (ns (bq 32 0xe2bb905f3151e2c824e2bb905f3051e2905f3b2e51e2bb908042e2bb9d33e2a2855f42e290835042e28f5f33e2905c3b2c51e2bba27b42fae224e2bba233e2a2885f2b51e2bba25f2a51e2905f3b2051e2bb903b1a51e2bb905f1751e2bb9a33fae224e2bb908342e29083741451e2905f3b0e51e2bb90830851e2bb9a8341e2bba27b41e2bbac7741e2a723e29e23e29123e8905f32e2905e3b0350) 0xe2bba25f320360 [] (bq 32 0xe28f5f5042fae224e2bbac33e2ac894f42e2bbac4e42bb905f4a42e2905c4742e2905f4542e2bb5f433b51fae224e2bb905f3a51e2bb905f3951fae224e2d424e2bb9033fae224e2bb24e2908f33e2908533e2906b5f42fae224e2bb9033e2905f5c42e2905f5042e28f5f33e2905c3b3851e2bb905f3751e2bb90833651e2bba25f3551faeb24eabb905f3451e2bb9083320360))) 0xe2ac85503b0360 [] (ns (ns (bq 32 0xe2ac24e2908833e29a24e2908733e2908233e2907433e2907333e2907233bb906e33e2906933e2bb675f42fae224e2bb905e42e2bb905d42fae224e2da24e2bb9033fae224e2bb24e2908f33e2908533e28f5f5c42e2bb905b42e2bbac5a42faf524f4bb905842e2bbac5642e2bb905542e2cd24e2bb905442e2905f5242e2bba6503b0360) 0xe290895f3b0360 [] (bq 32 0xe2cc24e2ca24e2c924e2c824e2c724e2c524e2c324e2c024e2bf24e2bc24ed15e815e515e315e2bb24e2ba24e2b924e2b724bbb224bbad24e2ab24e2a19033fae224e2cd24e2c824e2c324e2bb8f33e2bb8e33faf024efbb8b33e2908a33e2a2895f3b0360)) 0xe2cd905f3b0360 [] (ns (bq 32 0xe2bba733fae224e2da24e2bba633e2bba033e2bb9e33fae224e2d424e2bb9d33fae224e2bb9a33e2bb9833e2bb9233fae224e2bb9133faee24fae924fae624fae424fb15fa15f815f615f2e224e2e024e2de24e2dc24e2da24e2d624e2d424e2d024e2cf905f3b0360) 0xe2bba85f3b0360 [] (ns (bq 32 0xe2bb905f3c51eee2bbac42f0e2bba942f5e2bba642e2bbb033e2bbaa33fae224e2c324e2bba933e2bba39042e2bbac8d42e2bba98542e2bb9a33e290898342e2bb908142e2bb9d33fae224e2d424e2bb908042e2bba233fae224e2bb907b42e2bb907942e2bbac7742e2ac907442e2907b7342e2bbac7142e2bb906342e2bb906242fae224e2bb906042e2bbaf5f3b0360) 0xfae2905f3c0360 [] (bq 31 0xebe2bb9d42f0e2bb9c42e2bbae33e2bb9f33fae224e2c324e2bb9c33e2bb969042e2bba28c42e2bb9c8542e2bb9a33e290888342e2bb907f42e2bba633fae224e2da24e2bb907e42e2bba27b42e2bbac33fae224e2bb907742e2bb907542e2a2907442e290777242e2bba2715f51e2bb90835951e2bb90835651e2bb907e5051e2bbac774f51e2bb905f3f51e2bb905f3e0360)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bq 32 0xea15e2905f33e290473b2c51e2bba25f2b51fae224e2c424e2bb5f33e25f503b42e25f3b2c2551e2905f3b42e25f3b251f51e2906b5f42e2905f33e290473b1d51e2905f3b1b51e2905f3b1851e2905f3b1551e2bb90831451fa15bb905f3b0f51e2905f3b42905f3b0f0e51e2905f3b0851e2905f3b060460e2bba99c9051e2bbaca242e9e2bb33e2bb9a908351ebe2bb908051f5e2bb907e51e2bba2907b51e2bbac90770360) 0xe2906b5f2c0460 [] (ns (bq 32 0xd815d2bb24e2b824e2b524e2b324bba524bb9b24e29424e2939033fae224e2bb8f33e2908933e2908833e2907433e2906f5f42fae224e2bb9033e2905f5c42e2905f5142f415e2905f5042e2bbac4f42e2905f4b42fae224e2c824e2c424e2bb9033e29050473b51fae224e2bb905f42e2905f3b3851e2905f3b2d0460) 0xe2bb905f3b0460 [] (bq 24 0xe2906b5f5051e2d9bb33e2bba99042e2bb908042e2bb907b42e2bba633e2bb9d33e2bb9a33fc15fa15f415ea15e4e224e2da24e2d424e2cd24e2c824e2c424e2c324e2bd24f415ee15ea15e6bb905f3b0460)))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe2bb905f3b0f61e2bb905f3b52e2905f3b0f0e61e2bb905f3b0d61e2bb905f3b0c61e2bb905f3b0b61e2bb905f3b0a61e2bb905f3b0961e2bb905f3b0861e2bb905f3b0761fae225e2bb905f3b0661e2bb905f3b0361e2bb905f3b000470e2bb905f3b0660e2bb906b5f51fae224e2c424e2bb905f42e2905f5042e2bb90473b51e2905f3b2c51e2bb5f3b2551e2905f3b1d51bb905f3b0f0560e2d3bb33e2bb9c9042e2bb907e42e2bb907742fae224e2cd24e2c4906b5f0460) 0xfae2905f3b0f0470 [] (bq 32 0xe2bba234fae225e2bb905f3b2b61e2bb905f3b2a61e2bb905f3b2961e2bb905f3b2861e2bb905f3b2761e2bb905f3b2661fae225e2bb905f3b2561e2bb905f3b2361e2bb905f3b2261e2bb905f3b2161e2bb905f3b1f61e2bb905f3b1e61fae225e2bb905f3b1d61e2bb905f3b1c61e2bb905f3b1b61e2bb905f3b1961e2bb905f3b1861e2bb905f3b1661e2bb905f3b1561e2bb90835f52e2bb908343e2bb9a34fae225e2bb905f3b1461e2bb905f3b1361e2bb905f3b1261e2bb905f3b1161e2bb905f3b100470)) 0xe2bb907b3b2b0470 [] (ns (bq 32 0xe2bb905f4652e2bb905f4452e2bb905f4252e2bb905f4152e2bb905f4052e2bb905f3d52fae225e2bb905f3b3b61fae2bb905f52fae225e2bb905f3b3861e2bb905f3b3661e2bb905f3b3561ebe2bb905f52e2bb908043e2bb9d34fae225e2d425e2bb905f3b3461e2bb905f3b3361e2bb905f3b3261e2bb905f3b2f61e2bb905f3b2d61e2bba29043e2bb90835f52fae225e2bb9034e2908534e2906b5f43e2905f503b52e2bb905f342c61e2bba2905f2b0470) 0xe2905f50473b0470 [] (ns (bq 32 0xfae225e2bb905f5c52e2bb905f5a52e2bb905f5952f5e2bb9043e2bba634fae225e2da25e2bb905f5852e2bb905f5752e2bb905f5652e2bb905f5352e2bb905f5152e2bbac9043e2bb908343fae225e2bb9034e290855f43e2bb90585052e2bbac9043e2bbac34fae225e2bb905f4f52e2bb905f4e52e2bb905f4d52e2bb905f4c52e2bb905f4b52e2bb905f4952e2bb905f4852fae225e2c825e2bb905f473b0470) 0xfae2bb905c3b0470 [] (bq 27 0xfae225e2bb908343e2bb908043e2bb907e43e2bb907d43e2bb907c43e2bb907b43e2bb907843e2bb907743e2bb9034e290837443e2bb907143e2bb907043e2bb906f43e2bb906d43e2bb906c43fae225e2cd25e2bb906b43e2bb906a43e2bb906843e2bb906643e2bb906543e2bb906443e2bb906143fae225e2bb905f5f3b0470))))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xe2bba434fae225e2bba234e2bb9d34e2bb9c34e2bb9b34e2bb9a34e2bb9734e2bb9534e2bb9434e2bb9334fae225e2bb909043fae2bb34fae225e2bb908f43e2bb908d43e2bb908c43f0e2bb34fae225e2c325e2bb908b43e2bb25e2ac908943e2bb25e2a2908843e2bb908643e2bbac34e2bba234fae225e2bb9034e2bb8b855f3b0470) 0xe2bba5905f3b0470 [] (bq 32 0xe2da25e2d925e2d825e2d725e2d525e2d425e2d325e2d225e2d125e2ce25e2cd25e2cb25e2c825e2c625e2c425e2c325e2c225e2c125e2be25e2bd25e2bbbb34e2bbb834e2bbb634e2bbb534fae225e2bbb434e2bbb334e2bbb134fae225e2bbac34e2bba934e2bba6905f3b0470)) 0xe2dbbb905f3b0470 [] (ns (bq 32 0xfafa25faf525faf025faeb25fae2e234fae2db34fae2d534fae2c434fe16fd16fc16fa16f916f716f516f416f316f116f016ef16ee16ec16eb16ea16e916e716e616e416e2e225e2e125e2df25e2ddbb905f3b0470) 0xfcfae2905f3b0470 [] (ns (bq 32 0xe2bb909043e2bb908b43e2bb908543e2bb908343e2bb906b43e2bb905f5f52e2bb905f5852e2bb905f5052e2bb905f4f52e2bb905f4752e2bb905f3b3b61e2bb905f3b3461e2bb905f3b2c61e2bb905f3b2b61e2bb905f3b2561e2bb905f3b1d61e2bb905f3b1461e2bb905f3b0f0570ebe2bba29052e2bb9c908b52ebe2bb34e2bba290835f61e2bb907e5f5861e2bb90775f4f61f5e2bbac9052e2bba9908b52f5e2bb34e2bbac908352f0e2bbac43f0e2bb34e2bbaca243fdfae2905f3b0470) 0xe2bba2905f3b0570 [] (bq 5 0xe2d525e2c425e2bbbb34e2bbb434e2bbac905f3b0570))))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (bq 5 0xfa16f516f016eb16e2e2bb905f3b0570)

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0xe6e2bba25f0360 [] U_1) 0xe2bb906b5f0460 [] (ns U_2 0xe2bb90845f3b0470 [] (ns U_3 0xe2dbbb905f3b0570 [] U_4)))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xe6e2bba25f0360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xe2bb906b5f0460)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xe2bb90845f3b0470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xe2dbbb905f3b0570)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4)))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L2

namespace L3

noncomputable def L_ : List ℕ := [0,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,26]
noncomputable def M_ : ℕ := 524287
noncomputable def Y_ : ℕ := 523712
noncomputable def XS_ : List ℕ := [87252,366950,123270,393720,523776]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x20000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000000020000000008000000002000000000800000000200000000080000,0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000),(0x2000000001800000000e000000007800000003e00000001f800000007e00000001f800000007e00000011f000000047a00000011d800000046e000000117000000043800000013c000000056000000019000000,0x7ffff),(0x13,0x2ac),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12),(0x13,0x12)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,523712),(1,523712),(2,523712),(3,523712),(4,523712),(5,523712),(9,523712)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffbfffe7fff8fffedfff9bffeb7ff86fff01ffd9bffb07ff2fffe57ffc1bff807fed4ffda1ffa67ff427fe80ffcffff9e7ff227fe40ffc0fff807ff007f9feff3f1fe79bfcc37f966febfdfd7e3faeb7f586fe9a9faebff0ff7e1f8fc30df8003eeff7ddf8fbacdf7353ddb7f9f7ff33fde67e3ccf37996ef32cde6003c0ff781f8ebdfbd57f3aafc755d4ea9a9d5003a0fe741f8e23f9c47e377ddebf7bd57ffaafef5595eaa00cfdf399fe730fc645f8c3fff87fe70f3ce1e00c33f1857e30514e01ffc03f3807e300f8601e0c03a18060300b060128c01a1801e300005ff67bfbed7f79afeeb5fdc6bfb0d7f59afe6a5f9e6bf3c17e71afcc35f966bf1897e002f0f35e186bbbed7779aeeeb5dd66bb9a977112ee005d9e6bb2cd6e59accffd99f6b33cd665beccb3d9966b32c966582cca359906b30cd66182cc2259840b30016059aaafa554d4a30c9445924cb148966912c52248a0cb341960830c1007c200f04016080000ffa7df3cfb76dd6a9b899ffd334ca6600444128186500fc200983fffe7fe1cff6b9fe073fc007e718fcc31f5d63eba87d740fae31f5863ea8c7d358fa6a1f4003e38c7c618f0ff9e1d63c38c7861cf0c31e1843c30078418f0421e0063c00077358eaeb1d4d43830c66598cc23198063228c60618c083180002e9a8557fcaaeb155d42a9ba5535caa6a154d02a98855210aa2a154502a88855100aa02154002a18850610a06a140842800045150886a11044220004001070c10aa031430c286085081066010c30c186003040054d0089a811340224801e01029a8053400a28001ff003f00074000c300180002cc004ac0080000d4001a000264004000079000800001c000300005000080000c000100000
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
noncomputable def U_0 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (ns (bq 32 0x3c56c9b3278ad93064f15b25cc9e2b64a993c5a28c2ba0bc56c9b29a0bd16c9b3278ad92c64f168a14a282f15b2909282f15b2907a83031478ad9483c41818a3f56c46f159a90c9e2b6511940d6ca03281b911864f15b188c9e2da2b8e505e2b650993c5b45119a0bc56ca21820bc56ca73278b80a2284178bac8de2d25204804a0f15b2a0c5e2d15118bc5b45d3178b80ae0140) 0xf15b2acae0250 [] (bq 32 0x1e2ea2378b908de2da2378b448e0628f15b11bc56846f159a90c9e2b651993c56ca23278ad93464f15b250ca0628f15b23cca0628f85b11bc5688c3278bc08de2db3a98105e2b6521940d6c8c2fa0bc56ca42f20bc5b6b63278ad95464f15b290c9e2b64d993c56c983278ad91864f15b20cba82f15b214b883035b230b282f170ad8ae0250)) 0xf177a90c00250 [] (ns (bq 32 0xf15b260cde2d14614416a2f15b230c0095178ad936510380d81e2b65218008a0f15cad94882f15b290c9e2b64a193c56c8f3281ad91864f15b1a8c9e2a43218105e2b64617505e2b64d95d05e2d24294505e2b65212505e2b6520f10606b652193c56ca21ca0ad948600a00d41e2ee74ad905e2e92378b416c64f15b2a54882f1692d8c9e2b654a8905e2b65126d05e2b65226505e2b65125d05e2ee2378b656c64f15b2a8c00250) 0x1e2b646170160360 [] (ns (bq 32 0xf15b29072215178ad918390fa8bc56c8c1c87945e2b6461803aa2f15b230a21c5178ad918510da8bc56c8c2886945e2b6461442ea2f15b230a2165178ad94866f15d123c56c8c3378ad8ee510aa8bc56ca43005145e2b65218109e2eb2478b4918514278ad948390928bc56c8c30213c56ca41c84545e2b65219bc56c8f33818abc56c8c30213c56c8c2ca13c56ca41e2140c55e2b65219bc56ca03378b9118390828bc56ca41c83545e2b652180160360) 0x1e2b6460e4440360 [] (bq 32 0xf15b26ccde2b64c19bc56c8c3378ad9065119a8bc56c8c288c945e2b65218109e2b64615d09e2b64294460a2f15b290cde2b64618109e2b65599bc56c9b288bd45e2b64618109e2b6520e45ca2f15b290cde2b64a19bc56c8c300b145e2b64614454a2f15b290c084f15b230b884f15b26cae84f170ad8cde2b65599bc56c9b3378ad93066f15b25ccde2b64a99bc5a28c28a13c56ca13378b68a2391428bc56c8c1c89545e2b6460e4460360)))) 0x1e2b652144660360 [] (ns (ns (bq 32 0x78bc091e2db3a99bc5b4743378a30d2514278ad918504278ad94866f1721240c55e2b64619bc56c8a27a13c56ca4272140d6c8c25a13c56ca424a13c56ca423a13c56c5123213c56c5122a13c56ca421a13c56ca421213c56ca420a13c56ca41e0e545e2b65219bc5a248f15b230cde2b64514509e2b64613c70a2f15b290cde2b6461446ea2f15b230c0365178ad918511aa8bc56c8c288d145e2b64617509e2db5b144660360) 0x1e2b63b944720360 [] (bq 32 0xf168923c59848f165123c58248f160123c57648f15d123c56e4903157e8abe055e82af21578ad891e2b52478ad091e2b34619bc56c8b3378b6891e2b64519bc56c893378ad90e66f15b218cde2b64299bc56c843378ad8fe66f15b1f4cde2b63e19bc56c7b3378ad8f266f15b1e0cde2bb3b944720360)) 0x1e2d446144720360 [] (ns (bq 32 0x1e2d92478b6091e2d75b19bc56caa3378ad94c66f177923c5c848f16d123c5a249031578ad891e2b45219bc56ca33378ad94466f172123c56ca03378ad93e66f15b268cde2d12478ad93066f15b250cde2b64999bc56c9233818abc56c8f3378ad91c66f15b234cde2ef2478ba891e2e42478b8091e2da46144720360) 0x1e2df5b144720360 [] (ns (bq 32 0x3c5b448f15b284cde2b64e23109e2b65222109e2b65121509e2b6509d109e2b6521c509e2b65219909e2b64618509e2b65219bc56c943378ad91e67035b230c084f15b230ba84f15b2a8cde2b65219bc56c983378b4491e2b64617109e2db5b19bc56ca43378ad93666f15b230cde2b64195d09e2b64615909e2b65215109e2b64614d09e2b6461490a04f16d19c21e2d73378bb891e2ec5b144720360) 0x1e2b651230720360 [] (bq 0 0)))))
noncomputable def U_1 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0xf15b290c084f15b29092415178ad918511fa8bc56c8c288f545e2b65223109e2b65219bc56c8f33818abc56c8c288f145e2b64614476a2f15b230a23a5178bb9c666f171b5d6c8508821241456082b03157f3c491e2e35b19bc56cb252213f1e2b65121409e2b63378ad948a142823c56ca04284411ca670478b90ce10f17199bc5da48f1741240dca48f171ad8cde2b653a30720360) 0x1e2b646180840360 [] (ns (bq 32 0x3c5b448f1689240c55e2b62478acd1866f15b228cde2b64499bc56c853378ad8ee604278ad9185f4278ad9185e4278ad9185d4278ad9185b4278ad9185a4278ad94866f15b280cde2e42478ad918594278ad9365728a8bc56c8c30213c56c8c2f93d45e2b6461809aa2f15b290c04b5178ad918512528bc56ca446213c56ca43378ad9185124a8bc56c8c2892145e2b6461808ea2f15b290c084f15b2accde2b64d944860360) 0x1e2e446180a20360 [] (bq 32 0x3c59eb63378ad94aa4427abc56c9b427e3c56c9842813c56c66f15b2912e84fc78b44ce10f16799bc5d248f173923c5bc48f168123c59eb63378ad95266f15b294cde2b64c99bc5b448f15b25d1884f1692d8cde2b64d99bc56c9742a13c56c8c40213c56c973a213c56c8c37a13c5aeb63378ad94c66f15b290cde2b65019bc56c983378ad92866f15b23ccde2ea46180a20360))) 0x1e2d767ad8a20360 [] (ns (bq 32 0x3c56ca44da142208490615820ac0c55f2f12478b9891e2e35b19bc56cb23378ad94866f15b284cde2b64e99bc56c943378ad91e8c4278ad948834278ad94866f15b230ea84f15b290e884f15b290da84f15b290d484f15b230cc84f15b290c884f15b290c06051813c56c8c2ea8bf1e2b646213c56c8c301714608f15b230b2a2f15b290c0585178b496c66f15b26d1884f15b290cde2b646180ae0360) 0x1e2b652278c00360 [] (ns (bq 32 0x3c5a48c288a145e28c288e448a2f15ead91884f15b230a215515b230c051425b290916c8c288e428a2f15b230c084f15b290721002303c5d2e33378b8d9eb64278ad952a14278ad942974628c20560c2b0515820ac0855f82af178923c5e048f175923c5ca48f16d923c5a448f162923c57a48f15c923c56cb63378ad95a66f15b2accde2b652290c00360) 0x1e2b64d944500460 [] (bq 28 0xf169123c5a248f166923c5964903157d8abc455c42ad65b123c56448f158923c5608c3378ad91466f15b214cde2b63b99bc56c713378b4891e2b63699bc56c6a3378a30ca66f152123c51848f136990a284f15b2309e84f15b29082395178ad918511c28bc56c8c288cd45e2b646180580460))))
noncomputable def U_2 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x1e2e62478b3c91e2c52478ae56c66f162ac0cde2b64ba3109e2c55b1b509e2b65219bc56c8c3378ad8da66f146190c084f15b230b2515178ad9185124a8bc56c8c288f14608f12478af56ca44278b497a66f171923c57ab63378ad9428c4278af56c774278af518644278ad948604278ad9185c4278ad918574278b5d6c66f15b290cde2b65019bc56c983378ad92866f15b23ccde2e446144720460) 0x1e2d262a30a20460 [] (bq 32 0x1e2b64612c72106178ad918511c83d85e2b646144720e6178ad918511c83585e2b646144720c6178b496c68f15b26d1886f15b230c0515278ad94868f15b230a2395278ad918511802d85e2b646144720a6178ad918511c82585e2b64614472086178ad918511c81d85e2b64614472066178ad918511c80008e0f15b230a23903303c58ab646213c56c8c3014545e2bd5b23109e2b65219bc5a448f15b230cde2b63699bc51864288e5456c8c288e4280560823c491e2bd5b19bc56ca44618145e2c55b29109f8f169230a20460)) 0x3c56c8c288e4200470 [] (ns (bq 32 0xf15b230ae86f16dad8d1e2b6521a3c56c9b3478ad91868f15b20ca2395278ad91851180a185e2b64614472276178ad918511c89985e2b64614472246178ad918511c88585e2b64614472206178ad918511c87585e2b64614472196178ad918511c86185e2bd5b230a2a4f15b230a2390ab0bc56c8c3014549e2b6521a3c56c8c288e428c2f15b230a23909b0bc56c8c3014549e2b64614472126178ad918511c84585e2b646180a2a4f15b230a23c5278b956c68f15b2911886f15b230c086f15b290d1e2b6479a40d6c8c288e4200470) 0x3c56c8c30144500470 [] (bq 22 0x3c56c8c288e466c2f15b230a23918b0bf1e2b64621bc56c8c3014549e2b6461710de2b6521a3c56c983478b4495e2b64614472306178ad94868f15b230a23917b0bc56c8c288e45cc2f15b230a23916b0bc56c8c3014549e2b6461810de2b6521a3c56c943478ad918511c8b185e2b646144722b6178ad918511c8a585e2d25b1a3c56c9b46144500470)))
noncomputable def U_3 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns (bq 32 0x78ad918584378ad918574378ad918554378ad918544378ad94868f15b230a25152843c56c8c4378ad9185127a93c56c8c2893949e2b6461449aa4f15b230a24c52823c56c8c4378ad94868f15b280d1e2e42578ad9185125a93c56c8c2892549e2b6461448ea4f15b230a2445278ad9185121a93c56c8c2890949e2b6522310de2b6521a3c56c8c2890549e2b64614480a4f15b230a23e5278ad918511e293c56ca43478ad918511c8e58610f15b230a2a4f15b230a2391c30bc56c8c288e46c0470) 0x3c56c8c2c944720470 [] (ns (bq 32 0xf15b230f486f15ead8d1e2b6461dd0de2b6461d90de2b6521a3c56c8c3aa1bc5b6b63478ad94868f15b26cd1e2b6461a3c56c833a21bc56c8c39a1bc56c8c3921bc56c8c38a1bc56c8c3821bc56c8c3721bc56ca43478ad9186d4378ad9186c4378ad9186b4378ad94868f15b230d486f15b230d086f15b230ce86f15b230cc86f15b230ca86f15b290d1e2b6461910de2b64618d0de2b6521a3c56c8c3021bc56c8c2e144720470) 0x3c56c8c3f144720470 [] (bq 32 0x78ad96068f15b2bcd1e2b6571a421e24af15b2b4d1e2b6561a3c56cab3478ad94868f15b284d1e2b6501a3c56c9e3478ad93a68f15b26cd1e2b64c1a3c56c973478ad92a68f15b250d1e2b6489a3c56c903478ad91e68f15b23118870878ad8d1e2b6462290de2b6462210df8f15b1a3c56c8c42a1c09e2b63478ad94868f16d12bc56c8c41a1bc56c8c4121bc56c8c40944720470))) 0x3c56cb146144720470 [] (ns (bq 32 0x1e2e22578b8495e2dd2578b7095e2db2578b6895e2d72578b5895e2d52578b4c95e2d22578b4495e2cf2578b3895e2cd2578b2c95e2c92578b2095e2c72578b1895e2c52578b1095e2c32578b0895e2bf2578af895e2bd2578af095e2b92578ae095e2b65b1a3c56cb246144720470) 0x3c5c6b646144720470 [] (ns (bq 32 0x210f1729a421e2db34843c5a469088212c2c5a142d0916840b41c5a0c2d0516820b40c5a042d0116800b3fc59fc2cfc167d8b3e859f22cf7167b0b3d459e62cf17892bc5e04af17592bc5cc4af17292bc5c8b646144720470) 0x3c56ca44d944720470 [] (bq 28 0x78ad9186028a93c56c8c2892482c30478b956c86f171ad95a870478ad9488c5278ad9428c41a9411e2b63478ad9488c3029409e2db5b21bc5aeb656a1c205a0c2d0416810b3f059e2f12578bc095e2e52578b6c95e2d22578b1495e2bd2578ad96c68f15b2b4d1e2b6559a3c56ca45221bc56ca44f21c09e2b64d944720470))))
noncomputable def U_4 : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (bq 32 0xfc78b496c86f167ad95a86fc78ad9368c5278ad92e8c41a94205a0a2d0416810b3f059e2f12578bac95e2e52578b6c95e2d22578b1495e2bd2578ae495e2b65b1a3c56cad3478ad95668f15b290d1e2b64d9a3c56c8c4621bc56c8c41a1bc56c8c3a21bc56c8c36a1bc56c8c3221bc56c8c3018149e2b646180b0a4f15b230c05128b0bc56c8c3021bc56c8c2c944960470) 0x3c56c8c288e4160570 [] (bq 29 0x840b4105a042cfc1678bc495e2e52578b6c95e2d22578b1495e2bd2578ad96c68f15b2b4d1e2b6521a3c56c9b3478ad9188c4378ad918834378ad918744378ad9186d4378ad918644378ad918604378ad9185128a93c56c8c2892d49e2b64614482a4f15b230a2391cb0bc56c8c288e460c2f15b230a2391630bc56c8c288e450c2f15b230a2390a30bc56c8c288e4200570))

noncomputable def T_cert : BinaryTree (ℕ × List ℕ × List (ℕ × ℕ)) := (ns (ns U_0 0x206b652230720360 [] U_1) 0x1e2da46144720460 [] (ns U_2 0x409e2b646144660470 [] (ns U_3 0x3c56c8c30144860470 [] U_4)))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : tallB P_ U_0 = true := by decide +kernel
theorem c_1 : tallB P_ U_1 = true := by decide +kernel
theorem c_2 : tallB P_ U_2 = true := by decide +kernel
theorem c_3 : tallB P_ U_3 = true := by decide +kernel
theorem c_4 : tallB P_ U_4 = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x206b652230720360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x1e2da46144720460)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x409e2b646144660470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x3c56c8c30144860470)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : tallB P_ T_cert = true := (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4)))
theorem hT_cert : ∀ x, tmem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert
end L3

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
theorem N_1 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 F_1 s → 10 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 6 F_1 9 := size_mono h (by omega)
  obtain ⟨b, s1, hs, h2⟩ := e2_at 5 F_1 (0 : Fin 6) 9 ⟨pt 6 12, by decide +kernel⟩
    (fun b => match b with
      | false => ⟨pt 5 11, pt 5 0, by decide +kernel⟩
      | true => ⟨pt 5 11, pt 5 0, by decide +kernel⟩) h1
  cases b
  · have := N_2 s1 h2
    omega
  · have := N_3 s1 h2
    omega
theorem N_0 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 F7 s → 11 ≤ s := by
  intro s h
  by_contra hlt
  have h1 : PEqualNP.MetaComplexity.HasCircuitSize 7 F7 (9 + 1) := size_mono h (by omega)
  have h2 := restrict_le 6 F7 (6 : Fin 7) false 9 ⟨pt 7 0, by decide +kernel⟩ ⟨pt 6 22, pt 6 0, by decide +kernel⟩ h1
  have := N_1 9 h2
  omega

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 6]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := N_0

end PEqualNP.Outside.V_meta_112349__k11_aux

theorem PEqualNP.Outside.V_meta_112349__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325943885627392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112349__k11_aux.upper, PEqualNP.Outside.V_meta_112349__k11_aux.lower⟩
