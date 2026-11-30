import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108931__k10_aux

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

inductive BT where
  | lf : BT
  | nd : BT → ℕ → List ℕ → List (ℕ × ℕ) → BT → BT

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

def BT.memK : BT → ℕ → List ℕ → Bool
  | .lf, _, _ => false
  | .nd l c k _ r, e, x => (Nat.beq e c && leqL x k) || (if Nat.blt e c then l.memK e x else r.memK e x)

def BT.mem (T : BT) (x : List ℕ) : Bool := T.memK (keyL x) x

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l _ k _ r => l.toList ++ k :: r.toList

theorem BT.memK_toList : ∀ (T : BT) (e : ℕ) (x : List ℕ), T.memK e x = true → x ∈ T.toList
  | .lf, _, x, h => by simp [BT.memK] at h
  | .nd l c k _ r, e, x, hm => by
      simp only [BT.memK, Bool.or_eq_true, Bool.and_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he.2))
      · split at hm
        · exact Or.inl (BT.memK_toList l e x hm)
        · exact Or.inr (Or.inr (BT.memK_toList r e x hm))

theorem BT.mem_toList (T : BT) (x : List ℕ) (h : T.mem x = true) : x ∈ T.toList :=
  BT.memK_toList T _ x h

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

def BT.allB (p : List ℕ → List (ℕ × ℕ) → Bool) : BT → Bool
  | .lf => true
  | .nd l _ k h r => l.allB p && p k h && r.allB p

theorem BT.allB_memK (p : List ℕ → List (ℕ × ℕ) → Bool) : ∀ (T : BT) (e : ℕ) (x : List ℕ),
    T.allB p = true → T.memK e x = true → ∃ h, p x h = true
  | .lf, _, _, _, hm => by simp [BT.memK] at hm
  | .nd l c k h r, e, x, ha, hm => by
      simp only [BT.allB, Bool.and_eq_true] at ha
      simp only [BT.memK, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with he | hm
      · exact ⟨h, by rw [leqL_eq x k he.2]; exact ha.1.2⟩
      · split at hm
        · exact BT.allB_memK p l e x ha.1.1 hm
        · exact BT.allB_memK p r e x ha.2 hm

theorem allB_nd {p : List ℕ → List (ℕ × ℕ) → Bool} {l r : BT} {c : ℕ} {k : List ℕ} {h : List (ℕ × ℕ)}
    (hl : l.allB p = true) (hk : p k h = true) (hr : r.allB p = true) : (BT.nd l c k h r).allB p = true := by
  simp only [BT.allB, hl, hk, hr, Bool.and_self]

theorem cover_allB {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (hT : T.allB p = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true :=
  fun x hx => BT.allB_memK p T _ x hT hx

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

def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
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

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(nextF m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, mono1OK_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [nextF_eq, hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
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
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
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

noncomputable def L_ : List ℕ := [20,23,25,26,27,29,30,34,43,44,53,57,58,61,65,66,69,72,75,76,80,81,83,84,87,88,93,98]
noncomputable def M_ : ℕ := 268435455
noncomputable def Y_ : ℕ := 266347088
noncomputable def XS_ : List ℕ := [90533174,155488730,92874339,101596028,133184639,134233984,268419072]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000,0x20000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001000000000000020000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001000000000000020000000000000400000000000008000000),(0x100000000000003000000000000070000000000000f0000000000000f0000000000002f0000000000002f000000000000ae000000000001ac000000000001a8000000000005a000000000000db000000000001d9000000000001dd000000000005d510000000000dc520000000001de540000000003da580000000007d241000000000fc272000000001fe214000000001fa2d9000000001f2342000000001e2075000000001c261a00000000182ac4000000001033780000000,0xfffffff),(0x1c,0x5e8),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,266347088),(1,266347088),(2,266347088),(3,266347088),(5,266347088),(7,266347088),(8,266347088),(10,266347088),(11,266347088),(12,266347088),(14,266347088),(15,266347088),(16,266347088),(17,266347088),(18,266347088),(19,266347088),(20,266347088)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffffffcfffffe3fffffdafffffb6fffff80fffff7ffffff7effffe7fffffdffffffdfeffffd7fffffc7fffffc00ffffbfeffffb7cffffb00ffff87cffff7fbffff7dafffef77fffee25fffed36fffed00fffec36fffe934fffe663fffe600fffe463fffe422fffe260fffe200fffd9fffffd99cfffd5dbfffd3dbfffd3dafffd2fffffd2c9fffd1fffffd1dafffd1d8fffd180fffd15afffd158fffd05afffd058fffc804fffc4fffffc483fffc3fffffc380fffc200fffc152fffc112fffc110fffc07ffffc05afffc042fffc040fffc000ffebfffffe91daffe8000ffe3fffffe0000ffdbfffffd91daffd8000ffbeea7ffbc000ffabeffffa8000ff93fffff93f80ff90000ff6fdffff6c000ff5fdffff5d1daff5c000ff57fffff54000ff4bfffff4bfdaff4bdffff4bddaff4bc7fff4b5fbff491daff48000ff1fcffff1c000ff0bcffff03fffff03fdaff03f80ff03effff03e7fff03dffff03cffff03c7fff011daff0105aff00000fcfbffffcfbb7cfcfa663fcf91daf9bb6ebf8f3ffff8f3b7cf8f2663f77fdbef6ffffef6ffb7cf6fed36f6fd1daf6f7ffef6f7b7cf6f6d36f4ebffef4ebbfef4ebbfcf4ebbdaf4ebb7cf4eb3faf4e91daf4e8000f44bbdaf44b9fef4491daeffffbdebfefa5ebbfeedebb7fa5e9ebbfde7efbfce4ebbfce0ffbfce0ffb7ce0efbfce0ebbfce0e3ffce0e3f80e0e3bfce0e3b7ce0e11d8e0e0000e003ffce003fd8e003f80df9e6e3df5edb7defeff7dedffffdedef77deded36dede663dedd1daded7ff7ded6f77ded6d36ded6663dcdbffbdcdb7fbdcdb7dadcda663dcd91dadcd8000dc9a6e3dc4b5fbdc491dad8fe7e3d8fe663d8ba6e3d89e6e3d893fe3d893f80d8937e3d8926e3d892663d890000d803fe3d803fc2d803f80d6fefb7d6fefb6d6fed36d67edb6d65fffed65fdfed65edb6d65ed76d65ed36d65d1dad65c000d657fb6d657f80d657db6d656fb6d656f36d656db6d656d36d654000d64bdfed64ac36d6491dad603fb6d603f92d603f80d602c36d4cb3fad4c91dad45b5fad4591dad44b9fed4491dad013fa2d013f80c083fe0c043fb4bffd7dbbfbd6cbbf7dd9fbdfd3dbbde93dbbde91dbbde91dabda92dbbd491dbb76d9deb76d1dab5691dab4e93daafedbdda9fd3c9a9e93d9a9abfffa9abfc9a9a92c9a9a8000a903fc9a7fdb9ca76ffffa76ff9ca76d99ca76c000a703f9ca327f84a1290889ffd7db9ffc7839f5d5db9f5d1db9f5d1da9f495db9f1ffff9f1ff839f1d4db9f1c4839f1c0009f03f839d491db9cc93db9c595db9813f83974d1da965d5da9617f8294fd3da94fd1da94e93da94d93da946d1da945d1da944bfff944bfda944bf80944bdda944bbda944b7da944b5da944b3da94495db94495da94493db94493da94491da94491d89449180944915a944915894490da944905a944905894481da9448152944811294480da944805a944804294480009443f9294411da94411d2944119294091da94090da94080829403fda9403f929403f8094037da940365a94011da940105a90411da9003fc29003f829003f8090011c28b17f818908081870c08084491da84491d8844919880fffff80fff8080fefa580fd3d880fc38080fc00080b7f8080a8280806c18080491da80491d880481808043fd880411d88041158801c08080091da80090c88003fff8003fda8003fd88003fc98003fc08003f9c8003f838003f808003f008003e808003e008003d808003c008003b808003b008003780800368080033808002f808002f008002e808002e008002d0080027808002680800260080022008001980800128080011da80011d880011808000480800038080000007ffffff7fffc7f7fffb7f7ffee7f7ffed7f7ffe67f7ffc07f7ffc05a7ffc0007ff7f7f7ff6f377ff3f7f7fe3f7f7fe3c7f7fe3b7e7fe3b7c7fe115a7fe00007fd7f7f7fb7e7f7f93e7f7f93c7f7f9367b7f926637f9105a7f900007f83e7f7f57d7f7f57d7e7f57c7f7f56d367f5515a7f540007f43d7f7f411587f401127f13c7f7f03fff7f03f7f7f03eff7f03e7f7f03d7f7f03cff7f03c7f7f03c7e7f03c7c7f03c5a7f03c367f03c007f0387f7f0387e7f0387c7f0365a7f0347b7f0345a7f02c7f7f02c777f02c377f02c367f02c277f02c257f028347f0247f7f024637f0187f7f0181c7f0145b7f0107f7f0105b7f0105a7f010587f0047f7f0007f7f0005a7f000527f000127f000007ef7f7f7ef7b7c7ef6f777ef6d367ef66637e03c7f7e02c777e02c367bb6e6778f3f7f78f3b7c78f266378f115a78f000078e3f7f78e3b7c7893e7f78926637803c7f76f7f7e76f7b7c76f6f7676f6f3676f6d3676f515a76f400076e3f7e76e3b7c76e2c367657d7e7656d367603c7e7602c3674e3b7e74e3b7c74e105a740387e740105a70f3f7e70f3b7c70e3b7e70e3b7c6f03c3d6bf7f7d6bb7fff6bb6e256bb40256bb40006b02c2568e3b7d66e7b7c60ffb7c60f7b7c60f3b7c60e3fff60e3f7c60e3bfd60e3bfc60e3b7c60e3b5860e3b0060e3a7c60e387c60e337860e335860e2b7460e2a7c60e293460e227c60e226060e115860e105860e007c60e000060c3b7c60a3b7c60a3a7c60a3a6c60a2a6460a2a246083b7c6083a7c60832786043b7c604397c60411586003c7c6003b7c6003b586003b006003a7c600387c600105860000005ed6f775ed6f765ed6f375ed6f365ed6e775ed6d775ed6d765ed6d365ed6c775ed6b745ed67735ed66775ed66735ed66635ed41525ed41505ed40775ed40525ed40005ed2f775ec2f775e966635e92f775e92e775e92c365e926775e926735e926635e900525e56f775e56d775e56d765e56d375e56d365e541525e42d775e401525e02f775e02c775e02c365e000525cd807b5cd27735cd26635c9367b5c926735c926635c9105a5c0347b5c0105a58fe66358d377b58d2f7758d266358d115858b66635893fff5893f635893e635892f6358926e35892663589266258926605892642589260058924635892422589226358922625892260589006358900425890000588266358822625882260581266358124635803c635802663580264258024635800042580000056fed3656f6f3656d6f7656d6f3656d6d3656d41525682e765657fff5657f365657d7e5657d365656fb65656f775656f765656f375656f365656db75656d765656d365656d345656d125656d005656c365656936565693456568345656532565643656564225655158565505a56549365654914565443656541525654136565411256541105654036565401256540005652d365646d365642d365642c365642936564293456401125616c365612d365612c3656124325603c7e5603c365602e365602d365602d125602c765602c365602834560105a560003656000125600010560000054525325442936509266250822625052d365012d225012622501246250124225010000500242248926634892661489262148822614656d3446469344256d344216d364216c2440c337840c2b7440c11584083b604082660408226040800004043b34404397c4042d344042934404115840400004002834400206040020203f01c1f3f0145b3d0105b2f0185d29a804929a02012901049276c01c270181c232480420e135820a3b7c20a12482063b7c206191c1f1c0031f0145b1f004031e54553181266318104031654d16165451216449161616d36161440214491da144915a144905a144815a144805a1442d1214411da144115a1441158144105a14401521440112144005214400001403c5a140365a140345a14011da140115a140105a1401058140005a140005214000121400000104115a10411581040152100264210011da100105a1000042100000210000000b1440108826630882641088024106549140646d360646d1406449140644014060081400fc07f00fc00000e135800e030000b6e2500b4200009020000541000043b580043758004335800411da0041158004105800401500040110004005800400000003fff0003f800003f000003e000003d000003c7f0003c000003b7c0003b0000038000002f000002e250002e000002d360002d000002c0000029000002663000260000024000002200000199c00012c900011da00011580001100000105a00010580001000000048300003800000100000007f000005a000004000000090000008000000700000060000005000000400000030000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 28 i)) 268435455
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
noncomputable def ns (l : BT) (s : ℕ) (h : List (ℕ × ℕ)) (r : BT) : BT := BT.nd l (sk s) (up (sk s)) h r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BT × List ℕ
  | 0, _, l => (BT.lf, l)
  | _ + 1, 0, l => (BT.lf, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BT.nd L c (up c) [] R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BT := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BT := (ns (ns (bq 32 0x32880dbc5812e52ca306911604954b28c1a445811652bf244580ff2b41861bf203580ff3540f61ca203689604894704af6445810b28c12e33fcd500d8328c0a4b33ca22a6f0cf2880db333d1a0324ca1f16896042ca203689484f14728c1a4f33ca22e6f0cf2880da25813151ca22e6f0cf2880da25813051ca1f16f1604b94728c1a4b33911f166d604954728c164433ca30580ccf28a4c932880da233ca2036856048946447c59b5811651bf24b580ff2b546fc911604950afc911604581800982fc92d604940150) 0x32880da25813c0600370 [] (ns (bq 32 0xca203580ff3548161ca203580ff2b48061ca2036f1603fc7061ca2036f1604c46461ca1f16f1604f14b2880dbc5812f52ca2036f19943ca2036f18643ca203655603fc5e61ca2036f1604c45c61ca2036f1604f05961ca1f16f1604f14b2880dbc5813152ca2036f1604c14afc80d604f0ff52bf24f25bf22e25bf203580d2fc80d433fd0efc80d603b0d552bf203580ff2c14afc80d603fcad155872880da2580ff0fd87287c5bc5810f2880dbc5553c52ca2036f1604c54afc80d603fcad0c186fc9113f3fcd552bf244580ff2b42261ca2ff910d2fc91097288a5bc5813c0600370) 0x328912034fd162340370 [] (bq 32 0x2fc9120334ca203689603fcb561ca203689603fcb461ca203689603fcb061ca203689603fcaf61abe4480d9b5814b28c1a4b34ca30525ca30425c12fc25ca27225bf24f910d328bf8970bbf096fc91096fc8a60334ca203688d32880da134911f166d6043bf24480d433fd4afc912035810f289120350cec2b5872880da25812252ca305910d328c160334ca29325ca203689603fca961ca203685603fca861ca24480d953fc9161ca2036896043ca2036f1544f14b2880dbc5812e2340370))) 0x328c1244580ff2d40370 [] (ns (bq 32 0xca2036894343ca203689423fd4b2880da2580fc52ca2036896043ca2036f1543dd4b2880da25810f2880dbc550f652ca203689603c94b2880da2580f152ca203689603b14b2880da2580eb355872880da2580ff34d872880da2580ff345872880da2580ff341872880da2580ff33d872880da2580ff335872880dbc580ff31587288b89728899bc34ca2036e4d32880da25810f2880dbc57cff52ca2036f1603f0c361ca203685603fcc261ca30693cd3288b9bc34ca203689603fcc161ca22e6f0d32880da2580ff301872880da2580ff2f1872880da2580ff2e9872880da2580ff2e00370) 0x32880da2520ff3540370 [] (ns (bq 32 0x3288ac97288a9bc34ca2036ccd32880db134ca203694d32880da334ca2ce25ca2ac25ca29325ca22e25ca22625d185b2816c285afc80c97287f497287f097287ec97287e097287c5a234ca203684d3288b99f34ca203678d32880d9d5810f2880da257d0f2880da256d0f2880dbc5690f287f497287f1bc5510f28c124434bf24480cd32880da2524ff3540370) 0x2fc92dbc580ff3540370 [] (bq 32 0xca2036f1604694b2880dbc5811852ca304910d2fc9120334ca2036896043ca24480d434594b2880dbc34ca20368960450ff61ca203689603fce561ca2036f1603fce261ca203689603fcd961ca203689603fcd861ca203689603fcd661ca2af92dbc43ca2bd25ca2af80da243ca2036898f5814b2880da25812f52ca203689604894b288b9bc5810f52ca2e725ca2d925ca2d325ca2d280da243ca2ea80da143ca2036899043ca2036898643ca30225ca2ff92cd328bf496fdbf096fc8a203580ff3540370))))
noncomputable def U_1 : BT := (ns (ns (bq 32 0x3289120334ca2036f1a25812261ca2447c5bc5811e61ca2447c5bc43d2a4480d9b5811661ca22e6f1604f11061ca24480dad6194b28a86036b50f28aa89728aa49728a889728a66036890e919120366d0f28912036510f289120364d0f2880da260d6052ca203688d32880da134ca203675604f14b2880da25813652ca203689604d54b2880da25813252ca2036f0d32880da25812e52ca2036f1604b54b2880dbc5812b52ca304910d2fc9120334ca203689604954b2880da25812252ca2036f1604814b2880da25811e3fc0370) 0x33cca203689604880370 [] (bq 32 0xca302911f143ca24b80dbf43d245b46cf0974ace097459120334ca2447e8d328911f234cf32825ca24b25ca2447c4d328911f06f10f4aca20334ca203745a243911f16f19b5814b28912036f1564f18728c1a4480d0f3cca0972893c9728912036f10f289120367d604c58737ca09728912036f1604c1874aca2036f1604b9872892e0334ca2447ecd328911f16f10f4a9120366d604958728912036f10f289120367d6048d873cca09728912036f1604880370)) 0x328912036518f5800370 [] (ns (bq 32 0x328c2c970a9120334ca203689603a8d561ca2036f1603fccd61ca203689603fcc361ca306911603fcc161c2a4480d603fcbc61ca30b80d603fcb861ca24480d493fcb561bf24480d603fcb061ca304910d328958970a16bf24480cd32880da234ca2035a9603fd4b28912034fcea2b5872880da2580ff2a587289d24480d6052ca260912033547a61ca19f580ff3554b286f1603fcc1191870a16bf203580ff3545561ca244580ff3543c61ca203580ff3543861c2a03580ff3543061c12442580da2580ff3542a6180d9b580ff35413011c328b209728b0e447c5bc5800370) 0x328c1244580ea3540470 [] (bq 6 0x2fc9120350d0f28c12445050f28c124434bf24480cd32880da24fd0f286f16044cff3540470)))
noncomputable def U_2 : BT := (ns (bq 32 0x30bc289728c149728bf8970a93c972016c2a4425bf22925ca21a25ca21980cd32880dc534ca203710d3289ac9738840973516cb6036f0d32880db934ca2036c8d32880dac34ca2036acd328c14972880c9728785a234ca203684d32880d9c34d3e0366cd328c10970a80d6d5810f2880dbc57d0f28c1a445790f2880dbc56d0f2880dbc5350f2880dbc530ff3540470) 0x328c2e03580ff3540470 [] (bq 25 0xaf64480d9b43ca2b780d6d5814b288d5bc5811252ca24480d604154b28c12ea34ca3049824443ca30b980d328b665634c2a609120343ca2e825ca2e680dbc43ca2ea25ca26080da243ca304afcd328c124f34ca31a25d505b4dc18974a16ca304910d3049123634ca244858d328c409728c389728c3203580ff3540470))
noncomputable def U_3 : BT := (ns (bq 32 0xca304910d328c2c970a9120334ca203689603fcd561ca24480d603547a015c3499120334ca2447ecd328911f16f1604f1873cca09728912036f1604c987289120334ca244785bc5813161ca304a7cd328c1a7534ca3049d24443ca30ba7cd328c2e7434c2a9f25c2a749120343d5c5b54a7c97289ca446f10f28a7c97289d2036890f28a7e4467d6052ca29f911bc5794b28c124434ca30b25c2a4480cd32880da25813c52ca2036f1604b94b28912034fd163fc0470) 0x328ade4480d603540570 [] (ns (bq 32 0xca24480dbc5812562ca24480dbc5811e62ca24480dbc5811662ca2af911bc5814f28bfe4435bf24426ca2296f0d72880da2580ff3558b28c1a44580ff2b58b2880dbc5813c1798b2880dbc5813c1558b2880dbc5813c0c01871ca24480dbc5813c059c72880dbc5813c3fd8b288249b2880dbc580ff3558b2880dbc580ff2b41371ca2036f16044ca2036f1433fcd5049c72880dbc580ff3541071ca2036f1604f0ff62ca2ea80dbc44ca2036f17944ca30680cd7288b89b288209b2880dbc35ca20366d6044ca2036f1493fcd562ca2036f1603fcad03dc72880da2580ff3540e71ca2036f1603fcd50240480) 0xca2447a1bc5813c0600480 [] (bq 21 0x32880da2580ff3542a71ca203689603fcd5091c728abe446f16053ca2cf911bc44ca2ff910d6fc9109b288a5bc35ca2036896044ca2036f15444ca3069113f3fcd562ca306911603fcad089c72880da2580ff3541f71ca203689603fcd5071c728912036f1604f01971ca24480dbf44ca30626ca2b3910d73cca09b2892c9b289120335ca2447adbc5813c0600480)))
noncomputable def U_4 : BT := (ns (ns (bq 32 0x3287c5bc35ca2036d0d72880dad35ca203688d72880da135ca20367d6044ca2036f15e44ca2036f15544ca2036f14b44ca2036f14944ca2036f1433fd4f2880dbc580f653ca2036f1603c94f2880dbc580ec3558b2880dbc580ff3458b2880dbc580ff33d8b2880dbc580ff30d8b2880dbc580ff3098b2880dbc580ff3058b2880dbc580ff2f18b2880dbc580ff2d58b2880dbc580ff2c18b28baa036f11328c1a0335ca2036f0d72880d9b580ff2b58b2880dbc5813c53ca2036f1913548d62ca2036f1603fc3f0c1c72880dbc580ff3542f71ca2036f1604f0ff62ca2036f1603fcd50b80480) 0xca1f66f1603fcd50c00480 [] (bq 32 0xca2036f1603fce562ca2036f1603fcd862ca2036f1603fcd662ca2bd26ca2af80dbc44ca2036f18f5814f2880dbc5812f53ca2036f16041d4f28ba89b28b9c9b28b649b28b4c9b28b4a0335ca2ea7f5bc44ca2036f19044ca2036f18644ca2036f17944ca2036f17244ca2ff80cd72880dbf35ca22e26ca22626ca20826ca20626ca45f2817c785f0a17bf20326ca1fd26ca1fc26ca1fb6f1603fcd50c00480)) 0xca2036f160458ff0c00480 [] (ns (bq 32 0xca2036f1603fcd5135c728912036f1604f18b28ace446f1603544c71ca2036f1603fcd512dc72880dbc580ff3544a71ca203689603fcd562ca2036f1603fcc3125c728912036f1603544571ca24480dbc580d5111c728912036f1603fc4271ca24480dbc580ff105c728912036f1603fc4071ca24480dbc5a14f3cca09b28912036f1603fd8b2880dbc580ff1543f71ca24480dbc580ff0f9c728912036f1603fc3d71ca2036f1603fcd50e9c72880dbc580ff3543371ca2036f1603fcd50c9c72880dbc580ff3543171d2b2880dbc5813c62ca2a926ca2a226ca29980dbc44ca2036f1835814f28baa036f1132880dbc5813c53ca2036f1604d54f2880dbc5812553ca2036f160478ff0c00480) 0xca2036f1603fcd51380480 [] (ns (bq 32 0xca2036f1603d94f2880dbc580f253ca30680cd72880dbc580ec3558b2880dbc580ff3458b2880dbc580ff33d8b2880dbc580ff30d8b2880dbc580ff3058b2880dbc580ff3018b2880dbc580ff2f18b2880dbc580ff2d58b28c1a0335ca2036f1603fcb062ca30680cd7288b89b2880dbc35ca20366d603fcad62ca2036f1604f08d155c72880dbc35ca2036d1603fcd5151c72880dbc35ca20367d603fcd514dc72880dbc5813c53ca2036f1604954f2880dbc581163fd8b2880dbc580ff3558b2880dbc580ff2b45271ca22e6f1603fcd5145c72880dbc5813c3fd8b2880dbc580ff3558b2880dbc580ff2b44f71ca2036f1903fcd51380480) 0xca2036f1433fcd51540480 [] (bq 7 0xca22e26ca05e3680c9a037a19b35ca2035a96044ca2036f14944ca30680d433fcd51540480))))
noncomputable def U_5 : BT := (ns (ns (bq 32 0xca30693cd728c124435ca3068b8d728c189b28c109b28c049b28bfc9b2817c1afc26bf24480cd72880dc235ca203704d72880dbf35ca2036f8d7288b89b288b49b288b09b288989b288209b2817c285efc80c9b287f49b287f09b287ec9b287e09b287c5bc35ca2036dcd72880db435ca2036b4d72880da835ca203689603fcd51540480) 0xca2036f1783fcd51540480 [] (bq 32 0xca2036f1603fcd5161c72880dbc580ff3545771ca2036f1603fcd5159c74aca2036f1604f18b2880dbc5813c4418b28aa49b28a889b28a66036f1132880dbc60d6053ca30680cd7288b89b2880dbc35ca20366d604f14f2880dbc5813553ca2036f1604954f2880dbc5811e53ca2036f160458ff62ca2036f1603fce562ca2036f1603fcd862ca2036f1603fcd662ca2bd26ca2af80dbc44ca2036f18f5814f2880dbc5812f53ca2036f16043d4f2880dbc5810e53ca2e726ca2d926ca2d326ca2d280dbc44ca2036f19044ca2036f1863fcd51540480)) 0xca2036f1603fcd51640480 [] (ns (bq 32 0xca2036f1603fcd5189c72880dbc5813c3fd8b2880dbc580ff53ca2036f1603c8d562ca2036f1603fcbc62ca2036f1603fcad185c72880dbc619132880dbc580ff3546071ca2036f1603fcd517dc74aca2036f1604f18b28b249b28b109b28a949b28a7e036f1132880dbc669132880dbc61d6053ca2036f1604f14f2880dbc5812a53ca2036f1604794f2880dbc581163fd8b2880dbc580ff3958b2880dbc580ff3598b2880dbc580ff3558b2880dbc580ff2fd8b2880dbc580ff2b58b2880dbc5813c2345e71ca24480dbc5812f62ca24480dbc6194f28a86036f1603fd8b288b89b28899bc35ca203689603fcd51740480) 0xca2036f1603fcad1900480 [] (ns (bq 32 0x328af2036f16053ca2036896044ca2036f1543fcd5235c728912036f1604bd8b28912036f18653ca2a180dbc580ff62ca203689603fcd5221c72880dbc580ff3548771ca24480d603fcd5209c72880dbc580ff3548071ca24480d603fcd51fdc72891203580ff2b47c71ca2036f1603fcd51e1c728912036f0ff3547771ca24480dbc3fcd51d5c72880dbc580ff3547271ca24480dbc580d51bdc728912036f1603fc6d71ca26726ca24480dbc580ff1b1c728912036f1603fc6b71ca24480dbc580ff1a9c72880dbc580ff3546871ca2036f1603fcd519dc72880dbc580ff3546671ca2036f1603fcd5195c728a7e036f16053ca2036f1604f0ff62ca30680cd72880dbc35ca20367d603fcd562ca2036f1603fcc11900480) 0xca24480dbc640d52340480 [] (bq 7 0x33cca09b28912036f16053ca24480dbc4fd3c62ca24480dbc5813562ca24480dbc5812562ca24480dbc5811e62ca24480dbc581162340480))))
noncomputable def U_6 : BT := (ns (ns (bq 32 0x328c1a4480d1328912036f1603b18b28c124435bf24480cd72880da2580ff354ad71ca24480dbc44ca24480db4580ff2b1c72880dbc580ff354ab71ca24480dbc44ca24480d9f580ff2a9c73cca09b28912036f1133cca09b289120335ca2036f1a2580ff62ca203689603fcd52a5c728912036f1604f0a471ca24480dbc5813c28dc728912036f1604f0a071ca203689603fcd5279c728912036f1603549b71ca24480dbc580d5269c728912036f1604f09971ca24480dbc580d5261c728912036f1603fc9771ca24480dbc580ff259c728912036f1603fc9571ca24480dbc580ff251c728912036f19a53ca24480dbc61cff245c72880dbc580ff3549071ca24480dbc5813c2380480) 0xca24480dbc580f22b40480 [] (bq 32 0x30a17bf24426ca24026ca23e26ca22926ca20f80cd728911fd35ca2447f0d728911fb35ca2447c5bc44ca24480db744ca24480db444ca24480dad44ca24480da844cf32826ca24480cd72880dbc68913289120367d1328c124435ca30b26d305f4a17ca244269123680cd64480de866d1328912036211328912035a96053ca2036f1605514f28912036f14953ca3069120344ca24480dbc50cff62ca24480dbc580f62b40480)) 0xca24480dbc580ff2b40480 [] (ns (bq 32 0xd7f28c18d728c1a4f911133cca30635ca30626ca30426ca30126ca2ff26ca05f06bf24435ca3068a60344ca24480dc244ca24480dc144ca24480dbf44ca24480dbe44ca30426ca292910d7289122e35ca2448b4d7289122635cf05f3817cdf2826ca30b26ca2e526ca2bc26ca2a126ca29526ca28326ca28226ca26726ca25626ca24b80dbc580ff2b40480) 0xca24480dbc5fcff2b40480 [] (ns (bq 32 0xca24480dbc580f22f1c728912036f1603fcbb71ca24480dbc580ff2e5c728c2c9b28912036f1603fcb871ca24480dbc580ff2ddc728912036f1603fcb671ca3069120344cf32826ca24480dbc44ca24480d9b5814f28912036f1493fcb571ca24480dbc580ff2c5c73cca09b2817bf24426ca22980dbc5814f28912036f1433fd8b28912036f1603b0b071ca24480dbc580ff2b9c728af49b28abe4480dbc53ca24480dbc63d6062ca24480dbc5812f62ca24480dbc5812162ca24480dbc5810f62ca2e726ca2d926ca2d326ca2d2912036f14f28912036f19053ca24480dbc618ff2b40480) 0xc2a4480dbc580ff2f00480 [] (bq 7 0xca24480dbc580ff301c728912036b5603fd8b2880da2580ff354bf71ca24480dbc580ff2f9c728912036f1603fcbd71cf32826ca24480dbc580ff2f00480))))
noncomputable def U_7 : BT := (ns (ns (bq 32 0x328912036d1603fd8b28912036f1603d8cf71ca24480dbc580ff339c73cca09b28912036f1603fccd71ca24480dbc580ff331c72880dbc580ff354ca71ca2036f1603fcd5325c728912036f1603fcc871ca24480dbc580ff31dc728912036f1603fcc671ca24480dbc580ff311c76117cf32826ca2a126ca27426ca24f26ca24480dbc44cf32826ca24480cd72880dbc6896053ca2036f160550ff62ca2036f1603fcf462ca203689603fcd530dc738ca09b28912036f1603fcc271ca24480dbc5813162ca3069120344cf32826ca24f26ca24480dbc44ca24480d9f580ff3040480) 0xca2447f1bc580ff33c0480 [] (bq 32 0xca2447f1bc44ca24480db45814f28912036f13f3d98b2880da2580ff3d18b2880da2580ff3cd8b3cca09b28912036f1603c98b28912036f1603c18b28912036f1603bd8b28912036fd133cca09b2817bf24426ca22980dbc5814f28912036f1433b18b28911f16f16053ca203689603fcea62ca203689603fce962ca203689603fcd5355c728912036f1603fcd471cf32826ca24480dbc580ff34dc728c1a4480d133cca09b289109b288fa036f1603fcd171cf32826ca24480dbc580ff341c728912036f18653cf32826ca24426ca24080dbc580ff33c0480)) 0xca24080dbc580f63540480 [] (ns (bq 32 0xca05efc9109b288a6036f14353ca24480dbf44ca24480dbc5014f28a089b2895a0335ca2447f4d728911fc6f11328c124435bf24480cd72880da25813f53ca2036f0d72880da25813e53ca203689604f14f2880dbc5812e53ca22e6f1604414f2880dbc5810d53ca2036f16042d4f2880dbc5810653ca203689603fcff62ca24480dbc580fe62ca24480dbc580fd62cf32826ca24480dbc580fc62ca24480dbc580f862cf32826ca24480dbc580f762ca2d5912036f14f28912036f19053cf32826ca24480dbc580f63540480) 0xcf32880dbc50cff3540480 [] (ns (bq 32 0xca2036898744ca2036f18244ca2036f17744ca2036f17544ca24480d7044ca2036896d44ca203689605814f3cca09b28912036f15f53ca24480dbc5754f3cca09b28912036f15b53ca24480dbc5654f28912036f15853ca24480dbc5594f5617d572826ca2ea80dbc44ca2036f0d72880da25815453ca2036f16054d4f2880da25815153ca24480dbc5414f28912036f14f53ca24480dbc5394f28912036f14a53ca3069120344cf32826ca24480dbc44ca24480d9b5254f28912036f14753ca2036f160514ff3540480) 0xca2036f18e580ff3540480 [] (bq 7 0x32893c9b289120367d13289120367112447c5bc35ca2036899b44ca24480d9544ca20368991580ff3540480))))
noncomputable def U_8 : BT := (ns (ns (bq 32 0xca30626ca30526ca2ea26ca2d526ca2bf26ca2b326ca2a526ca29f26ca27426ca26e26ca26026ca24f26ca24426ca23626ca21a26ca21826ca20380cd72880deb35ca2037a0d72880de135ca20376cd72880dd935ca20374cd72880dd135ca203730d72880dcb35ca2036f0d72880da26891338ca09b289120335ca2036f1a144ca24480da0580ff3540480) 0xca30b80da2580ff3540480 [] (bq 32 0xcf32826ca24480db544cf32826ca24426ca24080cd728911fc6d1133cca09b28912036c91328912036c11328912036bd1328912036b91328912036b51328912036a91328912036a513289120369d1328912036991328912036911328c164435d845f5f17d6c5f5a17d605f5617d545f5217d385f4a17cf05f3717ca32826ca30f80da2580ff3540480)) 0xca24480db6580ff3540480 [] (ns (bq 32 0x328901fc35cf32826ca24b26ca2447ecd728911fa35ca2447e4d728911f835ca2447dcd728911f635ca2447d4d728911f335ca2447c8d73cca09b2892c9b28911f135ca2447c0d72880ded35ca2037b0d72892deb35ca24b7a0d7288b9e135ca203780d72880dd735ca20373cd72880dc835ca203715bc44cf32826ca24480dbb44ca24480dba44cf32826ca24480db944ca24480db8580ff3540480) 0xca2447f1bc580ff3540480 [] (ns (bq 32 0xca24326ca24126ca24026ca23f26ca23e26ca23d26ca23c26ca23b26ca23926ca23826ca23426ca23326ca23126ca23026ca05efc8a49b288a09b2889c9b2887c9b288789b288649b2884c9b288489b2883c9b288389b288320335ca244808d7289120135ca244800d73cca09b28911fd35cf3287f1bc580ff3540480) 0xbf24480dbc580ff3540480 [] (bq 7 0xc705f1917c5c5f1417c485f0a17c224480dbc580ff3540480))))
noncomputable def U_9 : BT := (ns (ns (bq 32 0xca27726ca26926ca26726ca26626ca26526ca26426ca26126ca25d26ca25c26ca25b26ca25926ca25826ca25626ca25526ca25426ca25326ca25226ca25126ca24b26ca24a26ca24926ca24826ca24726ca24626ca24526d145f3017ca45f2817c945f2317c824480dbc580ff3540480) 0xca27a80dbc580ff3540480 [] (bq 32 0xca32126ce31f26ca31526ca30b26cf05f0bc289b28bf89b3c17c2efc26ca2f826ca2ef26ca2e526ca2e126ca2d126ca2c526ca2be26ca2bc26ca2b826ca2a126ca29526ca28f26ca28d26ca28b26ca28626ca28326ca28226ca28126ca28026ca27f26ca27e26ca27c26ca27b80dbc580ff3540480)) 0xca32680dbc580ff3540480 [] (ns (bq 32 0x3289122e35ca2448b4d7289122c35ca24f26ca22e8a4d73cca09b289122635ca244894d7289122435ca244888d7289120935ca244820d7289120735ca244818d7289120535ca244810d74f17d245f46cf09b4ace09b5117d085f4117d005f3c17cec5f3917ce05f3717cd85f2f17caf2880dbc580ff3540480) 0xca2bf8b9bc580ff3540480 [] (ns (bq 32 0x2ffbf24435ca3068f8d728bfe2880d1328c0a447c51328c1a4f7851328c124435ca30b26c285efc9120374d132891203701133cca09b2892c9b28912036fd1328912036f51328c189b28ace4b35ca30526ca30426c12fc26ca2cd26ca2ab26ca29226ca28926ca27226ca26c26ca26b26ca25e26ca25a26ca25726bf24f910d73c17cdf288b9bc580ff3540480) 0xca2ff91203580ff3540480 [] (bq 7 0xca2ff93e4444cdf28c18d73cca2ff35ca30726ca30326ca30226ca30091203580ff3540480))))
noncomputable def U_10 : BT := (ns (ns (bq 32 0x328b4a4435ca2ea26ca2e7900d728b661235ca2ea26ca2d383cd728b4a0e80d1328b649b28b549b28b4e447f51328b9c9b28b549b28b4a447f1bc53ca2ea912036d14f28912036f19953cf32826ca2bc26ca24480dbc6414f28912036f18b53cf32826ca2a126ca24480dbc6194f28912036f17f53ca24480dbc5e14f28912036f17353ca24480dbc5c54f28912036f16953ca24480dbc5a14f28912036f16753ca24480dbc5994f28912036f16553ca24480dbc588ff3540480) 0xca2d3912036f0ff3540480 [] (bq 32 0x328912036f18653cf32826ca2a126ca24480dbc5812f62ca24480dbc5812762ca24480dbc5812162ca24480dbc5811162ca24480dbc5810f62ca24480dbc5810e62ca24480dbc5810a62ca24480dbc5810762ca24480dbc5810562ca24480dbc5810062ca2ffb4a4480d4f38ca2ea35cf328b9cd755ca2e535cf328b64d73cca2d335cf328b48d728b665635ca2fa26ca2f526ca2f126ca2ed26ca2e926ca2e726ca2da26ca2d926ca2d826ca2d726ca2d6912036f0ff3540480)) 0xca24480dbc581313540480 [] (ns (bq 32 0x33cca09b28912036f1603fcd671ca2e7af4d728b4aaf912036f18b4aca24480dbc6418b55ca24480dbc63d8b28bfeaf9120353ca2af93e4444cf328af4d74aca2bc35cf328abcd728be49b28bd09b28b189b28b049b28af49b28ae89b28ad89b28ad49b28ad09b28ac09b28abe4480d1328af49b28abe447c5bc53af45eaf912036f19b53ca24480dbc6594f3cca09b28b949b28912036f18f53ca24480dbc6256062ca2447c5bc5813c3540480) 0xca244899bc580ff3580480 [] (ns (bq 32 0x328912036f16046d8b28912036f1604658b28912036f16045d8b28c1a4480d133cca09b28912036f113289120366d6053ca24480d604fd1662ca24480dbc581153fdc728912036f1604f0fb71ca24480dbc5813c62ca24480dbc5813b3d9c728912036f1604f0f271ca24480dbc5813c62ca24480dbc5811f3b1c728912036f1603fce771ca24480dbc580ff399c73cca09b28912036f1603fce571ca24480dbc580ff391c728912036f1603fce371ca24480dbc580ff385c728912036f1603fcdc71ca24480dbc580ff36dc728912036f1603fcda71cf32826ca24480dbc580ff365c728912036fd133cca09b2892c9b28912036f1603fcd871ca24480dbc580ff35c0480) 0xca24480dbc5811c3fc0480 [] (bq 7 0xcf32826ca24480dbc44ca24480d9b5812562ca24480dbc5812462ca24480dbc5811f62cf32826ca24480dbc5811e3fc0480))))
noncomputable def U_11 : BT := (ns (ns (bq 32 0xca24480cd72880dbc68913289120367d1328912036556053ca24480dbc5654f2880dbc5815453ca24480dbc5414f28912036f14953ca24480dbc50d3c62ca24480dbc5813b62ca24480dbc5813a62ca24480dbc5813962ca24480dbc5813862ca24480dbc5813762cf32826ca24480dbc5813662ca24480dbc6414f3cca09b28af09b28912036f1604d58b28912036f1604d18b28912036f1604cd8b3cca09b28912036f1604c98b28912036f1604c58b3cca09b28912036f16053ca2036f1604f12e62ca24480dbc5812c62ca24480dbc5812962ca24480dbc5812862ca24480dbc581263fc0480) 0xcf32880da25813c3fc0480 [] (bq 32 0x3289122635cf05f3817cdc5f2fca09b28c2c9b28b949b28b149b28af09b28a849b28a089b289ec9b2899c9b289589b2892c9b2817c285efc9109b289009b288f89b288ec9b288cc9b288a49b2883e0335ca2447f4d728911fc35ca2447ecd728911f735ca2447c5bc44ca24480db444ca24480daf44ca24480dad5813c3fc0480)) 0xca2448b9bc5813c3fc0480 [] (ns (bq 32 0x328a709b28a6c9b28a689b28a649b28a589b28a464480d1328aa6447e11328a6e447c5bc53ca2a526ca29f912036b54f28a7e4480d9f53ca24480dbc6614f28912036f19753ca24480dad61d4f28912036f18553ca24480dbc6114f3cca09b28b949b28912036f18353ca24480dbc5f94f28912036f17c53ca24480dbc5e96062ca2e726ca2d926ca2d326ca2d2912036f14f28912036f19953ca24480dbc6414f28912036f18653ca2ff9120344ca24480dbf44ca304911bc5813c3fc0480) 0xca2a2912036f1603fc0480 [] (ns (bq 32 0x34aca24480dbc5813571ca24480de16f1604c5c74eca24480dbc5818b28912036f1604f12f71d2b2826ca2bf912036f160495c74aca24480dbc5811e71d2b28912036f160459c728912036f1604f11071ca2d9aa4d728b9ea235ca2d2a664480dbc62d3b28912036f18662d5728912036f18362ca2ffa664480d4f3cca2a935cf328a88d74eca2a135cf328a64d728aa65635ca2f026ca2ec26ca2ca26ca2c826ca2c726ca2c326ca2c226ca2a926ca2a826ca2a726ca2a426ca2a3912036f1603fc0480) 0xca24480dbc581554f00480 [] (bq 7 0x328abe4480d134aca24435ca24480df144ca24480de244ca24480dd06f14f4a912036f19b53ca24480dbc63d604f00480))))
noncomputable def U_12 : BT := (ns (bq 32 0xcf05e4480dbc359120366cd6036f16d581124480dbc4fcff53912036f1603a8d562912036f1603fcad6280dbc580ff354556280dbc580ff354300a9c728a7e446f1603fc2471ca29f911bc580ff62ca2d5911bc44ca306911603fcd5089c72880dbc580ff3541f71ca306911603fcd5071c728912036f1604f01871ca2036f1603fcd56280dbc580ff3542a04dc72880dbc581132880dbc4fcff3540f0160328b22bd35ca2c3abcd728af6a235ca2afa664480dbc62ca24480dbc6618f62ca24480dbc63d83581c74acf32835d285f4917d1b2826ca2f726ca2cc912036f1604f00480) 0x912036f1604f0ff0a80580 [] (bq 17 0x32880dbc5813c3fd8b289ba036f16053ca2ea26ca26080dbc44ca30f26ca30626ca21880cd72880dc635ca21026ce05f2880c9b28785bc35ca20366d6044ca2036f13f3fd4f2880dbc580ea3558b2880dbc580ff2b43071ca2036f1603fcd50b40580))
noncomputable def U_13 : BT := (ns (bq 32 0x32880dbc4fcff53ca2036f1603a8d562ca2036f1603fcad175c72880dbc580ff3545a71ca29f26ca27480dbc5814f2880dbc5813c3fd8b289ba036f16053ca2ea26ca26080dbc44ca2036f17944ca30f26ca30626ca21880cd72880dd335ca22e26ca20326ca1e16f0d72880d9b581132880dbc4fcff53ca2036f1603a8d562ca2036f1603fcad155c72880dbc580ff3558b2880dbc580ff2b45171ca2036f1603fcd513dc728912036f0ff3544671ca26e912036f16062ca24480dbc580ff0fdc72891203580ff3543b71ca24480d603fcd50ddc72880dbc580ff3543471ca29f80dbc580ff0c00580) 0xca20366d603fcd51740580 [] (bq 9 0x32880dbc5e51328c3c9b28c189b288620335ca20374cd72880dc635ca23526ca20326ca1e16f1603fcd51740580))
noncomputable def U_14 : BT := (ns (bq 32 0x328c1a4435ca2448620344cf32826ca2bf26ca24f26ca24480cd728911e16f113289120366d132880dbc5b56053ca24480dbc4fcff62ca24480dbc580ea2b5c72880dbc580ff354a671ca24480dbc5813c279c72880dbc580ff3549371ca2036f1603fcd5249c728912036f1604f18b28afe036f1603548d71ca24480dbc580ff1f9c728912036f1603fc7c71ca24480dbc5814f2891203580ff3547a71ca2036f1603fcd51e5c728912036f0ff3547171ca20326ca1e16f1603fcd5191c72880dbc580ff3546371ca2036f1603fcd5185c72880dbc5813c3fd8b2880dbc580ff3545e71ca29f26ca27480dbc580ff62ca2036f160448d51740580) 0xca30f91203580ff2b40580 [] (bq 9 0xca24480dbc580ff2f1c7289120374d1328912036f1603fcb571ca24480dbc580ff2c9c728c1a4480d1328912036f1603fcb071ca26e912036f16062ca2ea26ca260912036f0ff2b40580))
noncomputable def U_15 : BT := (ns (bq 32 0xca24480dbc44ca24480d9b44ca2036f16d4fd4f2880dbc5811253ca2036f1604414f2880dbc5810c53ca2036f160424ff62ca24480dbc580fa62ca24480dbc580f662ca24480dbc580f262ca24480dbc580ee62ca3069120344ca24480dbc580ec62ca2ea912036f14f28c3c9b28c1a4435ca2448620344cf32826ca2bf26ca2b926ca24f26ca24480dbc44ca24480d9b44ca2036f16d5814f28912036f13f3a8d571ca24480dbc580ff345c728912036f1603fccf71cf32826ca24480dbc580ff62ca2036f1603fcd530dc7289120335ca244785bc580ff3040580) 0xca24f80dbc4fcff3540580 [] (bq 9 0xca24480dbc5254f28c3e4480d1328912036f14653ca3069120344ca24480dbc50d4f28c1a4435ca2448620344cf32826ca2bf80dbc4fcff3540580))
noncomputable def U_16 : BT := (ns (bq 32 0x3289120335ca2447859f44ca304910d73cca09b28c2c9b28afc9b2893c9b4a17ca244269123680cd728911e166d132880dbc6491328912035ed1328c3c9b28c189b288620335ca20374cd72880c9b28785bc35ca20366d6d44ca2036f16c44ca24480cd72880dbc35ca2035b56a5814f28912036f15e53ca24480dbc5714f28912036f15753ca24480dbc5554f2880dbc5815453ca24480dbc44ca2036f16d44ca2036f16052cff3540580) 0xca2036f1a2580ff3540580 [] (bq 9 0xca2bf26ca24f26ca244785bc44ca24480db744ca24480db444ca24480dad44ca24480da844cf32826ca24480da2580ff3540580))
noncomputable def U_17 : BT := (ns (bq 32 0xca24f26ca24d26ca24c26ca24b26d5c5f5417d345f4917ce05f2817c285efc17aec5eae9109b289009b288f89b288e89b288d49b288c89b288b89b288a49b288749b288409b2883e0335ca2447fcd728911fe35ca2447f4d728911fc35ca2bf26ca2447ecd728911f435ca2447c5bc580ff3540580) 0xca25680dbc580ff3540580 [] (bq 9 0xca2c026ca2bf26ca2bc26ca2b926ca2a126ca29026ca28e26ca28226ca26780dbc580ff3540580))
noncomputable def U_18 : BT := (ns (bq 32 0xca244785d344ca24480dd244ca24480dd044ca24480dce44ca24480dcd44ca24480dc644ca24480dc344ca24480dc244ca24480dc144ca24480dbf44ca24480dbe44ca2b393cd728c109b28b509b28ac89b28a7a4435ca2448d4d7289122e35ca244898d7289121035d845f5217d3c5f3c17ce05f3717cbb2826ca31f26ca30b26ca2e526ca2df26ca2de80dbc580ff3540580) 0xca24480dd3580ff3540580 [] (bq 9 0x3289589b2893c9b289121835ca24485cd7289121480d1328c3e447fd1328c1a4435ca244861e144ca24f80dd3580ff3540580))
noncomputable def U_19 : BT := (ns (bq 32 0x328912036f18653ca24480dbc5e54f28912036f17653ca24480dbc5c94f28baa036f16d53d7f28c1a4444cf328c3cd73cca30635ca30f26ca306afcd728c449b28c3c9b28c1a4f35ca32226ca31b26ca31126ca30f26ca30d26ca30b26ca05f0fc289b28c189b28c109b28c049b28bfc9b2817c1afc26ca2b7910d728c1a2935ca244870d7289121b35cf32886203580ff3540580) 0xca24480dbc640ff3540580 [] (bq 9 0x328b489b289a09b2899c9b289824480d1328baa447f51328ba89b2898244785bc53ca2ea26ca2609120366cff3540580))
noncomputable def U_20 : BT := (ns (bq 32 0x3289ba60912036f18b28ade448620353ca26e9120374d4f4aca2bf35ca2bfaccd73cca09b28afe6e35ca2bd26ca2b726ca2b126ca2af26ca27126ca26e9120344ca26e911e16f14f28912036f18f5818b28912036f1604bd8b28912036f1604498b28c1aea35ca30f26ca3069824444ca2ea26ca2d99121880d4f28baa4480dd353cf328ba8d728baabf35cf32826ca267980d728baa4f35ca2ea26ca2e726ca2e226ca2d9912036f0ff3540580) 0xca2ea9ba4480dbc3540580 [] (bq 9 0x328a7c9b289d24480dbc5818b28912036f1604f18b28912036f160478ea71ca24480dbc580ff395c728912036f1603fcdf71ca24480dbc580ff375c728912036f1603fcd871ca24480dbc580ff3580580))
noncomputable def U_21 : BT := (ns (bq 32 0xca29f26ca29d26ca29926ca29426ca27826ca27526ca27426ca26a910d728a7e3280d1328a7c9b289d244785bc53ca29f26ca2749120366d4f28912036f18353ca29f26ca27480dbc5b56062ca29f26ca274912036f13f62ca260912036f14f28c3c9b28c1a4435ca2448620344cf32826ca24f26ca24480cd728911e16f113289120366d132880dbc5b56053ca24480dbc4fd3c62ca24480dbc5813562ca24480dbc5812562ca24480dbc5811e3fc0580) 0xca2a2912036f1603fc0580 [] (bq 9 0x328afe9f35cf32826ca2bf26ca2829d0d728a7c9b289d24f35ca2f726ca2c426ca2a9912036f1603fc0580))
noncomputable def U_22 : BT := (ns (bq 32 0xca2448620344ca24480dd344cf32826ca2bf26ca24f26ca24480cd728911e16f113289120366d132880dbc5b56053ca24480dbc4fcff62ca24480dbc580ea355c728912036f1603fcad71ca2036f1603fcd5175c72880dbc580ff3545571ca2036f1603fcd50c1c64480dbc580ff3542a01a03289d26e912036f16071d2b2826ca2bf26ca26e912036f1604f1c728baa9f35ca2ea9d0d728a7c9b289d260912036f18b28c3c9b28c1a9f35ca30f26ca3069d24444ca2a926ca29f9121880d4f28a7e4480dd353d7f28a7e446f1603fc0580) 0xca30691203580ff3540680 [] (bq 2 0x3289824480dbc53ca30f91203580ff3540680))
noncomputable def U_23 : BT := (ns (bq 32 0x328911eb36ca2447a1bc580ff63ca24480dbc580ea355cb28912036f1603fcad72ca2036f1603fcd5155cb2880dbc580ff354300620728912036f1603fcd505e0728912036f1603fcd505a0728912036f1603fcd50560728912036f1603fcd50520728912036f1603fcd572ca2036f1603fcd50a81381ca24480dbc580ff355cb2880dbc580ff354300460728912036f16054ca2036f1604fcff355cb2880dbc580ff3545572ca2036f1603fcd50c00f81ca24480dbc580ff355cb2880dbc580ff3545503a0728912036f1603fcd50360728912036f1603fcd50320728912036f1603fcd502e0728912036f1603fcd502a0728912036f1603fcd572ca2036f1603fcd50c00881ca24480dbc580ff354000164328912036f1603fcd501e0328a7c9b289d24480dbc5818b28912036f1604f0ff71ca26e912036f1603540680) 0x328912036f1603fcd50600590 [] (ns (bq 32 0xca24480cdb28911eb36ca2447a1bc5815328912036f13f3fcd572ca24480dbc580ff2b5cb2880dbc580ff3545572ca2036f1603fcd50c02281ca24480dbc580ff3542181ca24480dbc5813c3fdcb28912036f1603fcd5082073cca09f28912036f1603fcd507e0728912036f1603fcd507a0728912036f1603fcd50760728912036f1604f0ff72cf32827ca24480dbc580ff355cb28912036f1603fcad72ca2036f1603fcd5155cb2880dbc580ff354300720728912036f1603fcd572ca24480dbc580ff2b41b81ca24480dbc580ff3541a81ca24480dbc580ff3541981ca24480dbc5813c3fdcb28912036f1603fcd872ca24480dbc5813c63ca24480dbf45ca30627ca2b3910db3cca09f2892e036f1603fcd50600590) 0x33cca2036f1603fcd50880590 [] (bq 26 0x328912036f1603fcd572ca2036f1603fcd50c02d81ca24480dbc580ff355cb2880dbc580ff354300ae0728912036f1604f0ff72cf32827ca24480dbc580ff355cb28912036f1603fcad72ca2036f1603fcd5155cb2880dbc580ff354300aa0728912036f1603fcd50a60728912036f1603fcd50a20728912036f1603fcd509e0728912036f1603fcd509a0728912036f1603fcd50960728912036f1604f0ff72cf32827ca24480dbc580ff355cb28912036f1603fcad72ca2036f1603fcd5155cb2880dbc580ff354300920728912036f1603fcd508e0728912036f1604f0ff72ca2d5912036f15328c189f28ace446f1603fcd50880590)))
noncomputable def U_24 : BT := (ns (ns (bq 32 0xca20380cdb2880deb36ca2037a0db2880de136ca20376cdb2880dd336ca203730db2880dc636ca2036f1bc45ca2036f19b45ca2036f19145ca2036f18745ca2036f16d45ca2036f160581532880dbc5815154ca2036f1604fd532880dbc5813c54ca2036f160425532880dbc580ff3fd8f2880dbc580ff3cd8f2880dbc580ff3a98f2880dbc580ff3798f2880dbc580ff354d572ca2036f1603fcd52fdcb28912036f1603fd8f2880dbc580ff354ad72ca2036f1603fcd5279cb2880dbc580ff3548d72ca2036f1603fcd5221cb2880dbc580ff3545d72ca2036f1603fcd5155cb2880dbc580ff354490c00590) 0x328842036f1603fcd50c00590 [] (bq 32 0xca24480dbc580ff3543b81ca24480dbc580ff3543981ca24480dbc580ff3543781ca24480dbc580ff3543681ca24480dbc580ff3543581ca24480dbc580ff3543481ca24480dbc5813c3fdcb28baa4480dbc54d7c635818d54634e18d28633c18ce06328ca09f28c7c9f28c3c9f28c189f28ba89f28b549f28afc9f28acc9f28a949f28a7c9f289d09f289b89f289809f2893c9f289109f288d89f28862036f1603fcd50c00590)) 0x328912036f1603fcd50fc0590 [] (ns (bq 32 0x32880dbc580ff3a98f2880dbc580ff3798f2880dbc580ff354d572ca2036f1603fcd52fdcb28912036f1603fd8f2880dbc580ff354ad72ca2036f1603fcd5279cb2880dbc580ff3548d72ca2036f1603fcd5221cb2880dbc580ff3545d72ca2036f1603fcd51545581ca24480dbc580ff355cb28912036f1603fcad72ca2036f1603fcd51545181ca24480dbc580ff355cb2880dbc580ff354551420728912036f1172880dbc645603fcd513e0728912036f1603fcd51320728912036f1604f0ff72ca24480dbc580ff359cb289122636cf32827ca24480dbc580ff355cb28912036f1603fcad72ca2036f1603fcd5175cb2880dbc580ff354551260728912036f1603fcd51220728912036f1603fcd511e0728912036f1603fcd511a0728912036f1603fcd510e07289ba4480dbc580ff0fc0590) 0x32880dbc580ff3ccd51540590 [] (bq 6 0xca2036f160581532880dbc5815154ca2036f1604fd532880dbc5813c54ca2036f160441532880dbc580ff3fcd51540590)))
noncomputable def U_25 : BT := (ns (ns (bq 32 0xcdc6328ca09f28c3c9f28c189f28ba89f28b7c9f28b549f28afc9f28acc9f28a949f28a7c9f289d09f289b89f289809f2893c9f289109f288d89f288b89f288609f2880e0336ca2037acdb2880de836ca203784db2880ddb36ca20374cdb2880dcc36ca2036f1bc45ca24480cdb2880dbc66d172880dbc645172880dbc61d172880dbc5e5603fcd51540590) 0x33cca2036f1603fcd51540590 [] (bq 32 0xca24480dbc580ff3546e81ca24480dbc580ff3546981ca24480cdb2880de16f1603fcd51920728912036f1603fcd518e07289120336ca20376cdb2880dcc6f1172880dbc61d603fcd51860728912036f1604f0ff72ca24480dbc581532880dbc5813c3fcd517a0728a949f28a7e4480dbc54ca24480dbc61d6063ca24480dbc5813c3fdcb3cca09f289d09f2893c9f28912036f1603fcd572ca24480dbc580ff2fdcb28912036f1603fcad1760728912036f1603fcd516e0728912036f1603fcd516a0728912036f1604f0ff72ca3069120345ca2448b8db5f18d60635518d38634aca2036f1603fcd51540590)) 0x328912036f1603fcd51c40590 [] (ns (bq 32 0xcf32827ca24480dbc5815328912036f13f3fd8f28912036f1603cd8f28912036f1603a8d572ca24480dbc580ff2b48d81ca24480dbc580ff3548c81ca24480dbc580ff3548b81ca24480dbc580ff3548a81ca24480dbc580ff3548981ca2a527ca29f912036f15328912036f1875818f28912036f1604f0ff72cf32827ca24480dbc580ff355cb28912036f1603fcbf72ca24480dbc580ff2b48881ca24480dbc580ff3548681ca24480dbc580ff355cb28912036f1603fcad2160728912036f1603fcd52120728912036f1603fcd520e0728912036f1603fcd51fa0728912036f1603fcd51f60728912036f1603fcd51f20728912036f1603fcd51ee0728912036f1603fcd51ea0728912036f1603fcd51e60728912036f1603fcd51da0728912036f1603fcd51d20728912036f1603fcd51cc0590) 0x328b564480dbc3fcd52340590 [] (bq 6 0xca24480dbc5813c3fdcb28912036f1603fce572ca2bf27ca2b3912036f15328912036f1915818f28912036f1604f0d52340590)))
noncomputable def U_26 : BT := (ns (ns (bq 32 0x328912036f1603fcff72ca24480dbc580ff3cdcb28912036f1603fcea72ca3069120345cf32827ca24480dbc45ca24480d9b580ff355cb28912036f1603fcbf72ca24480dbc580ff2b4ad81ca24480dbc580ff355cb28912036f1603fcad29e0728912036f1603fcd529a0728912036f1603fcd52960728912036f1603fcd52920728912036f1603fcd528e0728912036f1603fcd528a0728912036f1603fcd52860728912036f1603fcd52820728912036f1603fcd527e0728912036f1604f0ff72cf32827ca24480dbc580ff355cb28912036f1603fcad27a0728912036f1603fcd52760728912036f1603fcd572ca24480dbc580ff2b49c81ca24480dbc580ff3549981ca24480dbc580ff3549381ca24480dbc580ff3549281ca24480dbc5813c3fdcb28912036f1603fcd52460728912036f1603fcd523c0590) 0x328912036f160494ff2b40590 [] (bq 32 0xca2d527ca2bf27ca2b327ca2a527ca29f27ca29727ca29427ca27827ca27427ca26e27ca26027ca24f27ca244910db289123636ca244860db289120380d1728912037ad1728912037a117289120378517289120376d17289120374d1728912037311728912036f1bc54ca24480dbc66d5328912036f19154ca24480dbc61d5328912036f18054ca24480dbc5b55328912036f1605818f28912036f1605458f28912036f1604fd8f28912036f1604f0ff2b40590)) 0x328baa4480dbc580ff2b40590 [] (ns (bq 32 0x328912036f1603fcd532e073cca24480dbc580ff72cf32827ca24480dbc580ff354c381ca24480de16f1603fdcb28912036f1603fcd5306074eca24480dbc5818f28912036f1604f0ff72ca24480dbc5812f63ca24480dbc619533cca09f28a849f28912036f1603fcd52fe0728c3e4480d17289120376dbc580ff72ca24480dbc580ff354bc81ca24480dd36f1603fdcb28912036f1603fcd52d60728912036f1603fcd52ce0728912036f1603fcd52ca0728c1a4480dbc580ff72ca24480dbc580ff354b081d7c635818d54634e18d30634a18cf06328ca09f28c3c9f28c1a4480dbc580ff2b40590) 0x328912036f1603fcd533c0590 [] (bq 6 0xcf32827ca24480dbc580ff354d581ca24480dbc580ff354d281d6328912036f1603fdcb28912036f1603fcd53460755ca24480dbc580ff33c0590)))
noncomputable def U_27 : BT := (ns (ns (bq 32 0x328912036f1604058f3cca09f28912036f1603fcff72ca24480dbc580ff3edcb28912036f1603fcfa72ca24480dbc580ff3e5cb55ca24480dbc5818f28912036f1603fcf672ca24480dbc580ff3d5cb3cca09f28912036f1603fcf472d2b28912036f16063ca24480dbc641533cca09f28af09f28912036f1603fcf372ca24480ddb6f16063ca24480dbc580ff3c9cb28912036f1603fcee72ca24480dbc580ff3b5cb28c1a4480dbc5818f28912036f1603fcec72d2b28912036f16063cf32827ca24480dbc580ff3a9cb28912036f1603fce872ca24480dbc580ff395cb28912036f1603fce072ca24480dbc580ff37dcb28912036f1603fcde72ca24480dbc580ff375cb28912036f1603fcd83540590) 0x328912036f160408ff3540590 [] (bq 32 0x328912036f1605458f28912036f16052d8f289120374dbc54ca24480dbc5814963ca24480dbc5814663ca24480dbc5814463ca306912036f15328912036f16050d8f55ca09f28ba89f289d24436ca244862036f15328c1a4480d173cca09f28912036f117289120366d604fd8f28912036f1604f58f3cca09f28912036f1604f18f28912036f1604d58f28912036f1604bd8f28912036f1604a98f28912036f1604958f28912036f1604798f28912036f1604598f28912036f1604498f28912036f1604418f28912036f1604318f28912036f1604258f28912036f1604218f28912036f1604118f28912036f16040cff3540590)) 0x328b96036f160544ff3540590 [] (ns (bq 32 0x33cca09f28912036f18754ca24480dbc6195328912036f18354ca24480dbc6055328912036f18054ca24480dbc5f55328912036f17b54ca24480dbc5e55328912036f17654ca24480dbc5d15328912036f17254ca24480dbc5bd5328912036f16e54cf32827ca24480dbc5b55328912036f16c54ca24480dbc5ad5328912036f16a54ca24480dbc5915328912036f16354cf32827ca24480dbc5816063ca24480dbc5815e63ca24480dbc5815c63ca24480dbc5815763ca24480dbc5815563cf32827ca24480dbc5815463ca24480dbc5815263d5728912036f1533cca2036f160544ff3540590) 0x328912036f188580ff3540590 [] (bq 6 0xca24480dbc6455328912036f19054ca24480dbc63d5328912036f18d54ca24480dbc6315328912036f18a580ff3540590)))
noncomputable def U_28 : BT := (ns (ns (bq 32 0x3289120372917289120372517289120371d17289120371917289120370d1728912037091728912037051728912036fd1728912036f9173cca09f28912036f1bc54ca24480dbc6dd5355ca24480d1728912036f1b454d3b289120345ca24480dbc6b55328912036f1a854cf3289120345cf32827ca24480dbc6895328912037851728912036f19f54ca24480dd345ca304910db3cca09f28c2c9f4a18ca244279123680cda4480de86f19b54ca24480dbc6695328912036f192580ff3540590) 0x32891203731bc580ff3540590 [] (bq 32 0xca24480dea45ca24480de945ca24f910db3cca09f28912037a117289120379d17289120379917289120379517289120379117289120378d172891203789173cca09f2893c9f289120378517289120377d172891203779172891203775172891203771173cca09f289120376d172891203769172891203761172891203759172891203755172891203751173cca09f289120374d172891203749172891203741172891203739172891203735173cca203731bc580ff3540590)) 0x328912037adbc580ff3540590 [] (ns (bq 32 0xca244870db289121b36cf32827ca25627ca244860db289121736ca244854db289121436ca244844db289121036ca2d527ca24483cdb289120d36ca24482cdb289120a36cf32827ca24480e0345ca24480dff45ca24480dfe45ca2ea910db28912037f51755ca24436ca24480dfc45ca2bf910db28912037ed1728912037d1174aca24436ca24480df145ca24480def45ca24480dee45ca24f910db3cca2037adbc580ff3540590) 0x3289121d80dbc580ff3540590 [] (bq 6 0x328c189f289122936ca244898db289122336ca244884db289122080dbc580ff3540590)))
noncomputable def U_29 : BT := (ns (ns (bq 32 0xca27127ca27027ca26f27ca26e27ca26d27ca26a27ca26827ca26727ca26327ca26227ca26027ca25f27ca25627ca25027ca24f27ca24e27ca24d27ca24c27ca24b27ca244910db289124236d572827ca244900db58ca09f289123e36ca2448e8db289123736cf32827ca2448d8db289123536ca2448c8db289122f80dbc580ff3540590) 0x3289ce4480dbc580ff3540590 [] (bq 32 0x328ac49f28abc9f28ab89f28ab49f28aa49f28a989f28a949f28a889f28a849f28a809f28a7c9f28a789f28a749f28a649f28a609f28a5c9f28a509f28a409f28a389f28a309f28a289f28a209f28a1c9f28a149f28a109f28a089f289f49f289e49f289e09f289d89f289d49f289d24480dbc580ff3540590)) 0x328aca4480dbc580ff3540590 [] (ns (bq 32 0x328bb89f28bac9f28ba89f28b9c9f28b949f28b909f28b889f28b809f28b7c9f28b789f28b749f28b709f28b6c9f28b649f28b549f28b509f28b4c9f28b489f28b409f28b3c9f28b309f28b2c9f28b249f28b109f28b009f28afc9f28af49f28af09f28aec9f28ae49f28adc9f28ace4480dbc580ff3540590) 0x328bca4480dbc580ff3540590 [] (bq 6 0xca06306bf09f28bec9f28bdc9f28bd89f28bce4480dbc580ff3540590)))
noncomputable def U_30 : BT := (ns (ns (bq 32 0xcf4633c18ce8633818cdc633418ccc633218cc4632e18cb0632a18ca32827ca32727ca32427ca32227ca31f27ca31d27ca31b27ca31827ca31627ca31327ca31127ca30f27ca30d27ca30b27ca0630fc289f28c249f28c189f28c109f28c064480dbc580ff3540590) 0x33eca24480dbc580ff3540590 [] (bq 32 0xd8c636218d84636018d7c635e18d74635c18d6c635a18d64635818d5c635618d54635418d4c635218d40634f18d38634d18d30634b18d28634918d20634718d18634418d0c633fca24480dbc580ff3540590)) 0x364ca24480dbc580ff3540590 [] (ns (bq 32 0x328c3c9f28c1a4480dd354d7f28c18db28c189f28ace4f911176118d7c635b18d68635818d58635518d48634e18d28633ccf09f3cca32836cf328c3cdb3cca30636cf328ba8db3cca2d536cf328afcdb3cca2b336cf328a94db3cca29f36cf32827ca2829d0db3cca26e36cf32827ca267980db3cca09f28afe4f80dbc580ff3540590) 0x328c1a4480de1580ff3540590 [] (bq 6 0x328b4e4480deb54ca2d2912037a1bc63d5728912036f19163d5728912036f18763d6328c1a4480d5328bfe4480de8580ff3540590)))
noncomputable def U_31 : BT := (ns (bq 32 0xca24480ddb45ca24480dd545ca24480dd345ca24480dcc45ca24480dbc6f15328912036f19b54ca24480dbc6695328912036f19154ca24480dbc61d5328912036f16d54ca24480dbc5816063ca24480dbc5815163ca24480dbc5813f63ca24480dbc5813c4f1cb28912036f1604f12a72ca24480dbc5813c459cb28912036f1604f0ff3fe0728912036f1604f18f28912036f1604d4ff3ce0728912036f1604f18f28912036f160478ff3aa074aca2bf36d2b28ace4445ca2bd9123680d5328abe4480de86f18f4aca24480dbc6456072ca24480dbc63d60545cb4aca24480dbc5813c72d5728ba8db55ca09f28baad59111728b9e448da036f0ff3540590) 0x32891203785bc5813c3fc0590 [] (ns (bq 32 0x328a7e4480de16f18f4eca24480dbc61d6072ca24480dbc60d60545cb5f18d60635518d40634e18d28633c18ca32827ca30f27ca30627ca2ea27ca2d527ca2c927ca2c427ca2bf27ca2b327ca2a527ca29f27ca27427ca26e27ca26a27ca26027ca24f27ca244910db289123636ca244860db289120380d1728912037ad1728912037a1bc5813c3fc0590) 0x328a664480de86f1603fc0590 [] (bq 14 0x328912036f1603fcd52220728912036f1603fcd51760728912036f1603fcd51560728912036f1603fcd51260728912036f1603fcd50c20728912036f1603fcd50aa0728912036f1603fcd50920728912036f1603fcd508a0728912036f1603fcd50720728912036f1603fcd50600690d3b28a94db4eca29f9111728a8a448d91728aa644862036f1603fc0590)))
noncomputable def U_32 : BT := (bq 32 0xca2a527ca29f27ca27427ca26e27ca26027ca24f27ca244910db289123636ca244860db289120380d1728912037ad1728912037a117289120378517289120376d17289120374d1728912037311728912036f1bc54ca24480dbc66d5328912036f19154ca24480dbc61d5328912036f16d54ca24480dbc5816063ca24480dbc5815163ca24480dbc5813f63ca24480dbc5813c63ca24480dbc580ff3fdcb28912036f1603fcf372ca24480dbc580ff3a9cb28912036f1603fcd53560728912036f1603fcd52fe0728912036f1603fcd52b60728912036f1603fcd52780690)
noncomputable def U_33 : BT := (bq 12 0x35f18d60635518d38634a18cf06328ca09f28c3c9f28c189f28ba89f28b549f28afe4480dbc580ff3540690)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0x32880da25811d3fc0370 [] U_1) 0x30a91203518ff3540470 [] (ns U_2 0x3289ba03689603540470 [] U_3)) 0xca2036f1603fcd50b00480 [] (ns (ns U_4 0xca20367d603fcd51540480 [] U_5) 0xca2d5912036f13c2340480 [] (ns U_6 0xcdf2880dbc580ff3000480 [] U_7))) 0xcf32880d9f580ff3540480 [] (ns (ns (ns U_8 0xc7a4480dbc580ff3540480 [] U_9) 0xca24480dbc584ff3540480 [] (ns U_10 0xca30691203581253fc0480 [] U_11)) 0xca2bd912036f1604f00480 [] (ns (ns U_12 0xca27480dbc580ff0c00580 [] U_13) 0xca2ea80dbc3fcd51740580 [] (ns U_14 0xca30f91203580ff2f00580 [] (ns U_15 0xca24480dd3524ff3540580 [] U_16))))) 0xcf328785bc580ff3540580 [] (ns (ns (ns (ns U_17 0xca2dd80dbc580ff3540580 [] U_18) 0xca2bf86203580ff3540580 [] (ns U_19 0xca2d3912036f0ff3540580 [] U_20)) 0xca24480dbc581163fc0580 [] (ns (ns U_21 0xcf328a7e036f1603fc0580 [] U_22) 0xca2ea912036f0ff3540680 [] (ns U_23 0x32880dbc580ff354300c00590 [] U_24))) 0x32880dbc5b5603fcd51540590 [] (ns (ns (ns U_25 0x328912036f1603fcd52380590 [] U_26) 0x328912036f1603fcd63540590 [] (ns U_27 0x33cca2036f191580ff3540590 [] U_28)) 0x3289122e80dbc580ff3540590 [] (ns (ns U_29 0x328bfe4480dbc580ff3540590 [] U_30) 0x328b6644862036f0ff3540590 [] (ns U_31 0x328912036f1603fcd52340690 [] (ns U_32 0x328ace4480dbc580ff3540690 [] U_33))))))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : U_0.allB P_ = true := by decide +kernel
theorem c_1 : U_1.allB P_ = true := by decide +kernel
theorem c_2 : U_2.allB P_ = true := by decide +kernel
theorem c_3 : U_3.allB P_ = true := by decide +kernel
theorem c_4 : U_4.allB P_ = true := by decide +kernel
theorem c_5 : U_5.allB P_ = true := by decide +kernel
theorem c_6 : U_6.allB P_ = true := by decide +kernel
theorem c_7 : U_7.allB P_ = true := by decide +kernel
theorem c_8 : U_8.allB P_ = true := by decide +kernel
theorem c_9 : U_9.allB P_ = true := by decide +kernel
theorem c_10 : U_10.allB P_ = true := by decide +kernel
theorem c_11 : U_11.allB P_ = true := by decide +kernel
theorem c_12 : U_12.allB P_ = true := by decide +kernel
theorem c_13 : U_13.allB P_ = true := by decide +kernel
theorem c_14 : U_14.allB P_ = true := by decide +kernel
theorem c_15 : U_15.allB P_ = true := by decide +kernel
theorem c_16 : U_16.allB P_ = true := by decide +kernel
theorem c_17 : U_17.allB P_ = true := by decide +kernel
theorem c_18 : U_18.allB P_ = true := by decide +kernel
theorem c_19 : U_19.allB P_ = true := by decide +kernel
theorem c_20 : U_20.allB P_ = true := by decide +kernel
theorem c_21 : U_21.allB P_ = true := by decide +kernel
theorem c_22 : U_22.allB P_ = true := by decide +kernel
theorem c_23 : U_23.allB P_ = true := by decide +kernel
theorem c_24 : U_24.allB P_ = true := by decide +kernel
theorem c_25 : U_25.allB P_ = true := by decide +kernel
theorem c_26 : U_26.allB P_ = true := by decide +kernel
theorem c_27 : U_27.allB P_ = true := by decide +kernel
theorem c_28 : U_28.allB P_ = true := by decide +kernel
theorem c_29 : U_29.allB P_ = true := by decide +kernel
theorem c_30 : U_30.allB P_ = true := by decide +kernel
theorem c_31 : U_31.allB P_ = true := by decide +kernel
theorem c_32 : U_32.allB P_ = true := by decide +kernel
theorem c_33 : U_33.allB P_ = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x32880da25811d3fc0370)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x30a91203518ff3540470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x3289ba03689603540470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xca2036f1603fcd50b00480)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0xca20367d603fcd51540480)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0xca2d5912036f13c2340480)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0xcdf2880dbc580ff3000480)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0xcf32880d9f580ff3540480)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0xc7a4480dbc580ff3540480)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0xca24480dbc584ff3540480)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0xca30691203581253fc0480)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0xca2bd912036f1604f00480)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0xca27480dbc580ff0c00580)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0xca2ea80dbc3fcd51740580)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0xca30f91203580ff2f00580)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0xca24480dd3524ff3540580)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0xcf328785bc580ff3540580)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0xca2dd80dbc580ff3540580)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0xca2bf86203580ff3540580)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xca2d3912036f0ff3540580)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xca24480dbc581163fc0580)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0xcf328a7e036f1603fc0580)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0xca2ea912036f0ff3540680)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0x32880dbc580ff354300c00590)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0x32880dbc5b5603fcd51540590)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0x328912036f1603fcd52380590)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0x328912036f1603fcd63540590)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0x33cca2036f191580ff3540590)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0x3289122e80dbc580ff3540590)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0x328bfe4480dbc580ff3540590)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0x328b6644862036f0ff3540590)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0x328912036f1603fcd52340690)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0x328ace4480dbc580ff3540690)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 c_3)) s_3 (allB_nd (allB_nd c_4 s_4 c_5) s_5 (allB_nd c_6 s_6 c_7))) s_7 (allB_nd (allB_nd (allB_nd c_8 s_8 c_9) s_9 (allB_nd c_10 s_10 c_11)) s_11 (allB_nd (allB_nd c_12 s_12 c_13) s_13 (allB_nd c_14 s_14 (allB_nd c_15 s_15 c_16))))) s_16 (allB_nd (allB_nd (allB_nd (allB_nd c_17 s_17 c_18) s_18 (allB_nd c_19 s_19 c_20)) s_20 (allB_nd (allB_nd c_21 s_21 c_22) s_22 (allB_nd c_23 s_23 c_24))) s_24 (allB_nd (allB_nd (allB_nd c_25 s_25 c_26) s_26 (allB_nd c_27 s_27 c_28)) s_28 (allB_nd (allB_nd c_29 s_29 c_30) s_30 (allB_nd c_31 s_31 (allB_nd c_32 s_32 c_33))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920931209926327466864272211968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 13]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920931209926327466864272211968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_108931__k10_aux

theorem PEqualNP.Outside.V_meta_108931__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920931209926327466864272211968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920931209926327466864272211968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108931__k10_aux.upper, PEqualNP.Outside.V_meta_108931__k10_aux.lower⟩
