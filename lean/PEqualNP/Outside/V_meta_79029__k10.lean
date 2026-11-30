import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79029__k10_aux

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
  | nd : BT → ℕ → List ℕ → BT → BT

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
  | .nd l c k r, e, x => (Nat.beq e c && leqL x k) || (if Nat.blt e c then l.memK e x else r.memK e x)

def BT.mem (T : BT) (x : List ℕ) : Bool := T.memK (keyL x) x

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l _ k r => l.toList ++ k :: r.toList

theorem BT.memK_toList : ∀ (T : BT) (e : ℕ) (x : List ℕ), T.memK e x = true → x ∈ T.toList
  | .lf, _, x, h => by simp [BT.memK] at h
  | .nd l c k r, e, x, hm => by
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

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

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
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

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

def L_ : List ℕ := [2,4,6,10,11,12,17,18,19,21,24,25,26,28,33,34,35,36,37,41,42,49,56]
def M_ : ℕ := 8388607
def Y_ : ℕ := 3488036
def XS_ : List ℕ := [2968400,1151389,401958,5782584,6307776,8372224]
def PD_ : List (ℕ × ℕ) := [(0x80000000000200000000000800000000002000000000008000000000020000000000080000000000200000000000800000000002000000000008000000000020000000000080000000000200000000000800000000002000000000008000000000020000000000080000000000200000000000800000,0x400000000002000000000010000000000080000000000400000000002000000000010000000000080000000000400000000002000000000010000000000080000000000400000000002000000000010000000000080000000000400000000002000000000010000000000080000000000400000),(0x80000000000e000000000010000000000120000000001f000000000022000000000270000000003e0000000000468000000004ee000000007c18000000028d4000000011dc00000000183a000000029ab00000003db80000000048768000000cd56c0000001cf0000000030eeda0000017d2db000000,0x7fffff),(0x17,0x3c6),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16),(0x17,0x16)]
def PM_ : List (ℕ × ℕ) := [(0,3488036),(1,3488036),(3,3488036),(4,3488036),(6,3488036),(7,3488036),(9,3488036),(10,3488036),(14,3488036),(15,3488036),(17,3488036),(19,3488036),(22,3488036)]

def G_ : List (List ℕ) := []

def D_ : List ℕ := [0x10542020a0c041408082020103320206040405a8080a10101220202050404080808001000402000404000007ffff0fc44e1f0f1c3e04387c03f0f800e1f00003d1d38783870e676c1c8cd8391930722260e02201c0000351538640020c7ffe18ff9831f1f063a260c6d5e18cefc319d30633260c644c18b998315bb062b660c564c18a998315130623e70c46cc188c983113306223f0c446c188898311120622220c4440188818311020622000c404c188090310100620000c2300180898301030602040c0404180800300130600220c000c180010300000540000a6720140c40281000501100a000010fffc2111304222408444010881021100042024084040104e00205a8040a000806001008402010204020008000810000015fff82b4af05078e0a021c1400382800004444c08809811011020026040044080018100010200000380020646740c8c281819503030a0606040c002818000027ffe048c400909801119d022328044640088c00111100216a0042440081880101140202200404000800801000402000002021404040803fff007ff600ffe001ff3003fdd007fa000ff0001fbc003eef007c7c00f7fc01ede803c3800780000e08001bf78034bf00695e00d20001a140033bf00670000c800018d000318000604000c000017f3802e7f005cc400b90001610002b7600540000a08001400002422004600008898011120022220044400088100110000203000404c00809001010002004004000007f7c00eff801dd9003b8000706000dee801980003000005224009c000119d002332004640008c20011800022000042340084000101800202000401000800000c400016a0002d0000520000a000012a0002400004080008000007fe000f1c001e000034000060000090800103000204000400000704000c2800180000220000410000800000870001000000fc0001c00002f00004c0000880001000001d0000320000500000800000900001000001c0000300000500000800000c00001000000,0x404400807f0100ee0201bc4403780806d0100ce0201980402780804601005e0200b50401688802d0100520200940401000800f01001a0200240400400800701000802000003ffffe7fd2fcff9df9fee7f3fc47e7f8898ff01f9fddff3fa37e7f4674fe81f9fc83f3f87fe7f08fcfe09f9fc0bf3f807e7f00ecfe01c1fc0263f803e7f0074fe0081fc0003f777e7b00bcf1d1f1e223e3c007c774674ee00e9d9b9d3a8070706870de01f99ffff33bbb2674674ce01f99c01933800066e6f4cccce9991bd33233a662040cc01e99800030787060e0e0c101c181818302070604060c041c180810300070600060c000017d19f2f805e5efffcbd9df97b3a62f673a5ece00bd91f17b1bd2f60705e8cd8bd11f97a2262f273e5e4e74bc8df97919d2f06205e00fcbc00017333e2e444c5acabcb51179633be2c647c58c898b11131610182c000056cef4ad9ce95b1bd2b273a564674ac1001580002a66705048609d8df9391bf27233e4afffc95a5792b0af25015e4a00fc94017928000237ffe46ff748dede91b9bd23733a46d6fc8d9df91b3bd23673a46c6f48d8ce91a2002340404677748cdee91999d2327be464e748c8df9191bd23233a4646708c8cc9191982323284646408c8c69191852323084646008c88e91911c2322304642748c84691901d2320384640608c80011819d23030a4604748c08a1181102302004600748c00c918010230008460000888ce91119c2223304444708888c111018220220440000848ce90918d21213a4242348484490800d21001242000081fff903c3820707040cee08190c10303820603040808080c0c10119d202338404660808c010111820203840406080804101000200050400060800081000042000003f009c7b11b0f40361e566c39fffc737310e62261c807e390088720000e2a361c444c382040700000d4b501a90203508406a0880d40101a8000342c40620000c0a10181020300800600000940101252682424404840809011012000021000041fff883c38,0x7bb000f74e75ee8cebdd1807b96baf72d65ee5aa3dcb507b8408f70011ee0003d7b787af6b0f5e081eb5bc3d6b707ab7b0f56de1eadae3d5b587ab6a0f56d01ea80c3d4b787a96b0f52d51ea5a83d400073b3bae76765ce0ecb99bdd7037b0dffffdbf9ffb7d3df6fa33adf0fbdbe1e3b7c0006f77fede0001ae9eeb5c0006b37bad64675ac00031d1dd6377bac66f758cde031999d6327bac646758c5a03180006036b0bffffd7f5fbafcbd75f96aebf2d417e1f3afc3c75f8000bdfffd7bdfb2f6b765ed6e4bdadc17b5b32f6b505ed680bda8d97b4182f63365ec44cbd2dd97a5b92f4b565e96a8bd2d497a5a82f41145e8000b9a999735312e42625c56ecb72f556e5e8ad7fff5affa0b5fde16bde82d7b705af6a0b5bdc96b5bb2d6b745ad6e4b5adc16b5b02d6b545ad6a0b5ad016b1002d60205abfb2b56f756adea2d5bd05ab6b0b56d516ada82d51805a97aeb52f416a5bfad4b785a96ecb52dc96a5b82d4b5d5a96b2b52d5d6a5ab2d4b545a96a4b52d416a5a22d4b405a9620b529416a5202d4a105a92a0b525016a4882d49005a9020b520016a1a82d43405a8620b508016a0882d41005a8020b500116a0002d0b505896a0b12d01625282c4a40588000b02d415b4bb294b505292a0a50001485a82848405056e0a02d41405a02808105000009ffffd3fbf7a7efe74fc7ce9f8f1d3f11327dfdf4fa78e9f2f1d3e1ffa7c3d74f878e9f0f0d3e1e027c3404f848e9f08193e0e3a7c1854f80009d8d993a1a3272b764e56cc9c889936163a67fff4cdcc4998999321e3a642424c800098ff9931df3263b664c56cc98a999315132623e64c46cc988c99311332622264c3780982d01301e32600004b878a952d412a5a02543c04a86a0950d012a000250b504a168091090121ff3241bc4483780906d01205a02402004800008f071d0ffffa1ddd943878e8707050e0002183c542828084ad51085a8210b4042022084000102020203fff407f8080fd0101df0203bc040768080ad81015a02023c0,0xb87c7970f8e2e1e1e5c3c38b80401700002dfa5fdbbdbfb57fff6af2fed5e1fdabc38b5695f6a0002d1e1f5a3c3ab3f873675266cdfffd9bfbdb37b7b66f6e6cdedc59bd9db37b0166f4e2cde1ed9bc3cb3787166c6f6cd012599d9db33b33666676cc8ced98910b3000165f0e2c9edc593d3cb27a7164f0f2c9e1c590110b2000162f2f6c5e5cd87c38b07fff60ffe2c1fdc583f78b07cf560f8fac1f1e583e38b07bf360f6f6c1ede583db8b07a7960f4e2c1e5fd83cb8b0787f60f0f6c1e1e583c39b0787160f0c2c1e14583c20b0783160f042c1e00583838b0687160d0a2c181c582c38b0584160a0c2c1100582020b040016070e2c0e0c581818b02301604062c0800580810b010016000e2c0008580004b000015fd2bebdfdfd7b7bfad7fff5adabeb5a57d6a226ad000158f8fab1b17549689a77fff4ed6fe9da57d3919da700014afffe95f77d2bdffa5795f4adfbe95b57d2b5afa5697f4ad2be95a55d2b480a568514a90be950135294afa5291f4a42369400052342ea37f3b46f6f68deced1bc00a36b7b46d6768caced1919da3000142fffe85a57d0b4ada1691b42776684a44d08000a07c3940f0e281e14503c20a0783140f00281a54503438a068514050228080c5000009cc84538f8da717134e2e22987c2124f64241e1c483c3090784120f04241e00482c30905841203002404084800008c7f4d18f89a31e004636a68c4c4d18889a30000443e0085494f08fffe11a57c234a6845cc508908a10000413d10807fff00ff0201fc0403e00807b4900f60201e80403c8080787100f08201e08403c0480780100da0201ac040348080680100b0020121040240080440100808201000401c0080290100460200800400800800801000001fffffbffbff7fe77effadfdff5bb3fe3ff7fc44cff6ffdfedefbfdbdd7fa7feff4675fe5ffbfcb7f7f96a0ff0ffdfe1efbfc27f7f83feff00fdfe0003f7b7e7e8000f7fffdefdfebdfbdd7bc040f76f75eedecbddbd07bb780f76d61eeccebdd818,0xded6edbd889b7a5a86f4000ddddcfb9ffff73ffdee7fe6dcffc5b9ff0373f77ee7e62dcdfcfb9bd8b7373fee6e72dcdccdb9b98b737206e6c20dcc44db9888b727216e4c62dc9481b9000371ffb6d7fffdaffe1b5ff536bfe86d7fc0dafee1b5fd436be086d7c00dadee1b5bd436b5a86d6200dabfa1b56f436a8c86d4f50da96a1b5000363fe06c6e60d8dc81b0ff435363169cdc1d2ffa1a5774349fe8687fffd0ff81a1b98b42eece84c40d08001a0ffc341ff0683fd0d07f81a0b98340408680000cfffff9fff9f3ffe3e7ffc0cfcfcf9f0f1f3e00067bfe7cf7f8f9cffdb39ff3673fc0cd7fcf99ff0b33331663fffcc7fcf98ff9b31ff2663fe2cc7fc198ff1b31fe2663fc2cc7f8198fe9b31fb3663f60cc7e8198f89b31ed2663c20cc77cd98ce9b31913662e66cc5cc598ad9b31113661fc6cc3bcd98770330de2661184cc16819800032bfe0653fd0ca7f8190ff9b21ff2643fe0c87f8990ff0321fb0643f40c83f819008032000062bfe7c57f8f8aff0311ff3623fe2c47f8d88ff0b11fe0623de6c3ff8386ff170dfe0e1bfc0c27fa984ff4309fe2613fc0c2022184000305fe2e0bfc1c07fff80ffe301ff7e03fe7c07fcd80ff9301ff1603fe0c07fbb80ff6701fe8603fc7c07f8d80ff1701fe2603fc2c07f8380ff0301fc0603f60c07e8980fd0301f60603e40c07c0180f78301ee0603d80c07a8180f40301e00603bc0c06f8180d203019c0602fc0c05e8180b903015a0602200c0404180800300fe0601f40c03b8980770300ea0601bc0c03681806603008c0601000c01881802d03004006003c0c0040180040300002600000bfffff7ff8feffedfdffcbfbff87f7ff0e2ffb5fdff5bfbfe97f7f90fefea5fdfc03fbf80017efefefdf1f5fbdbdbf78717ecefefd1135f919dbf00017cfcfaf7a57debebfbcf87578fffef1fdf5e3e3ebc7c7578f8e2f1f135e3e00bc787d78f0f2f1e1c5e323ebc546d78889af080e5e0a10bc000176fef6ebe9c5d7c38ba7e7174f4e2e9e1c5c7c38,0xff8033ff0043fe003ffc006ff800bff0013fe0017fc001ff8001fefffffc0007f7ffefefefdfdfdebfbfbc7f7e3efef871fdaddbfb1137f4b50fe8001fbfffff7ff7fefefffdfddffbfbaff7737fec000fcfffff9ffebf3f3f7e7e7afcf871f9b98bf20007e3ffefc7ff1f8ff9bf1fe07e3f7efc7c7df8f0e3f11137e0000fbfffff7fff7efffcfdffddfbffb3f7ff43effe07dff78fbfb7bf7f0e3efe007ddfddfbbfb3f77767eedeefdd19dfb96a1f70003ebffffd7ff8faffb1f5ff43ebfe07d7f7cfafef1f5fd63ebfa87d7f40fafc71f5f4e3ebe1e7d7c38faf841f5f003eb5b87d6220fac041f57d63eadac7d5180faa231f54403ea5a87d4004fa8001f1f9e3e3e1c7c3ff8f87ef1f0f0e3dfffffbfdfff7fbf7ef77ffdeeeffbc000f5f9dfeaffffcfffff9fffbf3fff3e7ff77cffecf9ffc0f3fbffe7f7f7cfefcf9fdd9f3f871e77f7fcefecf9ddfff3bbbbe77767ceee079dc18f3a33be74667ce62cf9c950f38001e6fff7cdffc79bfddf37f81e6f6f7cde1c79919df30001e5f5e3cbe1c795d58f27ff1e4fde3c9e9c793c38f1b993e1f1e3c3e1c783ffff07ff9e0ffe3c1ff0783fd8f07fa1e0ff03c1fbc783e78f07c71e0f7e3c1edc783d38f07879e0f0e3c1110781dd8f02331e02d43c05a0780000efffffdfffbfbffeff7f7ffefefdfdf5f3fbe00077bfffef7fcddeff77bdfe077b3bfef444dde4677bc00076f6efed7fdfdaff9bb5fe0763ffeec7fcdd8ff03adfeef5bfc0eb0001cfd7bf9dffff3bfc0e57fffcaffbf95ff372bfc0e5695fca00038eae4f1bfffe37ffbc6ff838dfeef1bfd9e37fb1c6ff438dfe2f1bfc4e37f81c6fd038decef1bc18e3673bc688138ceeef19dd9e33b81c66f778c8cef18b50e30001c4ff6389fe0713f58e27e81c2ff3785fe4f0bfc0e07ff1c0ffa381ff0703fdce07fb1c0ff1381fe0701018e00001bfffff7fff3efffd7dfdfefbfbf9f7f7f1efee67df9f8fbf00037bfffef7ff6deffe5bdff9b7bfe86f7fc0defeedbdbddb7b7b96f6e62,0x7ffffffffffdfffff7ffffdfffff8ffffedffffbfffff37fffe2ffffc1ffff7ffffeeffffd9ffffb1ffff43fffe3ffffc4ffff81fffefffffbfffff7efffef1fffd43fffa07ffefffffddffff9fffff3d7ffe3efffc71fff89bfff007ffdfffffbf3fff6f7ffedc7ffda4fffb3bfff603ffe9c7ffd00fff97ffff203ffe1ffffc3cfff871fff083ffe0c7ffc10fff809fff003ffdfffff7ffffefdfffdabfffadffff580ffe97fffd2bfffa537ff480ffe851ffd003ff9dffff3a6ffe73bffce03ff91f7ff1bdffe341ffc603ff81c7ff020ffe001ffbfffff7f3ffef7fffdee5ffb9ffff73dffee66ffdcc5ffb903ff6107fec00ffd6edffadc3ff5b37feb50ffd681ffa8dbff4187fe820ffd001ff929fff2117fe420ffc801ff8f9fff19b7fe23fffc44dff888bff1107fe204ffc401ff809bff0127fe022ffc041ff8013ff0007fdfffffbfbfff7f6ffefecffddffffbbf7ff777ffeeeeffddd9ffbb81ff7063fee007fdbddffb7a1ff6f03fedac7fd99dffb301ff6063fec007fd489ffa901ff4f7ffe9ceffd1bfffa33bff4667fe8cc7fd190ffa30bff4613fe8c07fd118ffa201ff4237fe8407fd01cffa031ff4013fe8007fcc7fff9881ff3003fe5ebffcb7fff96a9ff2d43fe5a07fca40ff9421ff2543fe4887fc900ff9021ff2003fe2007fc3ffff878fff0f03fe1a07fc310ff8485ff081bfe1027fc200ff8383ff0617fe0c0ffc180ff8229ff0443fe0827fc100ff810fff0217fe040ffc080ff807fff00e3fe017ffc027ff804dff008bfe0107fc01d]
def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight (D_.getD (Nat.shiftRight i 8) 0) (Nat.mul 23 (Nat.land i 255))) 8388607
def rd : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, n => dget (Nat.land n 2047) :: rd r (Nat.shiftRight n 11)
def dc : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | c + 1, n, p => (p.take (Nat.land n 15) ++ rd (Nat.land (Nat.shiftRight n 4) 15) (Nat.shiftRight n 8)) ::
      dc c (Nat.shiftRight n (Nat.add 8 (Nat.mul 11 (Nat.land (Nat.shiftRight n 4) 15)))) (p.take (Nat.land n 15) ++ rd (Nat.land (Nat.shiftRight n 4) 15) (Nat.shiftRight n 8))
def K_0 : List (List ℕ) := dc 100 0xaa22b4c05697bbb5fa9f90a97bbb5fa8310afbc5a5d85e50ada45a592676d297abc33b6954c92da55124b694c092db0adb4a5e496d290925b3954496ce2d27e33a5eeed3a99bbb5c88d0cf59db4466677ddb421f33beef5d0e19bbb5c8868cf4b5bb24d7a2baceda125a766c48ee134a1933d676d10699db4a5e830cdddae440667aceda20133bef6d891ebaf53f6677deda125a7776496d055f58abbb5c87e8cf4b5bb24d662b8d6db126bd15d662ba48571a8adbdb68496d2d9125b4a5e496c856d53bb24b4ecd891dc2693e459d0ada4aa24b69168924e3bb4fc677dddda1f337769a50c99bbb4d27c8afa15b43e459caf0ca51beebb11a1670cca37deda125a77768ccb383451776b911a196b3b688ccb380350aa6eed7eabc41a5eeed7ea3f41beebb11a17841b6954c8ed9caa578656d297a3f32bef6d08ed3bbb23b6828fac51ddae446865a5add91eb314c6b6d88f5e8a6b314d24298d452dedb423b696c88eda52f23b64296a9dd91da766c46ee134a332ce836d2552bc327769a51995f41b688ccb395e41b668648ed99f22ce656d10c91db43e457c6520ae446859c33002505c88d0bc18af2468456cd1996731b688ccaf80140 []
def K_1 : List (List ℕ) := dc 100 0x5f7942eed4d21553776492a9dc2bc4d2854bddda6947e84eed7aabc33beeeed4019df777a497e9dda7e46a857dedf925f7b76497de70bbb33beeeed7a19df7776bb4cefbbeb24beeeed7619df7158b4eec91ddaec5c8677dddda8d33beeeec91ddae44fc677dddda6946885acf4bdbb33d677deda19df7b69380cefbdb4954679a2dd925f7b6c49acc57368ae5f15c4a2b7deda125b4b4f168cefbdb489a677de2d40433bef6f493490ae35b76497dedc126b3b6849acc56deda724d2538492fbce024d2537892fbcdc24d6734892d3caa24bef23492d3c5a24b4f159dd99df7b76cd8cefbdb424b4eeed9999c5a776b90cefbbbb51867aceda1269e15d2c2ba4857440ae3f15c6c2b8d45716bbb24beeee13f19eb37769cccf493bb4e467acddda6d33c6aeed3619eb3b6849af457598ae9215c6a2b5a85697bbb24776ed534a3342beeeed5e21d42776b911a1fa42d676d1199f242b691695e19db49549f8d0215b48b49f8cb96751954eed5e26942beeeed3f2332bea2eed34a332ce57946553bb5faaf10ada4aa578676d22d2332ce52945ddae446859c9528df79549f8a30fe51bef4bdf599df7954497de2d37a5d8854bdddafd578854bdddb0133b694bc92a9bbb5fa9f86500360 []
def K_2 : List (List ℕ) := dc 100 0x5f7b764b7de70bbb34beeeed481a63516beeeed3f1a5f77769a51996752bef6d096d3bbb3e459c6503461beeeed3f2332ce0b586fbcaa7769f8b9295f7954eed4d21df77769f91a967006011c2fbc86776af0b380560bef3ba433bb578a3756be45a33a4b16a053bb4fca397e2d3bb5008597e2d3bd33cbf175dda7e352a37de2d3fe33c29169ddabc316a37de2d3bb57862946fbc5a776e510afbc86776db50afbdb4954677de67125a7954497de46125f7910497de43925f790c497de42bbb33954eed7aabc42bef385ddaa742bef2a9dda9d42bef2a9dda9c42c6b26892fbc9924c6b254932fc907769f90afbc5a7769850afbc8657892d0afbce17769010afbbbb5d8677dddda7e468857deda45a33bef38092d3c5a77667a48571abbb4fc67acddda69466857ddddabc438857ddddabc38a59d4697bbb5fa9f90ada0ad62a5e9f8cdddae43f467a4add926b3b687c8b38ca5190ceed5e19caa776a74b3874008c17de553bb5a4af146fbcaa7b09f8d4a8c5a776bf55e214aa776bf53f1a051bef2a9f5a7e330a37de5537a4fc64d46fbdbb8b48ccbc28df7954eed4e215f7954eed40215f7954ef4cf2c8adfa954497de50bbb4fc5c946553bb618b910b4b5bb24bef6d8935e8aeb315cbe2b7deda125b4b4e497ded14aa33b842b69e55125a7942497de45125f7912eecced3caa66c672a9ddaf533954eed7219caa776b455e215f7954497de453bb53a857de553bd33cb22b7de55125f7912eed4e215f7954ef4cefd4aa776a68b380360 []
def K_3 : List (List ℕ) := dc 100 0xbef72e2d1a5f78b4fad3f14452b691693f167284a57de5512df78b49f8b393852bef1693f16726ea57de2d3794fc87a4a2d27e2ce4d14afbd2f7d6697de5512df78b4de93f21df78b49f8bca1bbb5c87e8b392a528b4eed7a96720ca57de2d2ec2ce877de2d27e28c3f86530df78b4eed3f167192c37de5512e5a16bef169dda7e43beeeed3f1fb2ce30d86fbc5a7769f8b9295f78b4ef4d2fbcaa25bef2a4972c8b65716bf42d7de2d12df78a0eed3f21df78b4eed3a967184c37de2d3bb4fc5c94afbc5a776a690efbc5a776a5cb38b961bef169dda332cea57dddda0434beeeecfd9671942c986fbc5a776af10efbc5a776a750efbcaa25bef22896fbc5a7769f90efbbbb4fc81cb38ad61bef169dda7e2e4a57de2d3bb578877de2d3bb538877de2d3bb534877de2d3bb500877de2d3bd34bef2a896fbc8925bee2d7085ad3c5a25bef159dd9a45a776bd53f21df77769f8fd967158c37de50bbb4fc59c55b0df7b69168d2fbc5a7769f8b38a861beeeed3f2352ce28586fbcaa7769f8b389761cb42d7de5512df79464b7de433bb4fc59c4b30df7954eed3f1a90f8c37dddda1c34776bd4fd9671941ed871dc5a7769f8d0295f7954eed4e9670e8c37dddda7e46659c3730df78b4bb0d2d3c5a4fc59c6506861beeeed3f2332ce17d86fbcaa7769f8b385461bef6ee2d2332ce14986fbc5a7769f8ce295f7954eed4ea1df79544b7de5192df790ceed3f16709cc37de553bb4fc59c26b0df7954eed3f16708ec37de2d3bb4fc6714afbcaa7769f8b9295f7954eed4e21df7954ef4d32c8b5f79544b7de5192df790ceed3f16708cc37de553bb500877de553bd34bf52a896fbca17769f8b384561bef169dda7e3400e186fbcaa25bef169dda7e340a57dddda7e46659c1a80470 []
def K_4 : List (List ℕ) := dc 100 0x31a8b56a16a5eeec95ddbb54d27c90eda0b5628b49f8e821df79544b7de2d27e36e877de2d2f434bef169761a5f78b4a68d2fbcaa25bef168962d30d258b4bd53f1a5f74fc810d2fba7e3f66d90f4945a4fc6bd0eda45a4fc6810eda0b5628b49f8cc96752bef2a896fbc5a7769f8b3295f78b4ef53f16552bef2a896fbc5a7769f8b1a95f79544b87c5afb8b5558b4eed3f16152bef169dda7e2c0a57dea992df7a604b7de9792e9716c762d8d85afbcaa2595523896fbc5d25d2e2d8ec5b1b0b63516bf42d7dc5a4745a776697de5512df78b4ee13f21df79544b7de2d3bb4f8872a85a2d3bb4fc9a50efbbbb4fc8650efbbbb4fc7c8afa95f78b4ef4d22d3bb5fa9f90eda45a4fc68eed349f22ce5794afbc5a7769f8aea95f78b4eed3f15c528b4eed7ea7e43b691693f167296a57de2d3eb5d887169ddafd57887169ddb0134b6916896978b4aa168b4eed7ea7e43b691697c1a5b48b4af0d2da52f25b692a896db0b5b48b49f8d22d3bb4ea696d22d1f22ce5294afbc5a7769f8a4a95f79544b7de2d3bb4fc5214afbc5a776c190efbc5a776bb50efbc5a776bb10efbc5a776a010efbc5a7d6697de2d3d834bef169eb9a5f78b4ef4d2fbcaa25bee2d7ac5ad3c5a25bef159dda7e28ca57de2d3eb5d8877de5512df716b4f16896fbc567d6697de2d3bd4fc5146500470 []
def K_5 : List (List ℕ) := dc 100 0xbeeeed3f1fd43beeeed3f1fc43d2f7dedd9a5f7b76facd2fbdbb25bef6a496ddda725bef37896fbcd3776697ddebb0634b76eed7a9a5f7776bb0d1ddaf5578697dddda9a34beeeed4b9a5f7776a34d2fbbbb500697deda12df7ac44b7ddeb92df777a4ba485b328b65716c822d8d45afd0b5f716b842d69ddd92bbb61a4aeed7aa7e34beeeed3e1a5f77769b4d2fbbbb4447ed0efbdbf25bef6ec96fbce1776697ddddaed34beefac96fbbbb5d8697dc5a2d3bb25776bb1721a5f7776a34d2fbbbb25776b913f1a5f77769a4fd21df77769f8fca1df77769f8fc21eb3d2f6ecd359df7b68697deda4e034bef6d2551a5f7b6c4bacc5b2f8b62516bef6d096da5a78b4697deda44d34bef16a021a5f7b7a4ba485b1adbb25bef6e09759db425d662d6f6d392e929c24b7de7012e929bc4b7de6e12eb39a44b69e5512df791a4b69e2d12da78aceecd2fbdbb66c697deda12da7776cccd22d3bb5c8697dddda8c34d676d0974f0b69616d242da205b1b0b63516c5aeec96fbbb84fc69acddda7334d24eed391a6b37769b4d31abbb4d869aceda12ebd16d662da49dda693e459c6500470 []
def K_6 : List (List ℕ) := dc 100 0xa2aeec96550b45a7709f934a1df79544b7de2d3bb4d0877de2d3d74c8877deda45a34bef21896e10b5a78b4eecd22d3bb5ea97d0efbdb48b46969e2d3bb4b4874bddda7e486877dddda7e46c877deddbbb34beeeec95ddaf54fc8d50efbbbb5d8697dddda7e468877deda45a34bef38096d3c5a77669a485b1abbb4fc69acddda69466877dddda7e456877deb512df79544b7de2d3bb44c877de5512df78b4eed12a1ebd16d677dc96fb8b54d9544b7de5192df790c4b7dc5aa6c5a776697de5512df78b4da91021df7aa64b7dea892df7a5e4b7de5512df78b4eed0fa1df77769f90ea1df7b76eecd2fbbbb578697dddd92bbb5ea9f90e21df77769f90da1df7776bb0d2fbbbb4fc8690efbdb4954697deda45a34bef2a896fbc5a7ae697de8312df79c04b69e5512da78b4eecd2fbdbb66c69a585b490b63616c6aeec96fbbb84fc69af45b59bbb4d28650efbdb48b4697de7012df790c4b7085ad3c5a77669169ddaf534d66eed34a0d43a5eeed34a0c43bef6a5dd9a5f77769f8d2fbbbb44c81d0efbbbb4fc8190efbbbb4fc8150efbdbb776697dddda9a34beeeed4b9a5f77764aeed8692bbb5ea9f90221df7776bd0d2fbbbb5d8697dddda7e406877deda45a34bef38096d3c5a77669a485b1abbb4fc69acddda69402877dddda7e3fc59c6500470 []
def K_7 : List (List ℕ) := dc 100 0x169e5512da78b4cd8d2550b45a776c34d22d3bb61669169ddb07348b4eed7f9a52f776bf4d22d3bb5f869169ddaf634b682d58a2d12c5a7f84b169eb92c5a77a4b4bc5a550b4a31690e2d2185a3e0b464168ba2d1685a2b0b43e16878eed7a9a5b48b44b2a85a2d3bb5c8692a85a2d3bb5b069169ddad6348b4eed6a1a4aa168b4eed689a5f7776b34d297bbb5569f90efbc5a7769f50f598b5f7b684b7deb145a34bef169eb9a5f78b4ef4d2fbd2f25bef2a896fbca325bef21896fbc7025bef19096fbc5d25d242d95c5b1a8b61e16c182d7e85afb8b5a78b44b7de2b12df789a4b7de1f3bb34bef2a896fbc5a77069169ddaf54f8877de2d3bb4f6877de5512e5f16cb62d7dc5ac1c5a25bef0f9dda7743bef16896fbc3e7769d90efbdb625bef6d22d1a5f78b4f5cd2fbcaa25d662da485b2f8b63516bef16896fbc50258b4f6ddda7543d3c2d7de2d3bb4e8877de2d3d734c4b16896fbc56776694bddda7e4e6874bddda7e4da87169ddac934a5eeed5e1a5b4a5e4b54c5aa88b53c16a602d4bddda7e4d259c6500470 []
def K_8 : List (List ℕ) := dc 100 0x18405b068b60c16c162d8285b048b60816c082d80c5b010b60116bfa2d7f05afd8b5fa16bf22d7e05afb8b5f516bd62d7245ae10b5b216b5e2d6b05ad50b5a816b4e2d5545aa68b5438b44b7de2c92df78b04b7de2b92e9216cae2d8d45b198b60b16bf42d7dc5af58b5c216b4f15896fbc5225bef144974f0b69216c6a2d7de2812df789e4b7de2712e3589a4b7de2612e3588c4b95c5afb8b5c28824b7de2012df787e4ba485b2b8b64916c6a2d7e85afb8b5c216b4f0f896fbc3d25c6a2d7de1e12df78764b7de1d12e9216c6b0d9dd9a5f79544b7de2d3ba34bef2a896fbc5a77269a585afbcaa25bef190974b0b69216cae2d7de2d3b834bef169da1a6928b4eb0d2fb8b54d9544b7de3212df716a9b169b51a5f79544b7de2d36934bef54c96fbd2f25bef2a896fbc5a6d069a4a2d3634fc59c6500470 []
def K_9 : List (List ℕ) := dc 100 0x5fa16bee2d69c5aa1c8625bee2d69e4292df79084b7de4192df79004b82c5afb8b5a78fe4b7de3f12e5a16bef1f497328b5f78f84b7de3d92df78f44b7de3c92df78f04b8485afbc7625bef1d496fbc7425bef1c496fbc7025bef1b496fbc6c25bef1a096fbc6725cb22d7de3312df78ca4ba585b490b65716caa2d8d45afd0b5f716b4f19096fbc6025bef17c96fbc5e25d242d95c5b1b0b63516bf42d7dc5ad3c5d25bef17096fbc5b25d402da785b4e0b69a16d2c2da4c5b490b68c16d122da205b430b67f16cfc2d9f05b3d8b67116ce02d9a05b338b66616cca2d9905b318b65a16cb22d9605b2b8b65616caa2d9245b218b64116c7e2d8dc5b1b0b63516c662d8c45b170b62d16c542d8805b0f0b61d16c242d8462d3bb4fc59c6500470 []
def K_10 : List (List ℕ) := dc 100 0xcae2d8ec5b1a8b62f16c3e2d8385b038b5fa16bee2d7085ada0b5a716a9b4bc96fbd2e25bef49c96fb8b5a7a424b7de8f92df7a384b7de8c92df7a2c4b7de8a92d2f9cc4b4be6912df79684b7de5992df79624b7de5812df795e4b7de5592ea016d3c2da585b490b68916d102d9c45b328b65a16cb22d95c5b2a8b63616c6a2d8b45b0f0b61216c182d82c5b018b60216bfa2d7e85afc0b5f716bea2d7ac5ae10b5a716aaa2d5365512df79524b7de5412e5716bef29c96fbca625bf42d7de5292df79484ba485b2b8b63516bf42d7dc5ad38b54d9464b7de5112df716b4f28496fbca025bef27c96fbc9d25d7a2dace4e12df79364b7de4a12df79264b7de4912df79224b54c5a97c8e25bef22c96fbc8a25bef22496fb8b5a79104b7de4392e9216cae2d8d6433bb4fc59c6500470 []
def K_11 : List (List ℕ) := dc 100 0x17de5512df79464b7de4312df716b4f169fe1a5a78acfacd2fbd1525b4f169f19a5b48b4f6cd2fbcaa25bef169ed1a5f79544b7de2d3d834bef4bc96fbcaa25bef28c96fbc8625bef1c096fbc6425bef174974e0b69216cae2d8d45b060b5fa16bee2d69e2d12df78ac4b7de2712df787cf5cd2fbc5a7ac697de9792df79544b7de3812df716b4f169ea9a5f79544b7de2d3d034d242d8b62d12df78acf10d2fbc5a786697de5512e3516c182d7de2d12df78acf08d2fbc5a77c697de9792dfa16bef2a896fbca325bef21896fbc6625bef19096fd0b5f78ba4ba485b2c8b65716c6a2d7e85afb8b5a78b44b7de2b12df787cef4d2fbcaa25bef169de1a69716c762d7dea992e9716c762d7dea892d5316aa353496fbd4a25bef52496fbd4725bef51896fbd4425bef50097490b68816c6b4f896fbd3d25d142d7de9e12df7a6c4ba7a9a92df7a624ba5c5b1d8b5fa16bef4c097510b69716d242da2a97bbb4fc59c6500470 []
def K_12 : List (List ℕ) := dc 100 0x63516bf42d7dc5ad3c5a25bef15896fbc3e77669169ddaf5500877de2d3bb4fe87aceda53534d2f6ec96fbdb425d2f5b896fbd62a5e697deb14b934d2d6ec96fbdb625d7a2dacc5b2f8b5f7b684b6d2d392df7b444ba5ab712df7ac52a8d2fbdb425bef58a519a5f7b69220d2fbdb425bef68896fbd6290c697deda47f34bef6d2381a5f7b684b7deb146434bef6d096fbd628ba69a585b38dbb25d662d97c5b1a8b5f7b6c4b7deda92ebd16d662da485b398b65f16cb62d95c5b1a8b62516c362d8505afd0b5f716bda2d7ac5ae10b5bdb684b6d2d912e97b604b6d2d792db616b6969c96fbda525bef68896da58325bef5e496fbd7525bef5d096fbd7125d2d5b896fbd6425bef58c97490b65716c6a2d7e85afb8b5a7ac44b6d29792db4a47168d2fbdb425b6969c96fbd628ac697deda12df7ac5140d2fbdb689c69aceda44d34bef6d096fbd6287c697de3240d34bef16a029a5f79544b7de2d40434bef16a011a5f78b5004d2fbc5a800697de2d3fd4fc59c6500470 []
def K_13 : List (List ℕ) := dc 100 0x2fbc5a776a750efbc5a77a697de5512df78cc4b9645afbc5a776a710efbc5a776a6d0efbdb425bef58a2d1a5f78b5034d2fbc5a7ae697de2d3bd34bef4bc972b8b5f79544b7de5192df79104b7de4312e5716bef19096fbc5d25d242d95c5b2a8b63516bf42d7dc5ad3c5a25bef15896fbc4125bef0f9dd9a45a776bd54d21df78b4eed4ca1df79544b7de2e92df78b4eed4c21df7b684b7deb145a34bef169eb9a5f78b4ef4d2fbd2f25bef2a896fbca325bef21896fbc6425bef17497490b65716caa2d8d45afd0b5f716b4f16896fbc5625bef0f9dd9a45a776bd54ba1df78b4eed4b21df78b4f5cd2fbc5a784698322d12df78aceed4821df78b4eed47a1df78b4eed4721df78b4f10d2fbcaa25d242d8d45b168b5f78b44b7de2b3bb51a877de5512df78b4eed44a1df78b4eed4421df78b4eed43a1df78b4eed4321df78b4eed42a1df78b4eed4221df79544b7de2d3bb506877de2d3bb504877de2d3bb502877deda12df7ac5168d2fbc5a7b0697de2d3d734bef2a896fbc5d25bf42d7de2d3bd34bef4bc96fd0b5f79544b7de5192df790e4b7de4312df78c84b7e85afbc5d25d242d95e2d3bb50059c6500470 []
def K_14 : List (List ℕ) := dc 100 0x2d3c5a776be10e2d3d760cbd50f4bdf78b4697de2d3eb34bef2a896fbc5a776bd10efbc5a776bcd0efbc5a776bc50efbc5a776bc10efbc5a776bb90efbc5a7d6697de2d3bd34bef2a896fbc5a776bb50efbdb425bef58a2d1a5f79544b7de2d3eb34bef169f19a5f78b4f5cd2fbc5a788697de2d3bd34bef4bc96fbd1525bef2a896fbca325bef21896fbc8025bef19096fbc5d25d242d9985b2b8b63516c5a2d7e85afb8b5a78b44b7de2b12df787c4b7de1dbbb34bef169a99a5f79544b7de2d336348b4eed859a45a776bd57621df78b4eed75a1df78b4eed7521e97bef168d2fbc5a856697de5512df78b4eed7421df79544b7de2d3bb5ce877de2d3bb5cc877de2d3e334bef4bc96fbd1525bef2a896fb8b5a78b4eecd22d3bb5eab950e2d3bb61869169ddaf4348b4eed769a5b48b44b169f592caa168b4eed761a45a776ba0d22d3bb5cab910efbdb4954697dedb12eb316cbe2d7deda12db4b4f168d2fbc5a808697de2d3fc34b4f2a896fbc8825bef21c96fbc8625bef21496e10b5a78b44b69e2b3bb349542d169ddaf5348b4eed722bc43bef6ee2d2b543bef6d22d1a5f78b4ff0d2fbc8625b4f169dd9a45a776bd556a1df78b4eed5021df78b4eed4fa1df79544b7de33bbb53a59c6500470 []
def K_15 : List (List ℕ) := dc 100 0x297bbb5fa9f934a95f7776b293f1fb52bef4bc96aac5a7769f8dea95f7a4b1693f1b752bef169f5af443bef169f5aec43bef169ec27e352a5169ddafd4fc6814afbc5a776a010efbc5a77a697de2ebbb4fc6714a2d3bb5fa9f8cca95f78b4fad3f19852bef6d22d1a5f78b4eed3f18c52bef169ddabc43bef169ddaad43bef6d22d1a5f78b4ff0d2fbcaa25bef28c96fbc8625bee2d69e2d3bb348b4eed7aa7e314a57de2d3eb4fc61d4afbc5a7769f8bc295f78b4eed3f17752bef169ddaf443bef169ddaec43bef169dda9c43bef2a896fbc6425cae2d7de2d3bb534877de2d3bb52e877de2d3bb500877deda12df7ac5168d2fbc5a81a697de2d3d734bef169de9a5f7a5e4b95c5afbcaa25bef28c96fbc8625bef198972b8b5f78c84b7de2e92e9216cfc2d9645b2b8b65516c6a2d7e85afb8b5a78b44b7de2b12df78824b7de1f3bb34bef169da9a5f78b4ea4d2fbc5a6d4697de2d367348b4eed7aa7e43bef169dda7c43beeeed3f20443beeeed3f1fb43bef1693f1b643bef1693f1b42e4a57de2d3bb534877de2d3bb52e877de5512df78c84ba485b2b8b65516bef169dda7e2e2a57de5512e9216c3c2d7de2d3bb4fc877dddda7e3f65b14afbc5a7769f8b4295f7b69168d2fbc5a8086969e2d3bb628877dedb45a34bef169ec1a5f79544b7de2d3d734b4f159ddb0643bef6d22d1a5f78b4f5cd2fbc5a7aa697de383bb5f059c6500470 []
def K_16 : List (List ℕ) := dc 100 0x17de553364fc64d4afbc5a7769f8c9295f78b4eed7621df78b4eed72a1df78b4f8cd2fbd4725bef4bc96fbd1525bef2a896fbc5a7769f90e2d3bb4fc9a4c896761bef2a9ddabc4fc57d86fbbbb4fc8ccb395e61954eed5e269438b4eed34a332ce52986fbcaa776af13f14661bef1693f2332ce4dd86fbbbb5d8697dddda7e46859c9530df7954eed3f167242c37de553bb4fc59c8fb0df7954eed3f167238c37de553bb4fc59c8c30df7954eed3f16722ec37de2d3bb46659c8830df7954eed3f16720ec37deddcaa578877def9caa34bef2aa0a27e2ce3f986fbcaa7769f8b38ef61bef2a9ddb0643bef2a9eb9a5f7954eed3f21df7954eed0c9671ccc37de2d3bb4fc877de2d3bb4f859c72b0df78b4eed7c21df7b69168d2fbc5a7ae697de2d3d534bef4bc96fbcb125bef2a896fbc7025bef169dda7e2ce39186fbc5a7769f90efbbbb4fc7ecb38dc61bef169dda8043bef169de9a5fa8b4eed3f21df77769f9199671b2c37de2d12df78aceed3f1671b0c37de2d3bb5d8877de2d3bb51a877de2d3c434bef2a897490b63516c5a2d7de2d3bb4fc877dddda7e3e459c6bb0df7954eed3f1671aac37de2d3bb4fc59c6a30df78b4eed3f1671a6c37de2d3bb4fc59c6930df78b4eed3f16c52bef2a897490b61e16bef169dda7e2ce34586fbc5a7769f8b38cf61bef169dda9043bef169eb9a5f78b4f08d2fbcaa25c6a2d8305afbc5a7769f8b38ce61bef169dda7e2ce33586fbcaa7769f8b38cc61bef2a9dda7e2ce32d86fbd358b4fad0efbd258b4eed0efbc5a776de576295f7b77169f5ace52c774bdddb0643d674d496fbd2f25a5e2d48e2d3bb5fa877de5512df78b4eed6921eb3c76eed6721df78b4eed6621df7b684b7deb145a34bef2a896fbc5a77669169ddaf55949f86500470 []
def K_17 : List (List ℕ) := dc 100 0x17e85afb8b5a78b44b7de2b12df789a4b7de1f12df7872eecd2fbbbb76a697ddddb4e34beeeed9e1a5f7776ce8d2fbbbb66c69a485afbbbb666697ddddb3034beeeed939a45a776bd4d22d3bb5ac9f90f59df725bef169dda7c43bef169dda7343bef169dda6e43bef169dda6d43bef6d22d1a6b3bee4b7de7012df79544bacc5b368b65f16c4a2d7de2d3bb348b4eedcf9a5f7776cccd359bbb4fc9a50efbbbb4fc8d519a95f78b4eed3f23252bef169dda7e462a57de2d3bb4fc8bd4afbc5a7769f917295f78b4eed3f22d52bef6d096fbd628b4697de5512df78b4eecd22d3bb5ea9f916296b37769f919a2852bef2a9ddabc43bef169dda33444a57de553bb578877de553bb480877de2d3bb4668814afbcaa776af10e295f7954eed5e21df7954eed59a1952bef2a9ddabc42ea57dddda7e4668114afbbbb4fc8cd0efbbbb4fc8b0fda95f7776bb0d2fbbbb4fc8d0fd295f7b69168d2fbce025b4f169dd9a69216c6aeed3f1a6b37769a5199f252bef2a9dda7e3c6a57de553bb4fc7894afbcaa7769f8f0a95f7954eed4d21df7954eed4ba1df77769f91a9d752bef2a9dda7e39aa57de553bb4fc7314afbc958b49f8dba95f7954af13f1b652bef2a9dda8043bef2a9de9a5fa9544b7de50bbb4fc6a54afbcaa7769f8d2a95f7954eed3f1a252bef2a9dda7e342a57de2d3bb500877de2d3bd34d2e2d8ec5afbcaa2595523896fbc5d7769f90e2d3bb578692a9dda7e4d26814afbcaa7769f8cc295f716b4f169dda7e32ea57de553bb4fc6554afbcaa776bb10efbcaa7d6697de553bb4fc64cb380470 []
def K_18 : List (List ℕ) := dc 100 0x2fbca1776697de553b834bef2a9b51a4aa776c34d2553bb5eaaf10efbcaa776ae50efbcaa776ad90efbcaa776ad10efbdb4954697de553bb566877de553bb554877de553bb54e877de553bb53a877de553bb5389f94afbcaa776af10efbcaa776ae53e295f7954eed5e27352bef2a9ddabc4dca57de553bb5789b54afbdb495469af45b598b65f16bef2a9dd9a4aa776e7d5e26952bef2a9ddabc4c8a57de553bb5789894afbcaa7769f928a95f7954eed3f24252bef2a9dda7e480a57de9792df78b4eed3f23f52bef169dda7e47ca57de553bb4fc8e94afbbbb60caf10f2fdf725bef09896fbc14776697ddddabc4fc8d54afbc5a776bb10efbc5a776697ddddaec4fc8d14b4bdf7b771690efbdbb8b4fad0f59df7b7669acefbce134bef6ec96fbce1954697dee012df7b764b7deda12df7b524b7dc5addda725bef38496fbce025bef37896fbcd325bef34a2d1a5f7b77159dda1df79c2eedc321df7b764b7de7092df79bceed99a1df78b4eed7621df78b4eed5221df78b4eed4d21df78b4eed4ba1df78b4eed4821df78b4eed4021df7b684b7deb145a34bef169eb9a5f78b4f0cd2fbc5a784697de2d3bd34d67a5c9759e3b25d7a2dacc5b490b635bee4b7deb512df7a5e4b7de7b92df79c04b7de5c92df79544b7de5192df79424b7de4312df78c84b7de2e92e9216cd02d95c5b1a8b61e16c1a2d8322d3bb4fc8ccb380470 []
def K_19 : List (List ℕ) := dc 100 0x8b4eed3f1671bea52a9dda7e2ce1d02730df7954eed3f16708cc3169dda7e2ce3282130c5a7769f8b38ca082c37de5512d8a8b4eed3f167528b4eed3f1671bea53ba2d3bb4fc87169ddb86348b4eed3f1a45a4fc92cd1dda7e3ae59c65040618b4eed3f1671940f5862d3bb4fc5ec6503861bef255dda7e43beeeed3f2332ce0d1862d3bb4fc59c6502361cbf169dda7e35200c02b85f78b4eed6527e466c37de2d3bb5949f91630df7955051f5a7e352c37de2d3bb4fc8ccbc30e5fbef2a8d2fbc958b4697de55414776877de2d3bb69c877de553bb5789f94afbc5a7769f919a95f7954eed3f1d72e4c37de2d3bb4fc8ccb630df7954eed862ec52d2f7deddcaa43bef6d25545a43bef6ee553eb43bef74896fbdd025bef71c96fbdc025bef6ec96fbdb425bef6a496fb8b5bbb4e4b7ded192df79c24b7de7012df79be4b7de6f12df79a64b7de694aa34bef6ee509a5f7955218d2fbcaa90a6969e5545a776877de433bb70c877deddcaa66c877de553bb60c877de553bb5fa877de553bb5f4877de553bb5f0877de5512caa8b4eecd2553bb60cbd50efbcaa776bb10efbcaa776b4d5e295f7954eed5e2a452bef2aa2d3bb53aa57de5545a34bef2a9f5bbb538a597efbcaa34bef2562d1a5f7955051dda1df78b4eeda721df7954eed5e29a52bef2a9ddabc52ea57de553bb578a454afbcaa776af148295f7954eed5e28052bef2a9ddb1e43bef2a9ddb1d43bef2a9ddb1b43bef2a9ddb0c43954eed8daf543bef6d096fbd62954697de553d834bef2a9eb9a5f7954ef4d2fbd5325d2c2da485b2b8b63616c6a2d7e85afb8b5eb16b4e2d536553bb5789f8b380470 []
def K_20 : List (List ℕ) := dc 100 0x17de2d3bb2ce3284e30df78b49f8b38ca136c37de2d3bb734877de553bb70c877de553bb4fc59c4b30df78b4eed3f0ca11cc37de2d3bb4fc877de2d27e49632846b0df78b4b713f0ca116c3169dda7e2ce32843b0df78b4eed3f0ca108c37de5512df78b4eed3f0ca106c362a7745a7769f94ac545a776e190f2f8b58a9544b6285a4ac5a25b150f8962d40a776692a9ddabc4fc8762a2d27e49687169dda7e46687629dda7e3ae87169dda7e34087169dda7e32659d4a2d3bb4fc59c8c2945a7769f8b38e6528b4eed3f1671b2a5169dda7e2ce3554a7745a776e190e774aa25a4a2d3ba2d12c5a7baeed3f21cee8b49f925a1cee7769f8eba1c5a7769f8dea1c5a7769f8ce21c5a7769f8c5a1c5a7769f8b9a1c5a7769f8b921da9169a7169dd9a4aa168b4eedc31a45a776bb0d22d3bb53a69169dda9a348b4eed4b9a45a776a00d2da0b5628b44b16a0692c5a7fc4b169eb92c5a7904b169de92d6a16a5e2d3005a550b4a31690c2d1c85a338b464168c22d1745a2d0b4561689a2d0f85a1cbbb4fc69169dda7c348b4e1896550b45a4fc92cd1dda7e40e68eed3f1fb347769f8f19a3bb70c4aeed3f12a7e49675cd1dda7e38059d0e2d27e2ce4e0652945a7769f8b38ad528b4eed5e167140a5169dda7e1942103a30c5a7769f8b38ca0e6c3169dda7e2ce3283930c5a7769f8b38ca0e0c31addda7e2ce3283730c5a7769f8b38ca0dac3169dda7e2ce3283630c5a7769f8b38ca0d4c3169dda7e2ce32832b0c5a7769f8b38ca0b0c37de553bb4fc59c2700570 []
def K_21 : List (List ℕ) := dc 100 0x5f77fc4b7ddeb92df77904b7ddde92e9216cbe2d96c5b2b8b63516c3e2d8505b070b60316bfc2d7e85afb8b5a716b062d5705a91bbb25776c3495ddaf54fc697dddda7c34beee18972f8b5f74fc92ceba1df77769f8eb21df77769f8eaa1df77769f8e9a1df77769f8e921e077769f8e821df77769f8e721df77769f8e4a1df77769f8e3a1df77769f8e2a1df77769f8e0a1df7776e18d2fbbbb4fc697dd3f24b380877de2d27e36e877de2d27e36c877dddda7e356877de2d3bb30259d4afbc5a7769f8b0a95f79544b97c5afbc5a7769f8afa95f77769f8ef94e528b4eed7ea7e43b682d58a2d27e2ce5294afbc5a7769f8a3295f78b4eed8321df78b4fad3f14552bef169ddb9227ca57de2d27e2ce4e14a2d3bb4fc59c8f295f78b4eed3f11d52beeeed3f167236a57de2d3bb2ce4514afbc5a77659c87295f78b4eed83106528b4eed3f167202a5169dda7e2ce3c14afbc5a4fc59c77295f77769f8b38ec529dd169dda7e438b4eedc31a45a7769f8d22d27e49668eed3f1d72ce37c6530df79df169dda7e190c37de2d3bb4fc877de2d27e49659c6330df78b4eed3f16718ac37de2d3bb70c877de2d3bb4fc877dddda7e3ae59c61b0df78b4eed3f167184c37de2d27e4a659c5eb0df77769f8f1967172c37de2d3bb57859c5930c5a7769f8b38ca15cc37de2d3bb4fc59c56b0df78b4eed3f167158c37de2d3bb57859c55b0df78b4eed3f167154c37de2d3bb57859c54b0df78b4eed5e167142c37de7745a776af14afbc5a776af0c5a95f78b4eedb6a1df78b4ff8d2fbc8625c282d7de2d3bb578877de2d2bc496877ddddabc3ae59c5030df78b4eed5e16713cc3169dda7e2ce3284e80570 []
def K_22 : List (List ℕ) := dc 100 0xbef6a496fbcd38b4697de5512e5f16bef169c31a5f78b4bb0d2fbc5a534697de2d29734bef169401a5f7ad44b7de9792df79804b7de5512df794c4b7de5192df790c4b7de3b12df78e44b7de3212df78ba4ba485b2f8b65b16cae2d8d45b0f8b61616c282d8485b070b5fa16bee2d69c5ac18b55c16a4716896fbc5625bef13496fbc3e25bef0e4962d2f5258b4b613f1a5f78b49f125a1df78b49f92521df78b49f922a1df78b49f91ea1df77769f91aa1df78b4eed1321df78b4eecd2fbc5a4968950efbc5a5888890efbcaa25bef169dda2043beeeed3f21c43bef1693f21643bef1693f21343bef385dda0d43beeeed3f20743beeeed3f20443bef6eddd9a5f7776e18d32f8b5f77764aeed7aa7e34bee9f9259fb43beeeed761a5f77769f8fd21df77769f8d2fba7e4967dd0efbbbb4fc7d90efbdb48b4697de7012da78b4eecd2fbdbb66669a485b1abbb4fc69acddda693e4877dddda7e3c8877ddddb8634beeeed3f1a5f74fc92cf1a1df77769f8f0a1df77769f8ee21df77769f8eda1df77769f8ed21df77769f8eca1df77769f8ec21df7b524b7de69bbb34cbe2d7ddddb8634beeeed761a5f7776ba0d2fbbbb534697dddda9734beeeed401a5f7b684b7deb112df781a4b7de0227e3ae59c6500570 []
def K_23 : List (List ℕ) := dc 100 0x63616c6a2d8b45b118b62116c3e2d8785b0c0b61616c2a2d8505b090b60f16c1c2d8305b058b60316c042d7f85afe8b5fa16bee2d7b45af58b5e416bba2d7545aea0b5c216b602d69c5ace0b58316af62d5845aae0b55516a9e2d5345a9d0b52a16a462d44e2d12e5f16bee2d69e2b12df78aa4b7de2a12e5f16bef14c96fbc5125bef14097490b5f789a4b7de2592df78944b97c5afbc4925bef10496fbc3e25bef0f0971a8b5f78724b7de1c12e3516a5f0c096fbc2625bef091dd9a5f78b4ee4d2fbcaa25cbe2d7de2d3b834bef169d51a5628b4e7cd2fbcaa25bef169b51a5f78b4da4d2fbd6e6ac69169ddb46348b4eed9f9a45a776c6cd22d3bb61a69169ddaf7349542d169ddaf5348b4eed721a45a776b60d22d3bb590697de2d2c04fc877de5512e5f16bef169dda7c43bef169dda7743bef169dda7543c4d169dda7343ad42d4bddda7e4d2877de70bbb4b4877de2d27e4a4877de2d27e49859c6500570 []
def K_24 : List (List ℕ) := dc 100 0x5f7ada4b7deb592e5f16c762d7deb512d6aab84b7dea992df7aa24b7de9e12e9216c6b4d496fbd3225cbe2d7de9812e9716cbe2d8ec5afbd2f25a5f48c96fbd1525bef39496fbcce25bef32496fbcc225bef304972f8b5f79804b7de5f92df79644ba585b490b65716c6c2d8d45b0f8b60e16bf42d7dc5aea0b5a716a9b2a896fbca825bef29c96fbca625bef29496fbca325bef28496fbc9e25bef27096fbc9a25bef24096fbc8c25bef22096fbc8725bef21896fbc8525bef1fc96fbc7d25bef1f096fbc7625bef1cc972f8b60e16bef1c896fbc7025bef19c96fbc6625bef194972f8b65716bef19096fbc6125bef180972f8b5fa16bef17497530b6a516d3c2da585b4a0b69216d102da105b410b67116cd42d9a45b328b66116cbe2d9785b2e8b65c16cb62d9685b2c8b65716caa2d8e22d3bb4fc59c6500570 []
def K_25 : List (List ℕ) := dc 100 0xbef169c336943bef169fb36343bef169ddb4743bef169ebb06438b4eedc32f543bef169ddaf443bef169ddaed43d2f7de2d1a5f78b4facd2fbcaa25cbe2d7de2d3bb5d8877de2d3bb5d0877de2d3bb5ca87169ddaec5c8877deda45a34bef21896d3c5a77669169ddaf5578877de2d3bb53a877de2d3bb538877de5512df78c84b97c5b2b8b5f78b4eed4d21df78b4eed4c21df79544b97c5b2d8b5f78b4eed4ba1df78b4eed46a1df78b4eed44a1df78b4ef4d2fbcaa25bef174972f8b5fa16bef169dda8043bef75896fbdb425bef58a551a5f7bde4b7deef92df7bac4ba4add92e5f16bef6dc96fbdb625d662d97c5afbdb425b6969c974956e25cbe2d7deb392eb316cbe2d8985afbd6225ac557096fbcb68b4697deda12df7ac5134d2fbc64828697de2d41234bef16a071a5f79544b7de5192df78b5034d2fbc5a808697de2d40334bef169ff9a5f79544b7de4312e5f16c282d7de2d3fe34bef169fe1a5f78b4f60d2fbcaa25cbe2d7de2d3d734bef169ea9a5f78b4f24d2fbcaa25cbe2d96c5afbc5a790697de2d3c234bef2a896fbc5d25cbe2d7e85afbc5a77a697deed12df7bb24b7debf92e35adc4b97eb6bbb4fc59c6500570 []
def K_26 : List (List ℕ) := dc 100 0x5f77769f8eb99c52bef169dda7e31ca57de2d3bb4fc6354afbc5a776e190efbc5a776af10efbc5a7fc697de5512df790c4b97c5b0a0b5f78b4eed3f21df78b49f925a1df77769f8eb98b52bef169dda7e314a57de2d3bb4fc5d14afbc5a776e190efbc5a776a5d0efbc5a790697de5512e5f16cb62d7de2d3bb4fc877de2d27e496877dddda7e3ae5cd4afbc5a776e190efbc5a776a690efbc5a828697de5512df78c84b97c5b2b8b5f78b4eed3f21df78b49f925a1df77769f8eb97252bef169dda7e2e2a57de2d3bb4fc5b14afbc5a7769f8b5295f7b535a8d2fbda925bef34e551a65f16bef6c496fbdad25cbe2d7ded492e2616b5369c96d4d5c25bef4ec972f8b5f79b24b97c5afbcd38b4697de2d3f3776877de2d3bb712877de2d3bb70e877deda12df7ac5168d2fbc5a81a697de2d3fe34bef169eb9a5f78b4f20d2fbc5a77a697deb512df7a784b7de9792df79804b7de5512df79464b7de4312df78fa4b7de3912df78c84b7de2e92e9216d102d97c5b2d8b65a16cae2d8d45b0f8b61416c1c2d7e85afb8b5a716b062d5705a9d0b5238b44b7de2b12df789a4b7de2512df787c4b7de1cbbb70c877de2d3bb70a877de2d3bb708877de2d3bb700877de2d3bb6fe59c6500570 []
def K_27 : List (List ℕ) := dc 100 0xbef3ba2e9a5f7bbc4b7debe12d7cab84b7dea712e5f16bef4ac972f8b62616bef4949692d2325bef3c097490b67116cbe2d9785b2d8b65716c6a2d87c5b0a0b60e16bf42d7dc5aee8b5a716b062d5705a91cee25bef3a496fbce825ce739896fbccd25bef31896fbcad8b4697de7745634bef3ba2a1a5f79dd134d2fbcf788c697de7743e34bef49496fbcee872697de2d41c34cbe2d7de2d3e234bef169ef1a5f79544b97c5afbc5a7baeed0efbc5a7d6e990e92c5a776e7d0efbc5a776e410efbc5a776dd10efbde08b4d4d0efbd25776ccd0e7745a776bd50efbc5a776b293f295f79dd169dda7c52bef4062d3bb4c8a57de7745a70c877de774aa34bef494972f8b5f79dd168d2fbc5a7ba9f925a95f78b4eed3f23b52bef3b9dda7e3f6a57de773bb4fc78d4afbcee776e190efbd2525cbe2d7de7712df77baeed3f21df79dc9f9259d752bef169dda7e390a57de773bb4fc7014afbc5a7769f8df295f78b4eedc321df79544b97c5b0f8b5f78b4eed3f21df78b49f925a1df77769f8eb9bd52bef169dda7e43beeeed3f1d7378a57de2d3bb4fc6ed4afbc5a7d69f8da295f78b4eed4021df78b4ef4d2fbc5d7769f8d4a95f78b4eed3f1a752bef169dda7e348a57de2d3bb4fc6794afbc5a776e190efbc5a81a697de5512df79464b7de2d3bb4fc877de2d27e4966706500570 []
def K_28 : List (List ℕ) := dc 100 0x17dddda7e3ae6814afbc5a7769f8cc295f78b4eed3f19452bef169ddb8643bef169ddaec43d2f7de2d1a5f79544b97c5afbc5a7769f90efbc5a4fc92d0efbbbb4fc75cc9a95f78b4eed3f19152bef169ddabc31659d86fbd8b8b4eed3f16561bef169dda7e2ce47d86fbcee8b4eed3f295f78b4eed3f1bd52bef6ee2d3bb43bef169ddb8643bef39496fbcc025bef2a897350b65f16c3e2d7de2d3bb4fc877de2d27e496877dddda7e3ae59c8c30df78b4eed3f16722ec37de2d3bb57859c8630df78b4eed3f1671cec38eefb92df79dd169dda7e52bef169ddb8643bef169ddb0643bef169eb9a5f79644b7de5512df78e44b9845b2f8b60e16bef169dda7e43bef1693f24b43beeeed3f1d72ce39986fbc5a7769f8b38e461cbe2d62a2d3bb348b4eed5e27e2ce37d86fbcee8b4697de2d3eb7769f94afbc5a776e190efbd6e25d082d97c5b1a8b5f78b4eed3f21df78b49f925a1df77769f8eb9671b2c37de2d3bb4fc59c6bb0df78b4eed3f1671aac37de2d3bb4fc59c68b0df78b4eed3f16719cc37de2d3bb4fc59c65b0df7b533b8d2fbd2525bef3ba69c5a776a57de774aa34bef494972f8b5f79dd168d2fbc5a7baeed0efbc5a776e41c3295f79dd169ddaec52bef3ba2d3bb534a57de7745a776a5d4afbcee8b4eed40295f7ac5494d2fbddf25bef6d096fbd629dd1690efbcee8b50350efbcee8b4ff90efbcee8b4f5d0efbcee8b4f210efbcee8b4ef50efbd6a25bef4be771a5f7a4b384d2fbcee982697de774c034bef53896fbd2525bef3ba551a5f79dd2a0d2fbcee946697de7748634c777dc96fbcee8e4697de774647769f86500570 []
def K_29 : List (List ℕ) := dc 100 0x5f79344b7de4b12df792b168d2fbd8a8ac697dec545134bef62a269a5f7b15104d2fbd9525bef64496fbd8a25bef2aa1f1a5f7b144b7de4d43934bef16a0e9a5f787d050d2fbc5a818697de2d40b34bef76896fbd6a25bef2a8971d8b5f78b44b16a1840a34bef169f73bb43bef6462d3a943bef169ddb9843bef2a9ddb6d43bef169ddb4a43bef255ddb3343b15169ddaf543bef2a896fbca325bef21896c1c5a776af10efbcaa776acd0efbc5a776a9d3f295f7b15169dda7c52bef62a2d3bb4eea57de553bb5789a54afbdc78b4eed2fa95f7b15169c321e5fbee4b7dec54aa34cbe2d7dec512d8ab064b7de4ac5a34bef62a1f1a5f78b5028d2fbcaa5789f925a95f78b4eed3f24052bef169dda7e46aa57dedd92df79c3169dda1df78b4eedc321eb3bee4b7de7092df79544b7de2d3bb34beeeed99a7e43bef169dda6943bef1693f24b466a57de2d3bb4fc877de2d27e4968c14afbc5a7769f916295f79544b7de2d3bb5788654afbc5a7769f90a295f7b14eed3f21df77769f91a9fb52bef62896fbcaa25bef051dda7e3c6a57dec53bb70c8797c5afbd8a25b1560c96fbc9525bef029dda7e43bef6293f24b43beeeed3f2333aea57de2d3bb4fc7354afbc5a7769f90efbbbb4fc75ce6295f78b4eed3f1c352cbf7dc96fbd8a776697ddddabc4fc877dddda7e3c67014afbc5a776a00d4a95f78b4eed3f1a852bef169dda7e34aa57de2d3bb4fc6894afbc5a776e190efbd5325bef4bc96fbcaa25d2e2d7de2d3bb4fc877de2d27e496680b380570 []
def K_30 : List (List ℕ) := dc 100 0xbef62a7745a4fc92d86fbcee8b4eed3f23361bef62a773bb4fc75d86fbd8a8b4eed3f1bd61c777dc96fbcee8b4eed3f1a061cbf7dc96fbd8a8b4eed0efbc5a776af13f19c61bef3ba2d3bb4fc64d872fdf725bef62a2d3bb4fc62d86fbd8a8b4697de2d4147769f8b9b0df7b144b7de5545a7769f8b930df7b53628d2fbd8a9a6697de69c958b4877ded4c5a814eed4b2fdf725bef62a551a65f16bef62896c558325bef2562d1a5f7b150f8d2fbc5a814eed0efbc5a776e61c3295f7b15169ddaec52bef6ec96fbce1954697ded012df790d168d2fbc5a7fceed0efbcaa776e190efbcaa776c195e295f7b144b7de5545a34bef16a0a3bb534a57dec512df7955168d2fbc5a828eed4ba95f7b15169dda8052bef6d2c51a5f7b15588d2fbd6292b1690efbd8a8b50350efbd8a8b4ff90efbd8a8b4f5d0efbd8a8b4f210efbd8a8b4ef50efbd8aad4697dec552f34bef62a601a65fc764b9bc5b2f8b64cbee4b7dee392df7b152a8d32fdf725bef62a519a6b3bee4b7de7092df7955254d32fcaa91c6997efb92df7b15218d2fbd8a8e4697dec546434bef62a2e9a5f7baa4b7dec692e9216cbe2d96c5b2b8b63516c3e2d8505b070b5fa16bee2d7085ad3d8a25bef614972f8b64c16b8e2d62ac192df7ae64b7545ac555c25bef53c96fbd3925b142d53e9192df79984b7de62c5a7769f8b380570 []
def K_31 : List (List ℕ) := dc 100 0xbef169dda7e466a57dec53bb4fc75d4afbc5a7769f8d0295f78b4eed3f1932cec37de2d3bb4fc59c8c30df78b4eed3f1671ccc37de2d3bb4fc59c6cb0df79dd169ddb8652bef3ba551a5f7a4a4b97c5afbcee8b4697de2d3dd7769f94afbcee8b49f925a95f79dceed3f1d752bef169dda7e37aa57de2d3bb4fc6714afbc5a7769f8c5a95f78b4eed3f17352bef169dda7e2e4a57ded492df79a7169dda1df79544b97c5afbc5a776e190efbc5a776bb10efbc5a776a690efbc5a776a5d0efbc5a776a010efbdb425bef58a2d1a5f78b5034d2fbc5a7fc697de2d3d734bef169e41a5f78b4ef4d2fbd6a25bef4bc96fbcc025bef2a896fbca325bef21896fbc7225bef19096fbc5d25d242d97c5b2d8b65716c6a2d87c5b0a0b60e16bf42d7dc5ad38b58316ab82d48e2d12df78ac4b7de2692df787c4b7de1cbbb348b4eed7aa7e43bef169dda7c43bef169c31a5f79544b97c5afbc5a4fc92d0efbbbb4fc7ed0efbbbb4fc78d0efbbbb70c6997c5afbbbb4fc697dd3f24b3ae877dddda7e38059d4a2d3bb4fc59c6f8ca61bef169ddabc2ce28186c545a7769f8b3a94ee8b4eed3f21c5a776e18d2550b45a7769f8d22d27e49668eed3f1d72ce3283a30c5a7769f8b38ca080019c2fbd8a9dd169ddb8661cbf7dc96fbd8a9dd2a90efbd8aa4a6997c5afbd8a25b1560e771a5f7a4a4b7de774958b4877dec54ee87c877de7745a814877dec545a34bef16a053dd776a57de774aa776af13f00570 []
def K_32 : List (List ℕ) := dc 100 0x5f78b4eed3f167194039c6fbc5a7769f8b38ca01ae37de2d3bb4fc59c6500c71bef2a89afbc5a7769f8b38ca016e37de2d3bb4fc59c6500a71bef169ddaec44bef169eb9adf79544d7de2d3bb4fc59c6500971bef169dda7e2ce3280338df7954eed5e27e53bef169dda7e466a77de553bb4fc6a54efbc5a7769f8d016762bef169dda7e2ce3658afbc5a7769f8ce29df78b4eed3f17253bef169ddaec44bef169dda9a44bef169dda9744bef169de9adf79544d7de2e935fa17bef169dda8044bef6d09afbd628b46b7de2d3d735bef2a89afbc5d26bf42f7de2d3bd35bef4bc9afd0bdf79544d7de51935f790c4d7de32135fa17bef1749b490be5717c6a2f7e85efb8bda78b44d7de2b135f787ceecd62d3bb5ea9f912fbc5a7769f112fbbbb4fc7ecb3a9df78b4eed3f16553bef169dda7e2bca77de2d3bb4fc51465315f78b4eed3f167190c57de2d3bb4fc59c60b15f78b4eed3f167156c57de553bb4fc59c2280371bef169dda7e2e4a77de2d3bb5d8897de2d3bb534897de2d3bb52e897de2d3bb500897deb145a35bef169eb9adf78b4ef4d6fbd2f26bef2a89afbca326bef2189afbc6426bef1749b2b8be3517bf42f7de2d135f787ceed3f16719400002c05f78b4eed3f167194021c2fbd8a8b4eed3f16761bef3ba2d3bb4fca57de2d3bb70c877de5512e5f16bef169dda7e43bef1693f24b43beeeed3f1d72ce329862d3bb4fc59c6507400ee17dec54ee8b4eed3f30df7b15169ddb8652cbf7dc96fbd8a9546997c5afbd8a25b1560c96fbc958b4697dec543e34bef16a053bb43bef2a9ddabc4fca57dec545a4fc92cb380670 []
def K_33 : List (List ℕ) := dc 100 0x18305efd0bdf717b4f1689afbc5626bef1349afbc4626bef0f89afbc367766b169ddaf54fc897de2d3bb4f8897dddda7e466897dddda7e432897dddda7e402897dddda7e3f6897dedd935f79c2eecd6fbbbb5206b8d45efbbbb4fc6b7dddda693e459d4efbc5a7769f8a729df78b4eed3f14b1940d1c6fbc5a26bef159dda7e2ce32819b8df78b4eed3f1671940c9c6fbc5a7769f8b38ca062e37de2d3bb4fc59c6503071bef169dda7e2ce32817b8df78b4eed3f1671940b9c6fbc5a7769f8b38d762bef169ddaec44bef169dda8d44bef169e21adf79544da485f1a8be2d17bef169dda7e44beeeed3f1f22ce32816b8df78b4eed3f1671940b1c6fbc5a776a9112fbcaa26bef169dda7e44bef169dda692ce32815b8df78b4eed3f1671940a9c6fbc5a7769f8b38ca052e37de2d3bb4fc59c6502871bef169dda7e2ce32813b8df78b4eed3f167194099c6fbc5a7769f8b38ca04ae37de2d3bb4fc8ccb3b15f78b4eed3f1671a2c57de2d3bb4fc5b14efbcaa26d242f8785efbc5a7769f8b38ca048e3a485efbc5a7769f8b38ca046e37de55135f78c04d7de2d135f789aeed3f167194089c6fbc5a7769f8b38ca042e37de2d3bb4fc59c6502071bef169dda7e2ce3280fb8df78b4eed3f167194079c6fbc5a7769f8b38ca03ae37de2d3bb4fc59c6501c71bef169dda7e46659d8afbc5a776a5d12fbcaa26bef2189afbc5a7769f912fbbbb4fc7ecb38ca036e37de2d3bb4fc59c6501a71bef169dda7e2ce3280cb8df78b4eed3f167194061c6fbc5a7769f8b38ca02ee37de2d3bb4fc8ccb3b15f78b4eed3f167194059c6fbc5a7769f91996762bef169dda7e2ce3398afbc5a776a4112fbc5a7ae6b7de2d3c235bef2a89b1a8be0c17bef169dda7e2ce3280ab8df78b4eed3f167194051c6fbc5a7769f8b38ca026e37de2d3bb512897de55135f78b4eed3f225f78b4eed3e167194049c6fbc5a7769f8b38ca022e37de2d3bb4fc59c6501071bef169dda7e2ce3280780580 []
def K_34 : List (List ℕ) := dc 100 0x5f7a5e4d95c5efbcaa26bef28c9afbc8626cae2f7de32135f78ba4da485f2b8be5517c6a2f7e85efb8bda78b44d7de2b135f78824d7de1f3bb35bef169da9adf78b4ea4d6fbc5a6ce6b169ddaf54fc897de2d3bb4f8897dddda7e3f6897de2d27e36859c65315f78b4eed3f16717ac57de2d3bb4fc59c5cb15f78b4eed3f16716cc57de2d3bb4fc59c5084571bef169dda7e2ce3282238df78b4eed3f17253bef169dda7e2e2a77de2d3bb534897de2d3bb52e897de55135f78c84da485f2b8be5517bef169dda7e2ce32821b8e5717bef169dda7e2ce3282138df78b4eed3f167194105c6fbcaa26bef169dda7e2ce3282038df78b4eed3f1671940fdc6fbc5a7769f8b38ca07ce37de2d3bb4fc59c6503d71bef169dda7e2ce3281e38df78b4eed3f225f77769f8fd9671940edc6fbc5a7769f8b38ca074e37de2d3bb4fc59c6503971bef169dda7e352a77de2d3bb4fc5ed4efbcaa26bef169dda7e2cea77de2d3bb4fc5286503871bef169dda7e2ce3281bb8df78b4eed3f1671940d9c6fbcaa776af13f16762bef2a89afbc5a7769f8d4a9e3617bef2a89afbc5d26c6c2f7de2d3bb4fc897dddda7e432897dddda7e3e459d4efbcaa26bef169dda7e2943281ab8df7954eed5e27e53bef169dda7e466a77dddda7e4667c8b3b15f78b4eed3f1671aec57de2d3bb4fc59c67315f78b4eed3f17253bef169ddaec44bef169dda9a44bef169dda9744bef169dda8d44bef169dda8044bef6d09afbd628b46b7de2d3d735bef169e11adf78b4ef4d6fbd3e26bef4bc9b1a8bdf79544d7de51935f790c4d7de32135f78ba4da485f2b8be3517c5b169dda7e2ce3281a00580 []
def K_35 : List (List ℕ) := dc 100 0x17de2d3bb4fc59c6505371bef169dda7e46659d8afbc5a7769f8b38ca0a4e37de2d3bb4fc59c6505171bef169dda7e2ce3282838df78b4eed3f16719413dc6fbcaa8b4eed3f29df78b4eed3f1a92cec57de2d3bb4fc59c6fb15f78b4eed4ea25f79544d7de33935f78b4eed3f167194c57de2d3bb4fc59c5ab15f78b4eed3f167140c57de553bb4fc59c3a04e71bef169dda7e2ce32826b8df78b4eed3f167194131c6fbc5a776a6912fbcaa26bef1909afbc5a7769f8b38ca096e37de2d3bb530897de55135f78ba4d7de2d3bb4fc59c6504a71bef2a9ddabc4fca77de2d3bb4fc8cd4efbcaa7769f8eb96762bef169dda7e2e4a77de2d3bb4fc5c54efbc5a776bb112fbc5a776a6912fbcaa26bef169dda9744bef169dda8044bef6d09afbd628b46b7de2d3d735bef169de9adf7a5e4d7de55135f79464d7de43135f78c84d7de2e9369217cae2f9545f1a8bdfa17bee2f69e2d135f78ac4d7de1f3bb358b4eed7aa7e44bef169dda7c44bef169dda7744beeeed3f1fb2ce3298afbc5a7769f8b38b9092e37de2d3bb4fc59c6504871bef169dda7e2ce32823b8df78b4faddda7e352c57de5545a35bef2a9f5bbb4fca77de2d3bb4fc6a4b3b15f78b4eed3f17253bef169dda9c44bef169de9adf79544d7de331365917bef169dda7e2ce3298afbc5a7769f8b38b562bef169dda7e2ce2802338e5fbef2a8d6fbc958b46b7de55414776897de2d3bb69c897de553bb5789f94efbc5a7769f919a9df7954eed3f1d72cec57de2d3bb534897de55135f78c84d95c5efbc5a7769f8b929df78b4eed3f17153bef169ddaec44bef2a89afbc6426cae2f7de2d3bb534897de2d3bb52e897de2d3bb500897deda135f7ac5168d6fbc5a81a6b7de2d3d735bef169dea7e2ce3282280580 []
def K_36 : List (List ℕ) := dc 100 0x17de2d3d735bef169ea9adf7a5e4d7de55135f78e04d7de2d3bb4fc59c6507771bef169dda7e2ce3283b38df78b4eed3f1671941d5c72fdf79546b7de4ac5a776897de553bb5789f94efbc5a7769f919a9df78b4eed3f1a02cec57de2d3bb4fc6714efbc5a7769f8b929df78b4eed76225f78b4eed4ea25f78b4eed4d225f78b4eed4ba25f78b4eed40225f7b684d7deb145a35bef16a069adf78b4f5cd6fbc5a77a6b7de97935f79544d7de51935f790c4d7de33935f78c84d7de2e9369217cae2f8d45efd0bdf717b4f1689afbc5626bef0f9dd9ac5a776bd53f225f78b4eed3e225f77769f903a25f77769f8fd96753c77169dda7e294a77de2d27e2ce4e065315f78b4eed3f16715a1d1c6fd0bdf78b4eed3f1671941cdc6fbc5a7769f8b38ca0e4e37de55135f78b4eed3f1671941c5c6fbc5a7769f8b38ca0e0e37de2d3bb4fc59c6506f71bef4d49afbcaa26bef1ac9afbc5a26bef0c1dda7e44beeeed3f1f22ce3283738df78b4eed3f1671941b5c6fbc5a7769f8b38ca0d8e37de2d3bb4fc59c6506b71bef169dda7e2ce3283538df78b4eed3f1671941a5c6fbdbb26bef5ba2d1adf78b5050d6fbc5a79e6b7de55135f78b4eecd6fbc5a73e9f8b3a9df78b49f8b392a1941a1c6fbc5a7769f8b38ca0cee37de2d3bb4fc59c6506571bef169dda7e2ce3283238df79544d7de2d3bb4fc59c6506371bef169dda7e2ce3283138df78b4eed3f167194185c6fbc5a7769f8b38ca0c0e37de55135f78b4eed3f225f77769f8f916719417dc6fbc5a7769f8b38ca0bce37de2d3bb4fc59c6505d71bef169dda7e2e4a77de2d3bb4fc59c6505c71bef169dda7e2ce3282db8df78b4eed3f167194169c6fbc5a7769f8b38ca0b2e38d45efbc5a7769f8b38ca0b0e37de55135f78ca4d7de2d135f7872eed3f16719415dc6fbc5a7769f8b38ca0ace37de2d3bb4fc59c6505571bef169dda7e2ce3282a00580 []
def K_37 : List (List ℕ) := dc 100 0x5f78b4eed3f167194251c6fbc5a7769f8b38ca126e37de2d3bb4fc59c6509271bef169dda7e2ce32848b8df78b4eed3f167194241c6fbcaa26bef169dda7e2ce32847b8df78b4eed3f167194239c6fbc5a7769f8b38ca11ae37de2d3bb4fc59c6508c71bef169ddadc4fca77de2d3bb4fc6a54efbcaa26bef1d89b090bdf78b4eed3f16753bef169dda7e25432845b8df78b4eed3f167194229c6fbc5a7769f8b38ca112e37de2d3bb4fc59c6508871bef169dda7e2ce32843b8df78b4eed3f167194219c6fbc5a7769f8b38ca10ae37de2d3bb4fc59c6508471bef2a89afbc5a7769f8b38ca106e37de55135f78b4eed3f167194209c6fbc5a7769f8b38ca102e37de2d3bb4fc59c6508071bef169dda7e2ce3283fb8df78b4eed3f1671941f9c6fbc5a7769f8b38ca0fae37de553bb5789f8b3b15f78b4eed3f1a953bef169ddb0644bef169dda8044bef169ec1adf79544d7de2d3bb4fc59d4efbc5a7769f8950ca0f8e37de553bb5789f94efbc5a7769f91996762bef2a9dda7e2ce3998afbc5a7769f8b38e462bef169dda7e2ce3398afbc5a776e198329df78b4eed3f17253bef169eb9adf79544d7de2d3bb60c897de2d3bb5f089169ddb065ea897de2d3bb5d8897de2d3bb534897de2d3bb52e897de2d3bb520897de2d3bb500897deda135f7ac5168d6fbcaa26bef169eb9adf78b4f54d6fbc5a7846b7de2d3bd35bef4bc9afbcaa26bef28c9afbc8626bef1c09afbc6426bef1749b490be5717c6a2f8305efd0bdf717b4f1689afbc5626bef0f9dd9adf78b4ee4d62d3bb5ea9f912fbc5a7769f112fbc5a7769cd12fbc5a77699112fbcaa26bef169dda1944beeeed831adf77769f8fd96753bef169dda7e27ca77de2d3bb4fc4ad4efbc5a7d69f8950ca0f6e37de2d3bb4fc897de2d3bb4f859c6507a71bef169dda7e2ce3283cb8df78b4eed3f1671941e1c6fbc5a7769f8b38e462bef169ddaf844bef6d22d27e2ce3283b80580 []
def K_38 : List (List ℕ) := dc 100 0x5f79544d7de44135f717b4f1689afbc567769f8b38ca156e37de2d3bb4fc59c650aa71bef169ddabc44bef169dda9744bef2a89afbc8626bef169dda7e2ce32854b8df7b69168d6fbc5a7769f8b38ca14ee37de2d3bb4fc59c650a671bef169dda7e2ce32852b8df78b4eed3f167194291c6fbc5a7769f8b38ca146e37de2d3bb4fc59c650a271bef169ddabc44bef169dda8044bef2a89afbc8726bef169dd9ac5a776bd53f225f77769f8fd967194285c6fbcaa8b4eed12fbc5a776e195e29df7954eed5e27e53bef169dda7e46659d8afbc5a7769f8c529df78b4eed3f17253bef169ddaec44bef2189afbc5a776af112fbc5a776ab512fbc5a776a6912fbc5a776a5d12fbc5a776a0112fbdb426bef58a2d1adf78b4ff0d6fbc5a7ae6b7de2d3bd35bef4bc9afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8bdfa17bee2f69e2d135f78ac4d7de28935f787ceecd62d3bb5ea9f912fbc5a7769f112fbc5a77697d12fbc5a77683512fbbbb4fc7ecb38ca140e37de2d3bb4fc59c6509f71bef169dda7e314a77de2d3bb578897de2d3bb55a897deda45a35bef169fe1adf79544d7de51935f790c4d7dc5ed3c5a7766b169ddaf54fc59c6509e71bee2f69e2d3bb4fc59c6509d71bef169dda7e2ce3284e38df7b69168d6fbc5a7769f8b38ca136e37de55135f78fe4d82c5efb8bda78b44d7de2b3bb4fc59c6509a71bef169dda7e2ce3284cb8df78b4eed3f167194261c6fbc5a7769f8b38ca12ee37de5545a776897de2d3bb734897de553bb70c9f94efbc5a7769f8d496762bef2a89afbc7d26cb42f7de2d3bb4fc59c65315f78b4eed3f16716ac57de2d3bb4fc59c5009671bef169dda7e2ce3284a80580 []
def K_39 : List (List ℕ) := dc 100 0x2fbc5a7769f8b38ca18ce37de2d3bb4fc59c650c571bef2a89afbca326bef169dda7e44bef169dda7c2ce3286238e8abef168d6fbc5a8566b7de2d427776897de2d3bb70c9f94efbc5a7769f8f929df78b4eed3f1d72cec57de2d3bb4fc59c650c371d442fa5c5f1ddf78b46b7de2d3eb7769f8b3b15f78b4eed3f167194309c6fbcaa26bef29c9b2b8bdf78b4eed3f167194305c7490bdf78b4eed3f167194301c6fbc5a7769f8b38ca17ee37de2d3bb4fc59c650be71bef169dda7e4a659d8afbcaa26bef2989afbc5a7769f8b38ca17ae37de2d3bb4fc59c650bc71bef169dda7e2ce3285db8df79544d7de51935f78b4eed3f1671942e9c6fbc5a776af13f29df78b4eed3f1e353bef169dda7e35259d8afbcaa26c062f7de2d3bb4fc59c650b971bef169dda7e2ce3285c38df78b4eed3f1671942ddc6fbcaa26bef2949afd0bdf78b4eed3f1671942d9c6fbcaa776af13f29df78b4eed3f2332cec57de2d3bb4fc6294efbc5a7769f8b929df78b4eed76225f78b4eed4d225f78b4eed4ba25f78b4eed40225f7b684d7deb145a35bef169fe1adf78b4f5cd6fbc5a77a6b7de97935f79544d7de51935f790c4d7de32135f78ba4da485f2b8be3517bf42f7dc5ed38bd8317a471689afbc5626bef0f9dd9ac5a776bd53f225f78b4eed3e225f77769f8fd9671942d5c6fbc5a7769f8b38ca168e37de2d3bb4fc59c650b371bef169ddb2044bef169ddb0644bef169ddabc44bef2a89afbc5a7769f912fbc5a7767c8b38ca164e37de2d3bb4fc59c650b171bef169dda7e2ce3285838df78b4eed3f1671942bdc6fbc5a7769f8b38ca15ce37de2d3bb5489f8b3b15f78b4eed3f1671942b5c6fbdd226bef6ee2d1adf78b4faddda25f78b4eed8327e2cec57de2d3bb4fc59c650ac71bef169ddabc44bef169dda9a2ce3285580580 []
def K_40 : List (List ℕ) := dc 100 0x5f790c4d7de32135f78ba4da485f2b8be3517c3c2f7e85efb8bda717aab1689afbc5626bef0f9dd9adf78b4d8cd62d3bb5ea9f912fbc5a7769f112fbc5a7769b512fbc5a77688912fbbbb4fc7ecb3a9df78b4eed3f16153bef1693f1672683d58afbc5a7769f912fbc5a7769f0b38f462bef169dda7e2ce3cd8afbc5a7769f8b38f262bef6d22d1adf79544d7de2d3bb4fc59c78b15f78b4eed3f1671e0c57de2d3bb4fc59c77b15f7ac5168d6fbc5a7769f8b38ee62bef169dda7e2ce3b58afbc5a7769f8b38ec62bef2a89afe8bdf717ab9169dda7e2ce3ad8afbc5a7769f8b38ea62bef169dda7e2ce3a58afbc5a7769f8b38e862bef169dda7e2ce39d8afbc5a776c1912fbc5a7ae6b7de55135f78b4eed3f1671ccc57de2d3bb4fc59c72315f78b4eed3f1671c6c57de2d3bb4fc59c71315f78b4eed3f1671c2c57de2d3bb4fc59c70315f79544d7de2d3bb4fc59c6fb15f78b4eed3f1671bcc57de2d3bb4fc59c6eb15f78b4eed3f1671b6c57de2d3bb4fc59c6d315f79544d8d45efbc5a7769f912fbbbb4fc7c8b38d962bef169dda7e2ce35d8afbc5a7769f8b38d662bef169dda7e2ce3558afbc5a7769f8b38d162bef169dda7e2ce3418afbc5a7769f8b38ce62bef169dda7e2ce3318afbc5a7769f8b38cb62bef169dda7e2e4a77de2d3bb5d8897de2d3bb534897de2d3bb52e897de2d3bb500897deda135f7ac5168d6fbc5a7ae6b7de2d3bd35bef4bc9afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8bdfa17bee2f69e2d135f78ac4d7de1f3bb358b4eed7aa7e44bef169dda7c44beeeed3f1fb2ce3286538df79df169dda7e2cec57de55135f79504d7de2d3bb4fc59c650c871bef169dda7e2ce3286380580 []
def K_41 : List (List ℕ) := dc 100 0xbeeeed3f1fa2cea77de2d3eb4fc52895315f78b4eed3f167252c57de2d3bb4fc59c94315f78b4eed3f16724ec57de2d3bb4fc59c93315f78b4eed3f16724ac57de2d3bb4fc59c92315f78b4eed76225f78b4eed72a25f78b4f8cd6fbd2f26bef4549afbcaa26bef169dda7e448b4eed3f2692ce48d8afbc5a7769f8b392262bef169dda7e2ce4858afbc5a7769f8b392062bef169dda7e2ce47d8afbc5a7769f8b391e62bef169dda7e2ce4758afbc5a7769f8b391c62bef4bc9afbc5a7769f8b391b62bef2a89b010bdf717a47169dda7e2ce4698afbc5a7769f8b391962bef2a89afbc5a7769f8b391862bef169dda7e2ce45d8afbc5a7769f8b391662bef169dda7e2ce4558afbc5a7769f8b391462bef169dda7e2ce44d8afbc5a7769f8b391262bef169dda7e2ce4458afbc5a776c5112fbc5a776af112fbc5a8086b7de55135f78b4eed3f225f78b4eecf9167220c57de2d3bb4fc59c87b15f78b4eed3f16721cc57de2d3bb4fc59c86b15f78b4eed5e225f79544d7de2d3bb4fc59c86315f78b4eed3f167216c57de2d3bb4fc59c85315f78b4eed3f167212c57de55135f78b4eed3f167210c57de2d3bb4fc59c83b15f78b4eed83225f78b4f5cd6fbcaa26bef169dda7e44bef169dda692ce4198afbc5a7769f8b390562bef169dda7e2ce4118afbc5a7769f8b390362bef2a89afbc5a7769f8b390262bef169dda7e2ce4058afbc5a7769f8b390062bef169dda7e2ce3fd8afbdbb8b4af112fbc5a776a6912fbdf326bef6ee2d1adf78b5050d6fbcaa26bef169dda7e2cea77de2d27e2ce4a87f315f78b4eed4ba25f78b4eed3f1671fac57de2d3bb4fc59c7e315f78b4eed3f1671f6c57de2d3bb4fc59c7d315f78b4eed3f1671f2c57de2d3bb4fc59c7c315f78b4eed3f1671eec57de2d3bb4fc59c7b315f78b4eed3f17253bef169dda7e2d8a77de2d3bb5d8897de2d3bb534897de2d3bb52e897de2d3bb500897deda135f7ac5168d6fbc5a7ae6b7de2d3bd35bef4bc9afbcaa26bef28ddda7e2ce3d46500580 []
def K_42 : List (List ℕ) := dc 100 0x17de2d3eb7769f94efbc5a776c1912fbc5a776bb112fbc5a7d66b7de2d3d735bef2a89afb8bda78b44d7de2b3bb4fc59ca2b15f7b69168d6fbc5a7769f8b394462bef169dda7e2ce50d8afb8bda78b4eed3f167284c57de2d3bb4fc59ca0b15f78b4eed3f167280c57de2d3bb4fc59c9fb15f78b4eedc927e53bef2a89afbc5a7769f8b393e62bef169dda7e2ce4f58afbc5a7769f8b393c62bef2a89afbc5a7769f8b393b62bef169dda7e2ce4e98afbc5a7769f8b393962bef169dda7e44bef1693f17b2ce4e18afbc5a7769f8b393662bef169dda7e2ce4d58afbc5a7d69f8d4a9df78b4eed3f17253bef169ddaf444d2f7de2d1adf78b4facd6fbcaa26bef169dd9adf78b4ccd3f167268c57de2d3bb4fc59c99b15f78b4eed3f167264c57de2d3bb4fc59c98b15f78b4eed3f167260c57de55135f78b4eed3f16725ec57de55135f78b4eed3f16725cc57de2d3bb4fc59c96b15f78b4eed3f167258c57de2d3bb5da897de2d3eb35bef169de9adf79544d7de2d3bb4fc59c95b15f7a6b169f5a25f7a4b169dda25f78b4eedbca7e53bef169f5a7e496a77de2d3eb4fc6a54efbc5a7769f8b929df78b4facd6fbcaa26bef169ddaec44bef169ddae5448b4eed762e444bef169dda9a44bef169dda9744bef169dda8d44bef169dda8044bef6d09afbd628b46b7de55135f78b4facd6fbc5a7c66b7de2d3d735bef169e21adf78b4ef4d6fbd2f26bef4549afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8be2d17bf42f7dc5ed3c5a26bef1589afbc3e7766b7de2d35335bef2a89afbc5a66c6b169ddaf5358b4eed7227e44bef169dda7c44beeeed3f1fb44beeeed761fa2ce4a86500580 []
def K_43 : List (List ℕ) := dc 100 0xbef169dda7e2ce5618afbc5a7769f8b395762bef169f5bbb4fca77de55135f78b4eed3f1672acc5a485efbc5a7769f8b395562bef169dda7e2ce5518afbc5a7769f8b395362bef169dda7e2ce5498afbc5a7769f8b395162bef2a89afbc5a7769f8b395062bef169dda7e2ce53d8afbc5a7769f8efa9df79544d7de2d3bb4fc59ca7315f79544d7de2d3bb4fc59ca6b15f78b4eed3f167298c57de98135f79544da5c5f1d8bdfa17bef169dda7e448b4eed3f2692ce52d8b1dc5a776c1912fbc5a776bf53f29c5a776bf53f26953bef169dda7e37aa77de2d3bb4fc5c94efbc5a776bb112fbc5a776b9512fbc5a776a6912fbc5a776a5d12fbc5a776a01134bdbb26bef6d09b4bd6e26bef58a2d1adf78b4f5cd6fbc5a7aa6b7de2d3bd35bef54c9b4b8be3b17bef4bc9afbd1526d2e2f8ec5efbcaa26bef28c9a5548e26bef2189afbc7026bef1909afbc5d26d442fa5c5f490be8a17cae2f8ec5f1a8be2f17c3e2f8385f038bdfa17bee2f6d05ed38bce6179a42f23a2d135f78ac4d7de1f3bb358b4eed7e9ac5a776bd4d62d3bb5569f912fbc5a7769f1122d3bb4fc9cd122d3bb4fc9b5122d3bb5f06b169ddabc35b691689a978bcaa178b4eed3f269448b4eed3f24344beeeed3f1fb448b4eed349f22ce5298afbc5a7769f8b394762bef7cc9afbdbb8b46b7de2d414776897de2d3bb5789f94efbc5a7769f8b394662bef6ee2d3eb4fc5146500580 []
def K_44 : List (List ℕ) := dc 100 0x2fbc5a7769f8c729df78b4eed3f18d53bef169ddabc44bef2a89afbc8626bef169dda7e316a77de2d3bb4fc6294efbc5a7769f8c4a9df78b4eed3f18853bef169dda7e30ea77de2d3bb4fc6194efbc5a7769f8c2a9df78b4eed3f18453bef169dda7e306a77de2d3bb4fc6094efbc5a7769f8c0a9df78b4eed3f18053bef169dda7e2fea77de2d3bb4fc5f94efbcaa26bef169dda7e2faa77de2d3bb4fc5f14efbcaa26bef169dda7e2f6a77de2d3bb4fc5e94efbc5a7769f8bca9df78b4eed3f17653bef169dda7e2eaa77de2d3bb4fc5d14efbc5a776a5d12fbcaa26bef169dda7e2e6a77de2d3bb534897de55135f78c84d95c5efbc5a7769f8b929df78b4eed3f17153bef169dda7e2e0a77de2d3bb4fc5bd4efbc5a7769f8b729df78b4eed3f16d53bef169dda7e2d8a77de2d3bb4fc5ad4efbc5a7769f8b529df78b4eed3f16953bef169ddaec44bef169dda9a44bef169dda9744bef169dda8044bef6d09afbd628b46b7de2d3d735bef169de9adf7a5e4d7de55135f79464d7de43135f78c84d7de2e9369217cae2f8d45efd0bdf717b4f1689afbc5626bef0f9dd9ac5a776bd53f225f78b4eed3e225f77769f8fd9672cec57dec5c5a35bef169f5bbb4fca77de55135f78b44d7de1f3bb4fc59cb2b15f78b4eed3f1672c8c57de2d3bb4fc59cb1315f7aaf169dda7e53bef169dda7e2ce5858b5edf79546baf45f598be5fbee4d7de5545a7769f94efbcaa26bef169dda7e2ce57d8afbc5a7d6eed3f29df7a5e4d7de551369717c762f8d45efbc5a7769f912fbc5a7769f1122d3bb4fc9a512fbbbb4fc7c8b395e62bef169dda7e2ce56d8afbc5a7769f8b395a62bef169dda7e2ce5646500580 []
def K_45 : List (List ℕ) := dc 100 0x5f78b4c18d6fbc5a5789f8db29df78b4eed3f1b553bef169ddaec44bef169f59adf79544d7de2d3bb358b4eed7aa7e44beeeed3f1fb368a77de2d3bb4fc6cd4efbc5a7769f8d929df78b4eed3f1b153bef169dda7e360a77de2d3bb5d089a5efbc5a35bef16a159adf79544d7de2d3bb35bef16999a7e35ea77de55135f78b4eed3f1ae53bef169dd9ac5a776bd53f1ad53bef169dda7e358a77de2d3bb4fc6ad4efbc5a7769f8d529df78b4eed7a225f78b4eed76225f78b4eed4d225f78b4eed4ba25f78b4eed40225f7b684d7deb145a35bef169eb9adf78b4ef4d6fbd5126bef4bc9afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8bdfa17bee2f69c5ea6c5a26bef1589afbc3e7766b7de2d36a358b4eed869ac5a776bd53f225f78b4eed3e225f78b4eed10225f77769f902225f77769f8fda25f78b49f8db1a953bef169dda7e350a77de2d3bb4fc69d4efbc5a7769f8d329df78b4eed3f1a553bef169dda7e348a77de2d3bb4fc68d4efbc5a7769f8d129df78b4eed3f1a153bef54c9afbd2f26bef2a89b4b8be3b17bef169dda7e448b4eed3f269340a77de2d3bb4fc67d4efbc5a7769f8cf29df78b4eed3f19d53bef2a89afbca326bef169dda7e338a77de2d3bb4fc66d4efbc5a7769f8cd29df7aa24d7de551369717c762f7de2d1345a860eed3f2245a7769f93499953bef169dda7e330a77de2d3bb4fc6594efbc5a7769f8caa9df78b4eed3f19453bef169ddaec44bef169f59adf79544d7de2d3bb4fc64d4efbc5a7769f8c8a9df78b4eed3f19053bef169dda7e31e59c6500580 []
def K_46 : List (List ℕ) := dc 100 0x2fbc5a7769f8f2a9df78b4eed3f1e453bef2a89afbc5a26bef0f9dda7e3c6a77de2d3bb4fc7894efbc5a7769f8f0a9df78b4eed3f1e053bef2a89afbc5a7769f8efa9df78b4eed3f1de53bef169dda7e3baa77de2d3bb4fc7714efbc5a7769f8eda9df78b4eed3f1da53bef169dda7e3b2a77de2d135f78aceed3f1d853bef169ddaec44bef169ddae844bef169dda9a44bef169dda9744bef169dda8044bef6d09afbd628b46b7de2d40435bef169eb9adf78b4ef4d6fbd2f26bef2a89afbca326bef2189afbc6426bef1749b490be5717c6a2f80c5efd0bdf717b4e2f60c5e91c5a26bef1589afbc3e7766b169ddb0d358b4eed7aa7e44bef169dda7c44beeeed3f1fb3aea77de2e935f78b4eed3f1d653bef169dda7e3aaa77de2d3bb4fc7514efbc6426bef169dda7e3a6a77de2d3bb4fc7494efbc5a7769f8e8a9df79544da5c5f1d8be0717bef1689a2d4307769f9122d3bb4fc9a4e829df78b4eed3f1cf53bef169dda7e39ca77de2d3bb4fc7354efbc5a7769f8e629df78b4eed3f1cb53bef169dda7e394a77de2d3bb4fc7254efbc5a7769f8e429df78b4eed3f1c753bef169dda7e38ca77de43135f78b4eed3f1c553bef2a89afbc5a7769f8e229df78b4eed3f1c353bef2a89afbc5a7769f8e129df79464d7de2d3bb4fc7054efbcaa26bef169dda7e380a77de55135f78b4eed3f1bf53bef169dda7e37ca77de55135f78b4eed3f1bd53bef169dda7e378a77de2d3bb4fc6ed4efbc5a7769f8dd29df78b4eed3f1b953bef169dda7e370a77de2d43035bef169dda7e44bef1693f1e736ea77de2d3bb35bef1699027e36c59c6500580 []
def K_47 : List (List ℕ) := dc 100 0x16eed3935f79c24d7de70135f79bc4d7de69935f79a5168d6fbdbb8aceed12fbce1776e1912fbdbb26bef3849afbcde776ccd12fbc5a776bb112fbc5a776a9112fbc5a776a6912fbc5a776a5d12fbc5a776a4112fbc5a776a0112fbdb426bef58a2d1adf78b4f5cd6fbc5a7846b7de2d3bd35d67a5c9b59e3b26d7a2facc5f490be35bee4d7deb5135f7a5e4d7de7b935f79c04d7de5c935f79544d7de51935f790c4d7de32135f78ba4da485f2b8be3517c3c2f8305efd0bdf717b4f1689afbc5626bef1349afbc3e26bef0e5dd9adf7776ed4d6fbbbb69c6b7ddddb3c35beeeed9d1adf7776cd8d7490bdf7776cccd6fbbbb6606b169ddaf54fc89acefb935f78b4eed3e225f78b4eed39a25f78b4eed37225f78b4eed36a25f7b69168d759df726bef3809afbcaa26d662f97c5f128bdf78b4eecd62d3bb73e6b7ddddb3335d66eed3f26944bef169dda2244beeeed3f1fb3e4a77de2d3bb4fc7c54efbc5a26bef0f9dda7e3e0a77de2d3bb4fc7bd4efbcb926bef2a89afbc5a7766b7ddddb334fc7b94efbc5a7769f8f6a9df78b4eed3f1ec53bef169dda7e3d6a77de2d3bb4fc7a94efbc5a7769f8f4a9df7b684d7deb145a35bef2a89afbc5a7766b169ddaf54fc897dddda7e3f67a14efbd628b46b7de55135f78b4eed3f1e753bef169dda7e3cc59c6500580 []
def K_48 : List (List ℕ) := dc 100 0xbef169dda7e422a77de2d3bb4fc8414efbc5a7769f907a9df78b4eed3f20e53bef7409afbdbb26bef3862d3bb44bef169ddb0644d677dc9afbcaa26bef169dda7e44bef169dda6941aa77de97935f78b4eed3f20c53bef169dda7e416a77de2d3bb4fc8294efbc5a7769f904a9df78b4eed3f20853bef169dd9adf7776e7cd6fbbbb5489f912fbbbb4fc95903a9df78b4eecd6fbbbb6406b7ddddb0635beeeed5e27e408a77de2d3bb4fc8094efbdbb26bef3862d3bb44bef169dda9a44bef169dda9744d677dc9afbcaa26bef169dd9adf7776ccd3f225f78b4eed34a0153bef169dda7e400a77de2d3bb4fc7fd4efbdbb8b4eed12fbdbb776c1912fbbbb60caf113598be9717cbe2f9205f230be3b17c4c2f7defb935f7ba44d7dee8135f7b764d7dec5135f7adc4d7de9a935f79dc4d7de70935f79544d7de2d135f78604d7de13135f78284d7ddf5935f7776eecd6fbbbb73e6b7ddddb8635beeeeda11adf7776cccd6fbbbb6406b7ddddb0635bee2f169dd933bb60cbd4d6fbbbb59c6b7ddddabc35beeeed481adf77769f93f225f77769f934a25f77769f925a25f77769f91aa25f77769f8fd9fb53bef169ddaec44bef169dd9adf7776bb13f1fa53bef169dda7e3eea77de2d3bb4fc7d94efbc5a7769f8faa9df78b4eed3f1f453bef169dda7e3e6a7a5efbdbb8b4897deddc5a7d689acefbdbb35d677de709adf7b764d7de70caa35bef7009afbdbb26bef6d09afbda926bef69e2d3bb3e459c6500580 []
def K_49 : List (List ℕ) := dc 100 0x169e2d135f78ac4d7de26935f787ceecd62d3bb5ea6b169ddad84fc897de2d3bb4f892d4efbc5a77a6b7de2d3bb4fc9294efbc5a7769f924a9df78b4eed3f24853bef169dda7e48ea77de2d3bb4fc9194efbc5a7769f922a9df78b4eed3f24453bef2a89b598be5f17c362f7de2d3bb358b4eedcfa7e486a77de2d3bb4fc9094efbc5a7769f920a9df78b4eed3f24053bef169eb9adf78b4eed3f23d53bef169dda7e478a77de2d3bb4fc8ed4efbc5a7769f91d29df78b4eed3f23953bef2a89afbc5a7769f91c29df78b4eed3f23753bef169dd9adf7776c193f23553bef6ec9afbce18b4eed1359df726bef2a89afbc5a7766b7ddddb334fc897de2d3bb4d28cd4efbc5a7769f91829df78b4eed3f22c53bef169dda7e454a77de55135f78b4eed3f22953bef169dda7e450a77de2d3bb4fc89d4efbc5a776e7d12fbc5a7769f912fbc5a7769591329df7973169dda25f78b4eed3f225f78b4eed25a2553bef169dda7e448a77de2d3bb4fc88d4efbc5a776c1912fbc5a776b1112fbc5a776af112fbcaa26bef169dda7e444a77de2d3bb4fc8854efbd549546b7deaa135f7a6a4d7de5545a776897de55135f78b4eed3f22053bef169dda7e43ca77de55135f78b4eecd6fbbbb60c9f90e29df7b764d7de84135f79c32a8d6fbdbb26bef4209afbce18b4eed12fbcaa26bef169ddabc44d7a2facefb935f79544d7de51935f790c4d7de2d3bb35beeeed9b1adf7776ccd3f225f79544d7de2d3bb4d28654efbc5a7769f90c29df79544d7de2d3bb4fc85d4efbc5a7769f90b29df78b4eed3f21553bef169dda7e428a77de2d3bb4fc84d4efbcaa26bef169dda7e42459c6500580 []
def K_50 : List (List ℕ) := dc 100 0x32d8be5717c6a2f8945f0d8be1417bf42f7dc5ed38bd8317ad42f5705e978bd238b44d7de2b135f787c4d16a051345a80e4d169edbbb358b4eedda9ac5a776eb0d6da45a269542f169ddb9f358b4eedbe9adf78b4da8d62d3bb5ea9f913598bdf78b4eed3e26953bef169dda7e4cea77de2d3bb4fc9994efbc5a7769f932a9df7b764d7de80c5a776897de2d3bb578897de55135f78b4eed3f26453bef169dda7e4c6a77de55135f78b4eed3f26253bef169dda7e4c0a77dee3935f7b764d7de70c5a776897de2d3bb60c897de55135f78b44d7de1f3bb4fc897de2d3bb4d297d4efbc5a7769f92f29df78b4eed3f25d53bef169dda7e4b8a77de2d3bb4fc96d4efbdc026bef6ec9afbce18b4eed12fbcaa26bef169dda7e44bef169dda694b4a77de2d3bb4fc9654efbd628b46b7de2d3bb4fc9614efbc5a7769f92ba9df7b53169dda25f7ad44d7de55135f78b4eed3f25653bef169dda7e4aaa77de2d3bb4fc9514efbcaa26bef169dda7e4a6a77de2d3bb4fc9494efbc5a7769f928a9df78b4eed3f25053bef169dda7e49ea77de2d3bb4fc9394efbc5a7769f926a9df78b4eed3f24c53bef169ddaec44bef169dda9a44bef169dda9744bef169dda8044bef6d09afbd628b46b7de2d3d735bef169de9adf7a5e4d7de55135f794c4d7de51935f790c4d7de3b135f78c84d7de2e9369217cae2f8d45f090bdfa17bef169dda7e49659c6500580 []
def K_51 : List (List ℕ) := dc 100 0xbef3b89afbce126bef3809afbcaa26bef16a2d1adf78b50c0d6fbc5a8286b7de2d3eb35bef169ddbbb44bef169ddbb544bef169ddb9f44bef169ddb8744bef169ddb8644bef169ddb3344bef169ddb0644bef169ddabc44bef169ddab944bef2a89afbc5a7769f912fbc5a7769f13e29df78b4eed3f27a53bef169dda7e4f2a77de2d3bb4fc9e14f280be4cbee4d7dec545a776897de2d3bb4fc9dd4f510be9717c777de2d1adf78b4faddda25f78b4eed3f27553d2f7deddc5a44d5e2f89afb935f7b77169dda25f78b4eed5e225f7b69168d6fbcaa26d662f97c5efbc5a7769f939a9e9217bef169dda7e4e4a77de2d3bb4fc9c54efbc5a7769f93829df78b4eed3f26f53bef169ddabc44bef2a89afbc5a7769f93729df78b4eed83225f78b4eed5e225f7b6d168d6fbcaa26d662f97c5efbc5a7769f936a9e3517bef169dda7e4d8a77de2d3bb4fc9ad4efbc5a7769f93529df78b4eed8a225f78b4eed7c225f78b4eed76225f7b69168d6fbcaa26d662f97c5efbc5a7766b169ddb9f578897de2d3bb55a897de2d3bb534897de2d3bb52e897de2d3bb500897deda4aa35d662f97c5efbdb426b6969c9afbd628b46b7de2d3fc35bef169eb9adf78b4f54d6fbc5a77a6bace9a935f7a5e4daf45f598be5f17bef2a89afbca326bef2189afbc7026bef1909afbc5d26d7a2facc5f490be7317cbf169dda7e4d259c6500580 []
def K_52 : List (List ℕ) := dc 100 0x5f78b4eed5b225f78b4eed5aa25f78b4eed5a225f7b69168d6fbcaa26bef169ddab344bef169ddab244bef169ddab144bef169ddab044bef169ddaaf44bef169ddaae44bef2a89afbca326bef169ddaad44bef169ddaac44bef2a89b598be5f17bef169dd9ac5a776e7d55a25f78b4eed55225f78b4eed54a25f78b4eed54225f78b4eed53a25f78b4eed53225f78b4eed52a25f79544d7de2d3bb548897de2d3bb546897de2d3bb544897de2d3bb542897de2d3bb53c897de2d3bb53a897de2d3bb538897de55135f78c84d95c5efbc5a776a6912fbc5a776a6112fbcaa26bef169dda9744bef169dda9544bef169dda9444bef169dda9344bef169dda9244bef2a89afbc5a776a4512fbcaa26c6a2f7de2d3bb520897de2d3bb51a897de2d3bb518897de2d3bb516897de2d3bb514897de2d3bb512897de2d3bd35bef2a89afbc5d26bf42f7de2d3bb500897deda135f7ac5168d6fbc5a7ae6b7de2d3bd35bef4bc9afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8bdfa17bee2f69e2d135f78ac4d7de1f3bb358b4eed7aa7e4fca7acefbd3535d7a2facefbcaa35d67a5c9b59e3b26d802faf45f5c8beb617d662fa5c5f2f8be3b17c4c2f8945efbdf726bef6ec9afbd8a26bef5b89afbd3526bef43a2d3bb4f859c6500580 []
def K_53 : List (List ℕ) := dc 100 0x16285eb70bd35179dc2f3845e550bc5a8b44d16a181345a8284d169f59345a776eecd62d3bb73e6b169ddb86358b4eeda31ac5a776d08d62d3bb6666b169ddb20358b4eed8d9acaa178b4eed831ac5a776bf4d62d3bb5f06b169ddaf55ea897de2d3bb5e8897de2d3bb5de897de2d3bb5da897de2d3eb35bef2a89afbc5a776bb112fbc5a776ba512fbc5a776ba112fbc5a776b9512fbc5a7766b169ddaec5c8897de2d3bb5c6897de2d3bb5c4897de2d3bb5c2897de2d3bb5c0897de2d3bb5be897de2d3bb5bc897de2d3bb5ba897de55135f78b4eed6e225f78b4eed6da25f78b4eed6d225f78b4eed6ca25f78b4eecd62d3bb5b8b6112fbc5a776b5d12fbc5a776b5512fbcaa26bef169ddad344bef169ddad044bef169ddacf44d677dc9afbcaa26bef169ddace44bef169ddacb44bef169ddaca44bef169ddac944bef169ddac844bef169ddac744bef169ddac644bef169ddac544bef2a89afbc5a776b1112fbc5a776b0d12fbc5a776b0912fbc5a776b0512fbc5a776b0112fbc5a776afd12fbc5a776af912fbc5a776af512fbdb426bef58a2d1adf78b4f60d6fbc5a7ae6b7de2d3bd35bef4bc9afbcaa26bef28c9afbc8626bef1909afbc5d26d242f95c5f1a8bdfa17bee2f7ac5ed3c5a26bef1589afbc3e7766b169ddb0d358b4eed7aabc44bef169ddabb44bef169ddaba44bef169ddab944bef169ddab844bef169ddab74fc59c6500580 []
def K_54 : List (List ℕ) := dc 100 0xbef169ddb2744bef169ddb2644bef169ddb2544bef169ddb2444bef169ddb2344bef58a2d1adf79544da485efbc5a776c8912fbc5a776c8512fbcaa26bef169ddb2044bef169ddb1f44bef169ddb1e44bef169ddb1d44bef169ddb1c44bef169ddb1b44bef169ddb1a44bef169ddb1944bef169ddb1844bef169ddb1744bef169ddb1644bef169ddb1544bef2a89afbc5a776c5112fbc5a776c4d12fbcaa26d242f7de2d3bb624897de55135f78b4eed88a25f78b4eed88225f78b4eed87a25f78b4eed87225f78b4eecd62d3bb6666b169ddb20358b4eed8a1ac5a776c4986a25f78b4eed86225f78b4eed85225f78b4eed84a25f78b4eed84225f7b684d7deb145a35bef169eb9adf78b4ef4d6fbd2f26bef2a89afbca326bef21c9afbc8626bef1f09afbc6426bef1749b490be6517cae2f8d45efd0bdf717b842f69e2d135f78ac4d7de1f135f7878eecd62d3bb61ac1912fbc5a776c1512fbc5a776c1112fbc5a776c0d12fbc5a776c0912fbc5a776c0512fbc5a776c0112fbc5a776bf912fbdb48b46b7de55136b317cbe2f7de2d3bb5fa897de2d3bb5f6897de55135f78b4eed7d225f78b4eed7ca25f7a5e4d7de55135f78b4eed7c225f78b4eed7ba25f79544dacc5f4b8be5f17c902f8ec5f130bdf717ba42f7405ee68bdca17b77169ddaf54fc59c6500580 []
def K_55 : List (List ℕ) := dc 100 0xbef169ddb5144bef169ddb5044bef169ddb4f44bef2a89b490bdf78b4eeda7225f78b4eeda6a25f78b4eeda6225f78b4eeda5a25f78b4eeda5225f78b4eeda4a25f78b4eeda4225f78b4eeda3a25f78b4eeda3225f78b4eeda2a25f79544d7de2d3bb688897de2d3bb686897de55135f78f84d9945efbc5a776d0912fbc5a776d0512fbc5a776d0112fbc5a776cfd12fbc5a776cf912fbc5a776cf512fbcaa26bef169ddb3c44bef2a89afbc5a776ced12fbd3526bef2a89b4f0bdf78b44d7de183bb674897de2d3d735bef169ddb3944bef169ddb3844bef169ddb3744bef7709afbdbb26bef5ba551adf7bb84d7dedd935f7add168d6fbcaa26bef16a0a1ae9617bef2a89afbc6426d2c2f7de2d3bb35bef2a89afbc5a73ecd912fbc5a776cd512fbc5a776cd112fbdb426bef58a2d1adf78b4f5cd6fbc5a7886b7de2d3bd35bef4f89afbd2f26d242f7de55135f79464d7de43135f78c84d7de2e9369217cae2f9545f1a8be2d17c3c2f7e85efb8bda78b44d7de2b135f787c4d7de1c935f786ceecd6fbc5a7586b7de2d363666897de2d3bb664897de2d3bb662897de9f135f79544da205efbc5a776cc112fbc5a776cbd12fbc5a776cb912fbc5a776cb512fbc5a776cb112fbc5a776cad12fbc5a776ca912fbc5a776ca512fbc5a26bef0f9ddb284fc59c6500580 []
def K_56 : List (List ℕ) := dc 100 0x17de2d3d735bef169de9adf7a784d7de97935f79544d7de51935f790c4d7de3e935f78c84d7de2e9369217d102f9685f2b8be3517bf42f7dc5ed3c5a26bef1589afbc3e776e1912fbc5a776e1512fbc5a776e1112fbc5a776e0d12fbc5a776e0912fbc5a776e0512fbc5a776e0112fbc5a776dfd12fbc5a776df912fbd3c26bef2a89b450bdf78b4eedbea25f78b4eedbe225f78b4eedbda25f79544d7de2d3bb6f4897de551369217bef169ddb7944bef169ddb7844bef169ddb7744bef169ddb7644bef169ddb7544bef169ddb7444bef169ddb7344bef169ddb7244bef169ddb7144bef169ddb7044bef169ddb6f44bef169ddb6e44bef2a89afbc5a776db512fbc5a776db112fbc5a776dad12fbd549546b7deaa135f7a6a4d7de5545a35bef2a89afbc5a7766b7de2d38e6d4897de9f45a35bef169dd9adf78b4e19b4a25f78b4facd6fbcaa26bef169ddb6744bef4bc9afbc5a776d9912fbc5a776d9512fbc5a776d91134bdf78b46b7de2d3f635bef169f59adf79544d7de2d3bb6c6897de2d3bb6c4897de2d3bb6c2897de2d3bb6c0897de2d3bb6be897de2d3bb6bc897de2d3bb6ba897de2d3bb6b8897de2d3bb6b6897de2d3bb6b4897de2d3bb6b2897de55135f78b4eedac225f78b4eedaba25f79544d7de2d3bb6ac897de2d3bb6aa897de2d3bb6a8897def0135f7b77168d6fbc5a8286b7de551367117bef169ddb5344bef169ddb524fc59c6500580 []
def K_57 : List (List ℕ) := dc 100 0x17de2b135f787ceeddda25f7bcf168d6fbc5a776ee5135edf79546baf45f598be5fbee4d7de5545a35bef2a89afbc5a776ee112fbc5a776edd12fbc5a776ed912fbc5a7d66b7de551369217bef169ddbb544bef169ddbb344bef169ddbb244bef169ddbb144bef169ddbb044bef169ddbaf44bef169ddbae44bef169ddbad44d2f97c9b4bdf78b46b7de551365717bef169ddbac44bef169ddbab44bef169ddbaa44bef6462d1adf78b4facd6fbcaa26bef1689afbc3e776ea512fbc5a776ea112fbc5a776e9d12fbc5a7d66b7de55135f78b4eedd32263517bef169ddba544bef2a89afbc5a776e9112fbc5a776e8d12fbc5a776e8912fbc5a776e8512fbc5a776e8112fbdb426bef58a2d1adf78b4f8cd6fbc5a7ae6b7de2d3bd35bef4bc9afbd1526bef2a89afbca326bef2189afbc6426bef1749b490be8a17cae2f8d45efd0bdf717b4e2f34a2d135f78ac4d7de1f3bb73e897de2d3bb73c897de2d3bb73a897de2d3bb738897de2d3bb736897de55135f78b4eedcd225f78b4eedcca25f78b4eedcc225f78b4eedcba25f78b4eedcb225f78b4eedcaa25f78b4eedc9a25f79544d7de2d3bb724897de2d3bb722897de2d3bb720897de2d3bb71e897deda45a35bef2a89afbc5a776e3912fbc5a776e3512fbc5a776e3112fbc5a776e2d12fbc5a776e2912fbc5a776e2512fbc5a776e2112fbc5a776e1d12fbdb426bef58a2d3864fc59c6500580 []
def K_58 : List (List ℕ) := dc 100 0x5f78b4fd8d6fbc5a7ea6b7de2d3f435bef169f99adf78b4fc8d6fbc5a7e26b7de2d3f035bef2a89afbc5a7de6b7de2d3ee35bef169f69adf78b4fb0d6fbd2f26bef2a89afbca326bef2189afbc6626bef1909afbc5d26d3c2fa485f2c8be5717c6a2f7e85efb8bdc217b4f1689afbc5626bef1409afbc3e7d66b7de2d3ea35bef169f49adf78b4fa0d6fbc5a7ce6b7de2d3e635bef169f29adf78b4f90d6fbd2f26bef2a89afbc5a7c66b7de2d3e235bef169f09adf78b4f80d6fbc5a7be6b7de2d3de35bef2a89afbc5a7ba6b7de2d3dc35bef2a89b510be9717c762f7de2d3db35bef169ec9adf78b4f60d6fbcaa26bef169eb9adf78b4f54d6fbc5a7a86b7de2d3d335bef169e91adf78b4f44d6fbcaa26bef169e79adf78b4f38d6fbc5a79a6b7de2d3cc35bef169e59adf78b4f28d6fbc5a7926b7de55135f78b4f20d6fbc5a78e6b7de2d3c635bef2a89afbc5a78a6b7de551363517bef169e21adf78b4f08d6fbc5a7826b7de2d3c035bef169df9adf79544d7de2e935fa17bef169de9adf7a5e4d7de55135f79464d7de43135f78c84d7de2e9369217cae2f8d45efd0bdf717b4f169ddbbb4fc59c6500580 []
def K_59 : List (List ℕ) := dc 100 0x359df726bef2a89afbc5a86c6b7de2d43535bef16a1a1adf78b50ccd6fbc5a8646b7de2d43135bef4bc9afbcb926bef2a89afbca326bef2189afbc6426bef1749b490be5717c6a2f7e85efb8bda78b44d7de2b135f787d0c0d6fbc5a85e6b7de2d42e35bef16a169adf78b50b0d6fbcaa26bef16a159adf78b50a8d6fbc5a8526b7de2d42835bef2a89afbc5a84e6b7de2d42635bef16a129adf78b5090d6fbc5a8466b7de55135f78b5088d6fbc5a8426b7de2d42035bef16a0f9adf78b5078d6fbc5a83a6b7de2d41c35bef16a0d9adf78b5068d6fbc5a8326b7de2d41835bef16a0b9adf78b5058d6fbc5a82a6b7de97935f79544d7de51935f790c4d7de32135f78ba4da485f2b8be3517bf42f7dc5ef58bda78b44d7de2b135f787d050d6fbc5a8266b7de2d41235bef16a089adf78b5040d6fbc5a81e6b7de2d40e35bef2a89afbca326bef16a069adf78b5030d6fbc5a8166b7de55135f78b5028d6fbc5a8126b7de2d40835bef2a89afbc5a80e6b7de2d40635bef16a021adf78b500cd6fbc5a7fe6b7de55135f790c4d7de2d3fe35bef169fe1adf78b4fecd6fbc5a7f46b7de55135f78b4fe4d6fbc5a7f06b7de2d3f735bef2a9fb3bb4fc59c6500580 []
def K_60 : List (List ℕ) := dc 100 0x2fd0bdf717b4f16a2d1aeb317d5e2fab45f4b8be5f17c762f8985efbdf726bef7cc9afbdd226bef7009afbdbb26bee2f6eed3935f7b144d7deb7135f7ad24d7de9a935f79dc4d7de70935f79bc4d7de55135f79424d7dc5ed3c5a26bef15a2b1adf78b5154d6fbc5a8a86b7de2d45335bef6809afbd9126bef6289afbc5a8a26ba885f4b8be3bbee4d7de2d45035d67a5c9b59df726bef2a89b490bdf78b5134d6fbc5a8966b7de2d44a35bef16a249adf78b5120d6fbc5a88e6bacefb935f79ee4d7de55135f78b5118d6fbc5a88a6b7de55135f78b5110d6fbc5a8866b95c5efbc5a8846b94efb935f7b8e4d7dec5135f78b5104d7620beb317d2e2f97c5f280be4c17c962f8ec5f130bdf7bee4d7dee3935f7b764d7deca935f7b224d7dec5935f7b144d7dec1935f7adc4d7deb3135f7a6a4d7de94935f79dc4d7de70935f79ae4d7de55135f78b44d7de1f43e35c902f8ec5f135f726bef16a1e1adf79544d8d45efbc5a8726b7de2d43835bef16a1bbbb4fc59c6500580 []
def K_61 : List (List ℕ) := dc 100 0x5f79a64dacc5f2f8bdf79a44d7de68935f79a04d7de67935f799c4d7de66935f79984d7de65935f79944d7de64935f79904d7de63935f798c4d7de62935f79884d7de61935f79844d7de60935f79804d7de5f935f797c4d7de5e935f79784d7de5d935f79744d7de5c935f79704d7de5b935f796c4d7de5a935f79644d7de57135f795a4d7de561369617d242f95c5f1b0be3517bf42f7dc5ed38bd4d9544d7de54135f794e4d7de53135f794a4d7de51935f79424d7de4f135f79384d7de4d135f79304d7de4b935f792c4d7de4a935f79204d7de47936bd17d662f97c5efbc8e26bef2349afbc8c26bef2209afbc8726bef2189afbc8526bef2089afbc8126bef1fc9afbc7d26bef1f09afbc7726bef1d89afbc7326bef1c89afbc7026bef1bc9afbc6e26bef1ac9afbc6a26bef1a49afbc6726bef1989afbc6526cae2f7de32135f78c64d7de31135f78c24d7de30135fa17bef1749b490be5717c6b16a2d3bb4fc59c6500580 []
def K_62 : List (List ℕ) := dc 100 0xbef4ac9afbd2a26bef4a49afbd2826bef4989afbd2526bef4909b4b8be3b17bef48c9afbd2226bef4809afbd1e26bef4749afbd1b26bef4689afbd1826bef45c9afbd1526bef4509afbd1326bef4489afbd1126bef4409afbd0f26bef4389afbd0d26bef4309afbd0b26bef4289afbd0926bef4209afbd0726bef4189afbd0526bef4109afbd0326bef4089afbd0126bef4009afbcff26bef3f89afbcfd26bef3f09afbcfb26bef3e89afbcf926bef3e09afbcf726bef3d89afbcf526bef3d09afbcf326bef3c89afbcf126bef3c09afbcef26d242f9c45f2b8be3517bf42f7dc5ed3cee26bef3b49afbcec26bef3ac9afbcea26bef3a49afbce826bef39c9b598be7317cbe2f7de73135f79ca4d7de72135f79c64d7de711369217cae2f8d45efd0bdf717b842f69e70935f79c04d7de6f9369217bef3789afbcdd26bef3709afbcdb26bef3689afbcd926bef3609afbcd726bef3589afbcd526bef3522d3bb4fc59c6500580 []
def K_63 : List (List ℕ) := dc 100 0xb4f6289afbd8926bef6209afbd8726bef6189afbd8526bef6109b4b8be4c17c762f7dec1935f7b044d7dec0935f7b004d7debf935f7afc4d7debe935f7af84d7debd935f7af44d7debc135f7aee4d7debb135f7ae64d7deb9135f7ae04d7deb79369217cae2f8d45efe8bdfa17bee2f69eb7135f7ada4d7deb6135f7ad64d7deb5135f7ad24d7deb4135f7ace4d7deb3135f7aca4d7deb1135f7ac24d7deb0135f7abe4d7deaf135f7aba4d7deae135f7ab64d7dead135f7ab24d7deac1361f17bef55c9afbd5626bee2f55eaa935f7aa84d7dea9935f7aa44d7dea8935f7aa04d7dea7935f7a9c4d7dc5eaa54d26bef5309afbd4b26bef5209afbd4526bef5089afbd4126bef4fc9afbd3e26bef4f09afbd3b26bef4e89afbd3926bef4e09afbd3726d242f95c5f1a8be0217bf42f7dc5ee10bda717a9b4d49afbd3426bef4cc9afbd3226bef4c09b4b8be3b17bef4bc9afbd2d26bef4b22d3bb4fc59c6500580 []
def K_64 : List (List ℕ) := dc 100 0x5f7bac4d7deea935f7ba84d7dee9935f7ba44d7dee8935f7ba04d7dee7935f7b9c4d7dee6935f7b984d7dee5935f7b944d7dee4135f7b8e4d7dee3135f7b8a4d7dee2135f7b864d7dc5ee90bdd017b8f7089afbdc126bef7009afbdbf26bef6f89afbdbd26bef6f09b490be5717c6a2f82c5efd0bdf717bd62f70add935f7b744d7dedc935f7b704d7dedb935f7b6c4dacc5f2f8bdf7b684d7ded8935f7b604d7ded7135f7b5a4d7ded5935f7b524dacc5f578be9717cbe2f8ec5f130bdf717be62f7b45ee90bdc417b802f6f45edd8bdb417b522f69ed3935f7b4c4d7ded2135f7b464d7ded0935f7b404d7decf935f7b3c4d7dece935f7b384d7decd935f7b344d7decc935f7b304d7decb935f7b2c4d7deca935f7b284d7dec9935f7b244d7dec8935f7b204d7dec7935f7b1c4d7dec6935f7b184d7dec59369217cae2f8d45efd0bdf717b8562a2d3bb4fc59c6500580 []
def K_65 : List (List ℕ) := dc 100 0x3288be5017c9e2f9385f268be4c17c962f9285f240be4717c8c2f9145f220be4217c802f8f85f1e8be3c17c762f8e85f1c8be3817c6c2f8d45f1a0be3217c602f8bc5f168be2c17c562f8a45f140be2717c4c2f8945f120be2317c442f8845f0f8be1e17c382f86c5f0d0be1917c302f85c5f0b0be1517c282f84c5f090be0f17c1c2f8305f058be0717c0c2f8145f018be0217c002f7fc5eff0bdfd17bf42f7defb935f7bec4d7defa135f7be64d7def9135f7be24d7def8135f7bde4d7def7135f7bda4d7def6135f717be77ac9afbdea26bef7a49afbde826bef79c9afbde626bef7949afbde426bef78c9afbde226bef7849afbde026bef77c9afbdde26bef7749afbddc26bef76c9afbdda26bef7649afbdd826bef75e2d3bb4fc59c6500580 []
def K_66 : List (List ℕ) := dc 100 0xc762f89c5f130bdfabf44db105f618bec217d822fb005f5f8bebe17d7a2faf05f5d8beba17d722fae05f5b8beb617d6a2fad05f598beb217d622fac05f578beae17d5a2fab05f558beaa17d522faa05f538bea617d4a2fa905f518bea217d422fa7c5f4f0be9d17d362fa645f4c0be9717d2c2fa545f4a0be9217d222fa405f478be8e17d1a2fa2c5f450be8817d0e2fa145f420be8317d042fa045f400be7d17cf42f9e45f3c0be7717cec2f9d45f3a0be7317ce42f9c45f378be6e17cda2f9b05f358be6a17cd22f9945f310be6117cc02f97c5f2f0be5d17cb82f96c5f2d0be5917cae2f9545f2a0be5317ca57de2d3bb4fc59c6500580 []
def K_67 : List (List ℕ) := dc 100 0x31d8be2617bef7dc9afbdbb26bef6289afbd6e26bef4dc9afbd3526bef3b89afbce326bef3849afbcaa26bef192321ae97bef180d7608beb417d662fa5c5f2f8be3b17c4c2f7e85efbdf726bef6ec9afbd8a26bef5bc9afbd6e26bef4d49afbcee26bef3889afbce126bef2a89afbc5d8ba6bacf51136bd17d67a5c9b598beae17d4c2fa7c5f4b8be92d244dacf4513697ce64da885f4b8be9217d1597c9b4be5b26d762facc5f4b8be8017cdc2f97c5f2be5726caf94c9b2f8be5bca04d97f26136bd17d662fa485f398be5f17cb62f95f1d936b317d422fa5c5f420be7617cbe2f91c5f1d8be35c6a4dacc5f2fe2f26d242fa285f2b8be35c4c4da5c5f1de2526d662f97f0f9369717c7786c9b4b8be3bc284dacc5f2fe0e26d662f97f03936c117d682facc5f4c0be9717cbf7ea2d3bb4fc59c6500580 []
def K_68 : List (List ℕ) := dc 100 0x17dea5935f7a904d7de9f135f7a6a4d7de97935f7a4a4d7de91935f7a2e4d7de87135f7a104d7de83135f7a024d7de7e935f79f84d7de7d135f79f04d7de7b935f79de4d7de77135f79cc4d7de72935f79c24d7de70135f79be4d7de6f135f79a64d7de69135f79884d7de60135f79744d7de5c935f79644d7de56135f79552a8d6fbcee9506ba5efbca735c777de529aeb317d2e2f97c5f1d8be2617bef7dc9afbddb26bef6ec9afbd9926bef6289afbd6e26bef5489afbd3526bef4149afbcee26bef3849afbcaa26bef28e519adf7b77284d6fbcaa9386b7de5549735bef2aa4a9adf7955240d6fbcaa91e6baf45f598be5f17bef2a89afbca391c6b7deddc8835d662fa5c5f2f8be3b17c4c2f8505efbdf726bef6ec9afbda426bef6809afbd8a26bef5b89afbd4526bef4d49afbcee26bef3849afbcaa26bef21a431adf7b764d7de5548535bef21a409adf7b771fcd759df726bef2aa391aeb3bee4d7de5546b35c777de329aebb17d662fa5c5f2f8be5717ca77de323bb4fc59c6500580 []
def K_69 : List (List ℕ) := dc 100 0x5f7adc4d7dea9935f7a6a4d7de97d2f35bef4be919aeb3bef45cd6fbd2f9f46b7de9acf735bef4be771adf7a7c4d7de97ce135bef4d6701adf7adc4d7de9acb935d7a2facf4b93697cbe4daf45f598be5fc764db105f618bec117d802fafc5f5e8beb917d6c2facc5f578bea817d442fa5c5f4b0be9217d142fa145f3b0be7517ce62f9bc5f2f8be5b17cae2f94c5f280be4c17c902f8ec5f1b0be3517c5e2f8985f128be1f17c362f8505f070be0717bfe2f7e85efbdf726bef7d89afbdf426bef7cc9afbde726bef7809afbddc26bef7689afbdd626bef7509afbdd226bef7409afbdc726bef7009afbdbb26bef6d09afbda926bee2f6eed3935f7b464d7ded0135f7b324d7deca935f7b224d7dec5935f7b144d7dec1935f7b044d7deb7135f7ad44d7deb4935f7ac44d7deae135f7aae4d7deaa135f7aa64d7dea7135f717aa9536553bb4fc59c6500580 []
def K_70 : List (List ℕ) := dc 100 0x17deb745a856897deda135f7b224d7deb145a828897dedd935f7b324d7deb745a81a89a5efb935f7b41169ff225f7b77169fb225f7b772a8d6fbdf326bef7809afbdbb26bef6d09addda726bef5a49afbd628b46b7deddc5635bef2a89afbc5a8286b7de2d40d35bef169ff3eb44bef6ec9afbd6e8b46b7de2d4147c689acc5f4e8be9717cbe2f8ec5f130be0e17bef7dc9afbde726bef6ec9afbd8a26bef5dc9afbd6e26bef4d49afbcee26bef3849afbcaa26bef1c89afbc5a8b46b7de2d43035bef16a0d1adf78b5050d6fbc5a7d66b7de2d3d77ae897de2d3d77a689a5efbc5a79e89a5efbc5a35bef169f5bc844d2f7dc9afbdbb8b46b7de2d41478889b045f598be9817d2e2f97c5f1d8be2617bf42f7defb935f7b784d7dedd935f7b144d7deb7935f7adc4d7de9a935f79dc4d7de70935f79544d7de2e935f78b5168d6fbc5a8606b7de2d41435bef169f59adf78b4ef5dea26bd17d677deaa1aeb3bef4f8d759e9726d678ec9b5e8beb3bee4d7deb553535cbf7de981aeb317d2e2f97c5f1d8be2617bef7dc9afbdce26bef6ec9afbd8a26bef60697bbb4fc59c6500580 []
def K_71 : List (List ℕ) := dc 100 0x3135f726bef6ee2d3bb44bef169ddabc520a77de2d3bb666a354f59df78b4eed44a9ec117d662fa5c5f2f8be3b17c4e2f8985efd0bdf7bee4d7dede135f7b764d7dec5135f7adc4d7de9a935f79dc4d7de71135f79c24d7de55135f78ba4d7de2d45a35bef16a181adf78b5050d6fbc5a7d66b7de2d3bd35bef169ddbbb44bef169ddb9f44bef169ddb8644bef169ddb8544bef169ddb3344bef169ddb0644bef169ddabc44bef169dda80500a7a5efbdbb35d2f7deb74aa44d2f7dee01aeb3d2e4da5f2f936a217d2f7dedd9ae3bbef6d8d7598be9717cbe2f8ec5f130bdf7bee4d7def8135f7b964d7dee0135f7b764d7deda5b435d2f6ec9afb8bdbbb6969cd6fbdb4b146bacf4b93697cbe4da5efb935f7b695b8d74bdf7ad26bacc5f4b8be5f17c762f8985efbdf726bef75c9afbdbb26bef6289afbd7e26bef5b89afbd62ac46b7deb155c35bef6d09afbd62a6a6b7deb152535bef6d09afbd629dc6b7deda135f7ac5384d6fbdb49c06b7deb14d335bef6d2691adf7b684d7deb14aa35bef58a4a9adf7b684d7deb145a8b489a5efbdbb8ac897deda135f7ac516a26a25f7ac52a8d6fbdb426bef58a2d43044bef6ee2d42b4fc59c6500580 []
def K_72 : List (List ℕ) := dc 100 0x2fbc5a776e7d72a9df78b4eed762e453bef6ee2d3bb59ca77deddc5a776b114f4bdf7b7716912fbdbb8b4fad12fbdbb26bef386551adf7ba44d7dee8135f7b8e4d7dee0135f7b764d7deda135f7b524d7dc5eddda726bef3849afbce026bef3789afbcd326bef3489afbc868b46b7deddc5635bef169ff3bb44bef2a89afbc5a776c1912fbc5a776bf512fbc5a776be112fbc5a7766b169ddb065ea897de2d3bb5d8af14efbdbb26bef3862d3bb44bef169ddb0655aa789afbc5a776897de2d3bb578a914efbc5a7d6eed4e29eb317d2e2f9b85f2f8be5717ca62f8ec5f130bdf7bee4d7dedd935f7b144d7deb7135f7a6a4d7de77135f79c64d7de70935f79544d7de32135f78b5168d6fbc5a8606b7de2d41435bef169f59adf78b4eeddda25f78b4eedcfa25f78b4eedc3225f78b4eedbfa25f78b4eed99a25f78b4eed84a25f78b4eed83225f78b4eed5e225f78b4eed4d29a53bef4d62d3bb530a7acc5f4b8be6c17cbe2f96c5f280be3b17c4c2f7defb935f7b764d7dec5135f7adc4d7de9a935f79dc4d7de70935f79544d7de2d45a35bef16a181adf78b5050d6fbc5a7d66b7de2d3c835bef169ddbbb44bef169ddb9f44bef169ddb8644bef169ddb8044bef169ddb3344bef169ddb0844bef169ddb0644bef169ddabc44bef169dda9752e59c6500580 []
def K_73 : List (List ℕ) := dc 100 0x2fbc5a7d6eed12fbc5a776c193f19c62c777dc9afbda08b46b7de2d3eb7769f8c5b15f78b4eed3f269314c58eefbc5a7769f8bdb165017c777de2d1adf78b4faddda7e2e6c5acc5f4b8be8017cbe2f95c5f298be3b17c4c2f7defb935f7b764d7dec5135f7adc4d7de9b935f7a6a4d7de77135f79d24d7de70935f79544d7de32135f78b5168d6fbc5a8606b7de2d41435bef169f59adf78b4eeddda25f78b4eedcfa25f78b4eedc3225f78b4eed99a25f78b4eed84a25f78b4eed83225f78b4eed5e225f78b4eed4d225f78b4eed3f27e53bef169dda7e4d2a77de2d3bb4fc92d4efbc5a7769f8f929df78b4eed3f1d753bef169dda7e352a77de2d3bb4fc5c8b9315f78b4eed99a7e2e2c57de2d3bb6669f94efbc5a7769f8f916c62bef6ee2d3bb640a77dedd935f79c3169ddb1453d2f7deddc5a44bef6ee2d3eb44bef6ee551adf7be64d7dedd935f7b524d6eed3935f7a024d7de6f135f79a7168d6fbdbb8ac6b7de2d3d7776c194efbdbb26bef3862d3bb5f0a76ee2d3bb60cbd54efbc5a828eed76a9eb317d2e2f97c5f228be3b17c5e2f8985efbdf726bef6fc9afbdbb26bef6289afbd6e26bef4d49afbd1726bef4389afbcee26bef3849afbcaa26bef16a2d1adf78b50c0d6fbc5a8286b7de2d3eb35bef169ddbbb44bef169ddb9f44bef169ddb8644bef169ddb4744bef169ddb3344bef169ddb0c44bef169ddb0644bef169ddaec5d859c6500580 []
def K_74 : List (List ℕ) := dc 100 0x17de553bb5789f94efbc5a7769f919a0162bef2a9ddabc4fca77dedd935f79c3169dda26b3bee4d7de55135f78b4eecd6fbbbb6669f912fbc5a7769a519a9df78b4eed3f22c3e4c57de2d3bb4fc8cd4efbc5a7769f9161e862bef2562d3bb4fc79d8afbcaa8b4eed3f1e362bef2a9ddabc4fca77de2d3bb4fc8cd4efbcaa7769f8f19d762bef2a9ddabc4fca77de553bb4fc78ce03165fbef2a8d6fbcef26bef2562d1adf7955050d6fbc5a814eed12fbc5a776d3912fbcaa776af112fbc5a776acd3f29df78b4eed3f23353bef2a9dda7e3ae6a58afbcfa26bef2aa2d1adf78b5051dda25f78b4eed5e27e340c597efb935f7a1c4d7de5545a7769f8c9b15f78b4eedcfa7e322c57de553bb5789f94efbc5a7769f9199672cee37de553bb5789f94efbc5a7769f919a9df7954eed3f1a053bef169dda7e32259ca538df7954eed5e27e53bef169dda7e466a77de553bb4fc64d4efbc5a7769f8c8967254e37de2d3bb4fc644b392371bef55c9afbcaa8b4eed3f167230e37de553bb5789f8b38fe71bef2a9ddabc4fca77de2d3bb4fc8ccb3b15f7954eed3f1672303d5c72fdf726bef79c9afbcaa8b4eed12fbc5a776e193f1671cce37de2d3bb4fc9a4b3b15f78b4eed3f167294391c72fdf78b4eed3f1671bee39d85f2fdf78b46b7de2d414776897de2d3bb5789f94efbc5a7769f8eb9671b2e37de2d3bb6669f8b3b15f78b4eed3f16725435dc6fbc5a776ccd3f29df78b4eed3f1f22cec57de2d3bb4fc59c7a8d171bef169dda7e3e459c6738df7a4b169dda25f78b4eedc9225f78b4eedbcb0653bef4d62d3bb5faa77de2d3eb776b714f1ddf78b46b7de2d3eb776b394efbc5a860eed6527e62bef169ddaca4fc9a58afbc5a776b293f1f262bef169ddaca4fc7a18afbd258b4eed3f1e762bef4d62d3bb4fc77d8afbd5726bef4d62d3bb4fc6f58afbdbb8b46b7de2d4147d6897dec5935f7a4b168d6fbcaa26bef169f59adf78b4f75dda25f78b4eedbca25f78b4eed7ea7e53bef169dda7e37a6a58afbd9926bef4d62d3bb4fc6706500580 []
def K_75 : List (List ℕ) := dc 100 0x17dddda7e3ae59c653145a7769f8b38ca0e800dc6fbd8a8b4eed3f16762bef3ba2d3bb4fca77de2d3bb70c897de2d3bb4fc897de2d27e496897dddda7e3ae59c653145a7769f8b38ca0e800003405f7b764d7de70caa8b4eed4efbcaa8b4eed832bc62d7a2facc5f4b8be6f17cbe2f8ec5f130bdf7bee4d7def9935f7bb84d7dedd935f7b144d7deb7135f7aa84d7de9a935f7a104d7de77135f79c24d7de554aa35bef2aa471adf79544d7de4ac5a35bef2aa181adf7955050d6fbcaa7d66b7de553bb776897de553bb73e897de2d3bb734897de553bb70c897de553bb6da897de2d3bb69c897de553bb66c897de553bb666897de553bb640897de553bb60c897de553bb578af14efbcaa8b4eed59a9df7954eed5e2ab53bef2a9ddabc4fc9f98afbcaa8b4eed5e29df7954eed5e225f7954eed59a7e4d2c57de2d40a7769f92b315f78b5051dda7e4a6c57de553bb5789f925b16b317d2e2f9b45f2f8be3b17c4c2f8945efbdf726bef7609afbdbb26bef6289afbd6e26bef5a49afbd3526bef3b89afbce126bef2a89afbc5a8b46b7de2d43035bef16a139adf78b5050d6fbc5a7dc6b7de2d3eb35bef169ddbbb44bef169ddb9f44bef169ddb8644bef169ddb3344bef169ddb0644bef169ddad744bef169ddace44bef2a89afbc5a776af112fbc5a7769f93f29df78b4eed3f26953bef169dda7e496a77de2d3bb4fc8cd19b15f78b50c1dda7e53bef169dda7e4d28b18afbc5a7769f919a2862bef2aa2d3bb578a77de553bb5789f94efbcaa26bef169dda7e466864b380580 []
def K_76 : List (List ℕ) := dc 100 0x1169dda7e2f689169dda7e2ce59d4e2d3bb4fc59ca529c5a7769f8b392a538b4eed3f1671eaa7169dda7e2ce37d4e2d3bb4fc59c650ca628b4eed3f1671942d58a2d3bb4fc59c650a0628b4eed3f1671941ed8a2d3bb4fc59c650740e8e37de2d3bb4fc59c653145a7769f8b38ca0e81b9c6fbc5a7769f8b38ca628b4eed3f1671941d03438df78b4eed3f16719418dc6fbc5a7769f8b38ca0bee37de2d3bb4fc59c6505771bef169dda7e2ce3298a2d3bb4fc59c6507409ce37de2d3bb4fc59c6504b71bef169dda7e2ce3282538df7b144d7de5545a35bef16a0a3bb4fc59d8afbcee8b4eed3f29df78b4eed3f17353bef169ddb8644bef169dda9744bef169e41adf79544d97c5f2d8bdf78b4eed3f225f78b49f925a25f77769f8eb967194c5169dda7e2ce3283a04971bef169dda7e2ce3282338df7b144d7de5545a35bef16a0a3bb4fc59d8afbcee8b4eed3f29df78b4eed3f17253bef169ddb8644bef169dda9a44bef16a0a1adf79544d7de321365f17cae2f7de2d3bb4fc897de2d27e496897dddda7e3ae59c653145a7769f8b38ca0e8115c6fbc5a7769f8b38ca086e397c5efbc5a7769f8b38ca080e37de2d3bb4fc59c653145a7769f8b38ca0e80e1c6fbcaa26bef169dda7e2ce3281ab8df7b15169dda7e2cec57de2d3bb4fc59c6cb15f7a6a4d7de7745a35bef169f5bbb4fca77de2d3bb70c897deb7135f7a6a4d7de551365f17c6a2f7de2d135f7860eed3f225f78b49f925a25f77769f8f9225f77769f8eb967194c5169dda7e2ce3283a03471bef169dda7e2ce32816b8df78b4eed3f167194c5169dda7e2ce3283a02b71bef169dda7e2ce3281238df78b4eed3f167194089c6fbc5a7769f8b38ca036e37de2d3bb4fc59c6501571bef169dda7e2ce3280938df78b4eed3f167194025c6fbd8a8b4eed3f29df78b4eed3f1a92cec57de7745a7769f94efbc5a7769f8d4a9df78b4eedc3225f78b4eed40225f78b4ef4d6fbcaa26bef1749b2f8bdfa17bef169dda7e44bef1693f24b2ce3280180680 []
def K_77 : List (List ℕ) := dc 100 0x5f78b49f9259671942f5c6fbc5a7769f8b38ca174e37de2d3bb4fc897dddda7e3ae59c650b971bef169dda7e2ce3285b38e5fbee4d7dec545a776897de2d3bb5789f8b3b15f79dd169dda7e53bef169dda7e338a77de2d3bb70c897de2d40d35bef2a89afbca326cbe2f7de2d3bb4fc897de2d27e496897dddda7e3ae59c650b571bef169dda7e2ce3285938df78b4eed3f1671942adc6fbc5a7769f8b38ca152e37de2d3bb4fc59c650a171cbf7dc9afbd8a8b4eed12fbc5a776af13f16762bef3ba2d3bb4fca77de2d3bb4fc62d4efbc5a776e1912fbc5a776af112fbc5a7fc6b7de55135f790c4d97c5f0a0bdf78b4eed3f225f78b49f925a25f77769f8eb967194281c6fbc5a7769f8b38ca13ce37de2d3bb4fc59c6509a71bef169ddb8644bef169dda7e2ce3284b38df78b4eed3f225f78b49f92596719422dc6fbc5a7769f8b38ca104e37de2d3bb4fc59c6507c71bef62a2d3bb4fc59d8afbc5a7769f8b38e662c777dc9afbcee8b4eed12fbc5a776c193f29df78b4eedc3225f78b4eed83225f78b4f5cd6fbcaa26bef1c89b2f8be0e17bef169dda7e44bef1693f24b44beeeed3f1d72ce3283db8df78b4eed3f1671941ddc6fbd8a8b4eed3f16762bef3ba2d3bb4fca77de2d3bb70c897de55136c417d662fa5c5f2f8be3b17c4c2f7dc5edd8bd8a17adc2f4d45e770bce1179542f1ac5e2d45a268b50c09a2d414268b4fac9a2d3cf268b4eeddd9ac5a776e7cd62d3bb70c6b169ddb33358b4eed831ac5a776af0d62d3bb5486b169dda7e4fc89169dda7e4d2897de2d1345a7769f925a245a7769f8f9225f7178b4eed3f1d7448b4eed3f1a92ce3283a00680 []
def K_78 : List (List ℕ) := dc 100 0x17de2d3bb4fc6f54efbc5a7769f8da29df78b4eed3f225f77769f8eb9af53bef169ddb8644bef2a89b2f8bdf78b4eed3f225f78b49f925a25f77769f8eb9a953bef169dda7e340a77de2d3bb4fc6714efbc5a7769f8cca9df78b4eed3f19353bef169dda7e316a77de2d3bb4fc5f54efbc5a7769f8bda9df78b4eed3f17353bef169dda7e2e4a77de2d3bb70c897de551365f17bef169dda7e44bef1693f24b44beeeed3f1d72ce59d8afbc5a7769f8b396562bef169dda7e2ce5798afbc5a7769f8b395662bef169dda7e2ce5418afbc5a7769f912fbbbb4fc75cb394e62cbe2f7de2d3bb4fc59ca5b163bbee4d7de7745a7769f94efbc5a776e1912fbd2f26bef2a89b4b8be5f17c762f7de2d1345a860eed3f2245a7769f934a25f78b49f925a25f77769f8eb967294c57de2d3bb4fc59ca2b15f78b4eedc3225f78b4eed3f16727cc57de2d3bb4fc59c9a315f78b4eed3f16725cc57de2d3bb4fc59c95b15f79dd168d6fbc5a7d6eed3f29df78b4eedc3225f78b4eed7622697bef168d6fbc5a7d66b7de551365f17bef169dda7e44bef1693f24b44beeeed3f1d72ce4a98afbc5a7769f8b392362bef169dda7e2ce4698afbc5a7769f8b391862bef169dda7e44beeeed3f1d72ce4418afbc5a7769f8b390c62bef169dda7e2ce4198afbc5a7769f8b38fe62bef3ba2d3bb4fca77de2d3bb4fc6f54efbdbb8b4eed12fbc5a776e1912fbdbb8b46b7de60135f79544d97c5f0f8bdf78b4eed3f225f78b49f925a25f77769f8eb9671eac57de2d3bb4fc59c78b15f78b4eed3f1671d6c57de2d3bb4fc59c73315f78b4eed3f1671bec57de2d3bb4fc59c6cb15f79dd169dda7e53bef169ddb8644bef2a89b2f8bdf78b4eed3f225f78b49f925a25f77769f8eb967194329c6fbcee8b4eed3f29df78b4eed3f167194321c6fbc5a7769f8b38ca188e37de2d3bb4fc59c650c171bef169dda7e2ce3285e80680 []
def K_79 : List (List ℕ) := dc 100 0x62617c362f7defb935f7b764d7dec5135f7adc4d7de9a935f79dc4d7de70935f79724d7de55135f78b5168d6fbc5a8606b7de2d41435bef169f59adf79544d97c5efbc5a7766b7de2d39f35bef169c31adf78b4cccd6fbc5a60c6b7de2d2dc35bef169621adf78b4af0d6fbc5a4fc9f912fbc5a4fc9a512fbc5a4fc94d12fbc5a4fc92d25a9df78b4eed3f225f78b49f925a4353bef169dda7e470a77de2d3bb4fc8cd4efbc5a7769f912fbc5a4fc92d1129df79544d7de2d3bb4fc8654efbc5a7769f90929df78b4eed3f20d53bef169dda7e402a77de2d3bb35beeeed8327e3f6a77dedd935f79c3169dda25f78b4eedc3226b3bee4d7de70935f79544d97c5efbc5a7766b7ddddb334fc897de2d3bb4d2897de2d27e4967c94efbc5a7769f912fbc5a4fc92cf729df78b4eed3f1e853bef169dda7e3cea77de2d3bb4fc78d4efbc5a7769f8efa9df78b4eedc3226c417d662fa5c5f2f8be3b17c4c2f81c5efbdf726bef6ec9afbd8a26bef5b89afbd3526bef3b89afbce126bef2a89b2f8bdf78b44d7de18135f78564d7de0a135f77d64d7ddddbbb35beeeedcf9adf7776e18d6fbbbb6666b7ddddb1435beeeed831adf7776af0d6fbbbb4fc9f912fbbbb4fc9a512fbc5a26beeeed3f24b44beeeed3f1f244beeeed3f1e344beeeed3f1df44beeeed3f1d73aea77de2d3bb4fc897dddda7e3ae7414efbcaa26bef169dda7e38059c6500680 []
def K_80 : List (List ℕ) := dc 100 0xbef169ddbbb44bef169ddbb544cbe2f7de2d3bb758897de2d3bb752897de2d3bb74c897de2d3bb74889a5efbc5a35bef5a89afbcaa26d2e2f97c5f1d8bdf78b44d16a183bb73e897de2d3bb734897de2d3bb724897de2d3bb71c897de551365f17bef169ddb8644bef169ddb7d44bef169ddb7944bef169ddb6d44bef169ddb6744bef169ddb6344bef169ddb5644bef169ddb5344bef169ddb4e44bef169ddb4244bef169ddb3c44bef169ddb3a44bef2a89afbc5a776cd912fbdbb26bef5ba2d1adf7adc4d7de9a935f79544da485f2f8bdf78b44d7de183bb666897de2d3bb660897de2d3bb644897de2d3bb640897de2d3bb628897de2d3bb624897de551365f17bef169ddb0644bef169ddafd44bef169ddaf844bef169dd9ac5a776c197aa25f78b4eed76225f78b4eed6e225f78b4eed67225f78b4eed62225f79544d97c5efbc5a776af112fbc5a776acd12fbc5a776ab512fbc5a776aad12fbc5a776a9112fbc5a776a6912fbc5a776a5d12fbc5a776a4112fbc5a776a0112fbcaa26cbe2f7de2d3bb4fc9f94f59df78b4eed12fbc5a7769f93e29df78b4eed3f27353cbe2f7de2d3bb4fc9b94efbc5a7769f936a9e26bef169dda25f78b4eedc3225f78b4eed5e225f7b69168d6fbcaa26d662f97c5f130bdf78b4eecd62d3bb73e9f934a9df78b4eed3f26453bef169dda7e4bea77de2d3bb4fc9694efbc5a7769f92b29df78b4eed3f25353bef169ddb8644d882facc5f4b8be5f17c777de2d27e49659c6500680 []
def K_81 : List (List ℕ) := dc 100 0x5f7b404d7decc935f7b2a4d7dec8935f7b164d97c5efbd8a26bee2f62ac1935f7b044d97c5efbd6e26bef5a89afbd6926bef5889afb8bd6eab84d7deab935f7aa84d7de9f1365f17bef4d49afbd2f26bef4949afb8bd35a464d7de8b935f7a1c4d7de84135f7a024d7de7d135f79ee4d7de779365f17bef3b89afbce626cbe2f7de70935f79c04d7de6f135f79a64d7de69135f79884d7de60135f79724d97c5efbcaa26bef28c9afbc9526bef2389afbc8626bef1c89afbc6b26bef1909afbc5d26cbe2f7de2d45a35bef6ec9afbc5a8ac6ba5efb935f78b5134d6fbc5a88c6b97c5efbc5a8886b7dec5135f78b50f8d71ddf726bef16a1c9adf78b50d8d759df726bef3849afbcaa26d662f97c5f130bdf78b50c0d6fbc5a8566b7de2d42735bef16a111adf79544d97c5efbc5a8286b7de2d40d35bef16a051adf78b501cd6fbc5a7fc6b7de2d3f635bef2a89b2f8bdf78b4facd6fbc5a7c66b7de2d3dd35bef169ed9adf78b4f5cd6fbc5a79e6b7de2d3c835bef169e21adf78b4ef4d6fbcaa26cbf169ddbbb4fc59c6500680 []
def K_82 : List (List ℕ) := dc 100 0xbef169ddb86660a77deddc5a776897de2d3bb70cc194efbdbb26bef3862d3bb44bef169ddb8644bef169ddb06578a7a5efbdbb35d2f7deb745a44bef58a2d43044d2f7dc9afbdbb26bef5ba2d41444bef6ee2d1adf78b5051f5a26b3bef5b8d759df7a6a6b7deb7135f7a6b384d75e8beb317d2e2f97c5f1d8be2617bef7dc9afbddc26bef6ec9afbd8a26bef5b89afbd5426bef4d49afbd0826bef3b89afbce126bef2aa551adf7955238d759e9726d7a2facc5f540be9717d0a2f9bc5f2fe5f26d662f97f1d9369717cbe2f8ef13136c417d822fb005f5e8beb917d6c2facc5f578bea817d442fa5c5f490be8a17d0a2f9d85f398be6f17cbe2f96c5f2b8be5317ca02f9305f240be3b17c6a2f8bc5f130be2517c3e2f86c5f0a0be0e17c0e2f7e85efbdf726bef7cc9afbde726bef7809afbddc26bef7489afbdd026bef71c9afbdc026cbe2f7dedd935f7b684d7ded4935f717b7769e2d3bb4fc59c6500680 []
def K_83 : List (List ℕ) := dc 100 0x5f7b15169dda7e4d2c57dec545a7769f92fb15f7b15169dda7e496c57dec545a7769f94efbc5a7769f9199f262bef62a2d3bb4fc75d8b2fdf726bef6289afbcaa8b46b7de2d414776897de2d3bb5789f8d4b15f7b15169dda7e2ce59dc6fbd8a8b4eed3f1672cae37dec545a7769f94efbc5a7769f8d0167294e37dec545a7769f94efbc5a7769f8c9967254e37dec545a7769f8b3b15f78b4eed3f1672303d5c71ddf7a6a6bb105f598be9717ce62f97c5f1d8be2617bef7dc9afbde026bef6ec9afbd8a26bef5b89afbd3526bef4049afbcf726bef3bc9afbcee9dc6b7de774e635bef3ba709adf79dd2a8d6fbcee8b516912fbcee8b511912fbd2526bef3ba2d43044bef3ba2d41444c777dc9afbcee8b4fad12fbcee8b4eeddda9df79dd168d6fbc5a7baeedcfa9df79dd169ddb8653bef3ba2d3bb6a6a77de7745a776ccd4efbcee8b46b7de2d3eb776c194efbcee8b4eed5e29df79dd169dda7e4fcc57de7745a7769f934b15f79dd169dda7e4c8c57de7745a7769f925b15f79dd169dda7e3e4c57de7745a7769f8ebb163bbee4d7de9a935f79dd168d6fbc5a7d6eed12fbc5a776c193f1a962c4d7dedd9ae26bef3862d225f79a716a183bb53bef6a62d3bb73ea7b105f598be9717d142f97c5f1d8be2617bef7dc9afbdbb26bef6289afbd6e26bef4f89afbd3526bef3b89afbce126bef2a89afbc5a8b46b7de2d43035bef16a0a1adf78b4fd8d6fbc5a7d66b7de2d3bb776897de2d3bb73e897de2d3bb734897de2d3bb724897de2d3bb70ce194efbc5a776e19bea9df78b4eedc336353bef169ddb8666659c6500680 []
def K_84 : List (List ℕ) := dc 100 0x2fbc5a7769f8b38ca00600e06fbd8a27bef3ba2d1b5f78b50c1dda2df78b4eedcfa2df78b4eedc327e54bef169dda7e496a97de2d3bb4fc75cb3b1df78b4eed3f167294c77de2d3bb4fc59c9531df78b4eed3f1671ea329cafbc5a7769f8b38ca16ae57de2d3bb4fc59c650a072bef169dda7e2ce3283db95f78b4eed3f1671941d1cafbc5a7769f8b38ca092e57de2d3bb4fc59c6504572bef169dda7e2ce3281a395f78b4eed3f16719400c0000690d662fa5c5f2f8be3b17c4c2f7defb935f7b764d7dec5135f7adc4d7de9a935f79dc4d7de70935f79544d7de2d45a35bef16a181adf78b5050d6fbc5a7d66b7de2d3bb776897de2d3bb73e897de2d3bb70c897de2d3bb666897de2d3bb60c897de2d3bb578897de2d3bb4fc9f94efbc5a7769f934a9df78b4eed3f24b53bef169dda7e3e4a77de2d3bb4fc75d4efbc5a7769f8d4a9df78b4eed3f1672cec57de2d3bb4fc59ca5315f78b4eed3f167254c57de2d3bb4fc59c7ab15f78b4eed3f167194329c6fbc5a7769f8b38ca16ae37de2d3bb4fc59c650a071bef169dda7e2ce3283db8df78b4eed3f1671941d1c6fbc5a7769f8b38ca092e37de2d3bb4fc59c6504571bef169dda7e2ce3281a38df78b4eed3f16719400c03c06c417d662fa5c5f2f8be4c17c762f8985efbdf726bef71c9afbdbb26bef6549afbd9126bef62c9afbd8ab146b7dec558335bef62ab71adf7b154d4d6fbd8a9dc6b7dec54e135cbf7dc9afbd8a9546b7dec545a8b4897dec545a87c897dec5135f792b16a182265fbee4d7dec545a828897dec545a7d6897dec545a776eed4efbd8a8b4eedd4a9df7b15168d6fbc5a814eedcfa9df7b15169ddb8653bef62a2d3bb666a77dec545a776c194efbd8a26bef2aa2d1adf78b5051ddabc53bef62a2d3bb4fc9f8b380680 []
def K_85 : List (List ℕ) := dc 100 0x17deb713df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169f59b5f78b4f10dafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776af116fbc5a776a4116fbc5a7769f93f2a5f78b4eed3f26954bef169dda7e496a97de2d3bb4fc7c952fbc5a7769f8ebaa5f78b4eed3f1a954bef169dda7e2ce59d8efbc5a7769f8b394a63bef169dda7e2ce4a98efbc5a7769f8b38f563bef169dda7e2ce3658efbc5a7769f8b38ca194e57de2d3bb4fc59c650b572bef169dda7e2ce32850395f78b4eed3f1671941edcafbc5a7769f8b38ca0e8e57de2d3bb4fc59c6504972bef169dda7e2ce32822b95f78b4eed3f1671940d01a40df78b4eed99a7e2cec77de2d3bb4fc59c950ca72bef169dda7e2ce3281a02d81bef169dda7e2ce3283a02b81bef169ddb334fca97de2d3bb4fc7c8b3b1df78b4eed3f1671ea3281240e97bef169dda7e2ce3281140df78b4eed3f1f22ce329cafbc5a7769f8b38ca140e57de2d3bb4fc59c65049037037de2d3bb4fc7c8b38ca72bef169dda7e2ce3283db95f78b4eed3f1671940d00ac0eb3bef169dda7e2ce3280940df78b4eed3f167254c77de2d3bb4fc59c7a8ca72bef169dda7e2ce3283d80981d8231acc634b8c65f18c763189862fd0c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78ba4f7de2d45a36bef16a181b5f78b5050dafbc5a7d66d7de2d3bd36bef169ddbbb45bef169ddb9f45bef169ddb8645bef169ddb3345bef169ddb0645bef169ddabc45bef169dda8045bef169dda7e4fca97de2d3bb4fc9a552fbc5a7769f925aa5f78b4eed3f1f254bef169dda7e3aea97de2d3bb4fc6a552fbc5a7769f8b396763bef169dda7e2ce5298efbc5a7769f8b392a63bef169dda7e2ce3d58efbc5a7769f8b38ca194e57de2d3bb4fc59c650b572bef169dda7e2ce32850395f78b4eed3f1671941edcafbc5a7769f8b38ca0e8e57de2d3bb4fc59c6504972bef169dda7e2ce32822b95f78b4eed3f1671940d00180690 []
def K_86 : List (List ℕ) := dc 100 0x3130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169f59b5f78b4f20dafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776af116fbc5a776a5d16fbc5a7769f93f2a5f78b4eed3f26954bef169dda7e496a97de2d3bb4fc7c952fbc5a7769f8ebaa5f78b4eed3f1a954bef169dda7e2e6a97de2d3bb4fc59cb3b1df78b4eed3f167294c77de2d3bb4fc59c9531df78b4eed3f1671eac77de2d3bb4fc59c650ca72bef169dda7e2ce3285ab95f78b4eed3f167194281cafbc5a7769f8b38ca0f6e57de2d3bb4fc59c6507472bef169dda7e2ce3282484981bef169f5bbb4fc59c6504681d6631a5c632f8c65718ca6318ec63130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78c84f7de2d45a36bef16a181b5f78b5050dafbc5a7d66d7de2d3bb7768b7de2d3bb73e8b7de2d3bb70c8b7de2d3bb6668b7de2d3bb60c8b7de2d3bb5788b7de2d3bb5348b7de2d3bb4fc9f952fbc5a7769f934aa5f78b4eed3f24b54bef169dda7e3e4a97de2d3bb4fc75d52fbc5a7769f8d4aa5f78b4eed3f17254bef169dda7e2ce59d8efbc5a7769f8b394a63bef169dda7e2ce4a98efbc5a7769f8b38f563bef169dda7e2ce32865395f78b4eed3f1671942d5cafbc5a7769f8b38ca140e57de2d3bb4fc59c6507b72bef169dda7e2ce3283a395f78b4eed3f167194125cafbc5a7769f8b38ca08a11606fbc5a776ccd3f167194e57de2d3bb4fc59c6504972bef169dda7e2ce3282284381cbf7de2d3bb4fc59c6504081bef169dda7e2ce3283a03881bef2aa2d3bb4fc59c6503581d6631a5c633b0c65f18c76318d463130c5f7bee4f7dedd93df7b15169dda7e2ce3281a00690 []
def K_87 : List (List ℕ) := dc 100 0x31d8c62618c1c317defb93df7bce4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78e44f7de2d45a36bef16a181b5f78b5050dafbc5a7d66d7de2d3d736bef169ddbbb45bef169ddb9f45bef169ddb8645bef169ddb3345bef169ddb0645bef169ddabc45bef169dda7e4fca97de2d3bb4fc9a552fbc5a7769f925aa5f78b4eed3f1f254bef169dda7e3aea97de2d3bb4fc6a552fbc5a7769f8b396763bef169dda7e2ce5298efbc5a7769f8b392a63bef169dda7e2ce3d58efbc5a7769f8b38e663bef169dda7e2ce32865395f78b4eed3f1671942d5cafbc5a7769f8b38ca140e57de2d3bb4fc59c6507b0f7037de2d3bb4fc9a4b3b1df78b4eed3f167294329cafbc5a7769f8b38ca0f61de07620c6b318d2e3197c631d8c62618bef7dc9efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcaa27bef1ac9efbc5a8b46d7de2d43036bef16a0a1b5f78b4facdafbc5a79e6d7de2d3bb7768b7de2d3bb73e8b7de2d3bb70c8b7de2d3bb6668b7de2d3bb60c8b7de2d3bb5788b7de2d3bb5488b7de2d3bb4fc9f952fbc5a7769f934aa5f78b4eed3f24b54bef169dda7e3e4a97de2d3bb4fc75d52fbc5a7769f8d4aa5f78b4eed3f17b54bef169dda7e2ce59d8efbc5a7769f8b394a63bef169dda7e2ce4a98efbc5a7769f8b38f563bef169dda7e2ce37d8efbc5a7769f8b38ca194e57de2d3bb4fc59c650b572bef169dda7e2ce32850395f78b4eed3f1671941edcafbc5a7769f8b38ca0e81d206fbc5a7769f8b38ca0e81ba06fbc5a7769f8b38ca0e81a207135f78b4eed3f16719418e06fbc5a7769f8d496719417e071ddf78b4eed3f16719415e06fbc5a7769f8b38ca0e813a06fbd6e8b4eed3f16719412e06fbd358b4eed3f16719412a07598c69718cbe3196c63280c63bbef169dda7e2ce3282480690 []
def K_88 : List (List ℕ) := dc 100 0x5f78b4eed3f24b2ce3285ec0e26bef169dda7e2ce3285d40df78b4eed3f1d72ce3285cc0e3bbef169dda7e2ce3285b40eb318d2e3197c631d8c62618bef7dc9efbdbb27bef6649efbd8a27bef5b89efbd3527bef3b89efbce127bef2a89efbca327bef16a2d1b5f78b50c0dafbc5a8286d7de2d40d36bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a2df78b4eed8322df78b4eed5e22df78b4eed56a2df78b4eed3f27e54bef169dda7e4d2a97de2d3bb4fc92d52fbc5a7769f8f92a5f78b4eed3f1d754bef169dda7e352a97de2d3bb4fc67152fbc5a7769f8b396763bef169dda7e2ce5298efbc5a7769f8b392a63bef169dda7e2ce3d58efbc5a7769f8b38ca194e57de2d3bb4fc59c650b516b037de2d3bb4fc6a4b38ca165037deddc5a7769f8b38ca157037de70c5a7769f8b38ca153037de2d3bb60c9f8b38ca14303acc634b8c65f18c7631898630a0c5f7bee4f7dedd93df7b404f7dec513df7adc4f7de9a93df79dc4f7de7093df79544f7de4313df78b5168dafbc5a8606d7de2d41436bef169ff1b5f78b4facdafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776af116fbc5a7769f93f2a5f78b4eed3f26954bef169dda7e496a97de2d3bb4fc7c952fbc5a7769f8ebaa5f78b4eed3f1a954bef169dda7e316a97de2d3bb4fc59cb3b1df78b4eed3f167294c77de2d3bb4fc59c9531df78b4eed3f1671eac77de2d3bb4fc59c650ca72bef169dda7e2ce3285ab95f78b4eed3f1671942805040df78b4eed3f2692ce329cafbc5a7769f8b38ca16ae57de2d3bb4fc59c650a013d037deddc5a7769f8b38ca135037de2d3bb70c9f8b38ca12d037de2d3bb4fc92cb38ca117037de70c5a7769f8b38ca105037de2d3bb5789f8b38ca0f903acc634b8c65fbef169dda7e2ce3283d80690 []
def K_89 : List (List ℕ) := dc 100 0x5f78b4eed8322df78b4eed7622df78b4eed5e22df78b4eed3f27e54bef169dda7e4d2a97de2d3bb4fc92d52fbc5a7769f8f92a5f78b4eed3f1d754bef169dda7e352a97de2d3bb4fc64d52fbc5a7769f8b396763bef169dda7e2ce5298efbc5a7769f8b392a254e57de2d3bb73e9f8b3b1df78b4eed3f167294c77de2d3bb4fc59c9512372bef4d62d3bb4fc59c8d395f78b4eed3f1d72ce441cafbc5a828eed3f167218e57de2d3eb7769f8b390672bef169ddabc4fc59c7f396b318d2e3197c631d8c62618c3e317defb93df7b764f7dec513df7adc4f7deab93df7a6a4f7de7713df79c24f7de6013df79544f7de2d45a36bef16a181b5f78b5050dafbc5a7d66d7de2d3bb7768b7de2d3bb73e8b7de2d3bb70c8b7de2d3bb6668b7de2d3bb60c8b7de2d3bb5788b7de2d3bb4fc9f952fbc5a7769f934aa5f78b4eed3f24b54bef169dda7e3e4a97de2d3bb4fc75d52fbc5a7769f8deaa5f78b4eed3f1a954bef169dda7e2ce59d8efbc5a7769f8b394a63bef169dda7e2ce4a98efbc5a7769f8b391863bef169dda7e2ce3d47ab95f78b4eedcfa7e54bef169dda7e4d259d8efbc5a7769f8b38f51e2e57deb745a7769f8b38eb72d6631a5c632f8c63b18c4c317defb93df7b764f7dec513df7adc4f7de9a93df79dc4f7de7093df79544f7de2d45a36bef16a181b5f78b5050dafbc5a7d66d7de2d3bb7768b7de2d3bb73e8b7de2d3bb70c8b7de2d3bb6668b7de2d3bb60c8b7de2d3bb5788b7de2d3bb4fc9f952fbc5a7769f934aa5f78b4eed3f24b54bef169dda7e3e4a97de2d3bb4fc75d52fbc5a7769f8d4aa5f78b4eed3f1672cec77de2d3bb4fc59ca531df78b4eed3f167254c77de2d3bb4fc59c7ab1df78b4eed3f1671943286540df79dd169dda7e2ce3286440eb3bef169dda7e2ce3286240e97bef169dda7e2ce3286080690 []
def K_90 : List (List ℕ) := dc 100 0x69718cbe318ec63130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a2df78b4eed8322df78b4eed5e22df78b4eed3f27e54bef169dda7e4d2a97de2d3bb4fc92d52fbc5a7769f8f92a5f78b4eed3f1d754bef169dda7e352a97de2d3bb4fc59cb396772bef62a2d3bb4fc59cb2b96b3bef169dda7e2ce579cb4bdf78b4eed3f1672ace589afbc5a7769f8b395072bef169dda7e3ae59ca73965fbef169dda7e2ce52dcb598c69718cbe318ec63130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de9793df79f44f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169f59b5f78b4f8cdafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776be116fbc5a776af116fbc5a7769f93f2a5f78b4eed3f26954bef169dda7e496a97de2d3bb4fc7c952fbc5a7769f8ebaa5f78b4eed3f1a954bef169dda7e340a97de2d3bb4fc59cb3b1df78b4eed3f167294529cafbdbb8b4eed3f16728ae57de2d3bb70c9f8b393e72bef169dda7e35259c9a395f7add169dda7e2ce4b9cafbc5a828eed3f167256e5acc634b8c65f18c76318bc63130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de8b93df7a1c4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a7e2ce4a86500690 []
def K_91 : List (List ℕ) := dc 100 0x2fbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a84e6d7de2d41436bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a2df78b4eed8322df78b4eed6722df78b4eed5e22df78b4eed3f27e54bef169dda7e4d2a97de2d3bb4fc92d52fbc5a7769f919aa5f78b4eed3f1f23e4c77de2d3bb4fc92cf731df78b50c1dda7e54bef169dda7e4d2a97de2d3bb4fc7c8f431df78b50c1dda7e3cec7b1063598c69718cbe318ec63130c60718bef7dc9efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a8566d7de2d41436bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a2df78b4eed8a22df78b4eed8322df78b4eed5e22df78b4eed3f27e54bef169dda7e4d2a97de2d3bb4fc92d52fbc5a7769f8f92a5f78b4eed3f1e354bef169dda7e3bea97de2d3bb4fc75cebb1df78b4eed3f1d73a0c77de5545a7769f8e031df78b4eed8327e368c77de2d3bb4fc75cd7b1eb318d2e31a14632f8c63b18c4c317defb93df7b764f7dec513df7adc4f7deaa13df7a6a4f7de7713df79c24f7de6213df79544f7de2d45a36bef16a181b5f78b5088dafbc5a8286d7de2d3eb36bef169ddbbb45bef169ddb9f45bef169ddb8645bef169ddb3345bef169ddb2045bef169ddb0645bef169ddabc45bef169dda7e4fca97de2d3bb4fc9a552fbc5a7769f925aa5f78b4eed3f1f254bef169dda7e3aea97de2d3bb4fc6a4d4b1df78b4eed3f1a9332c77de70c5a7769f8beb1eb3bef169dda7e2ce59c6500690 []
def K_92 : List (List ℕ) := dc 100 0x2fbc5a8606d7de2d41436bef169f59b5f78b4eeddda2df78b4eedcfa2df78b4eedc322df78b4eed99a2df78b4eed8322df78b4eed5e22df78b4eed3f27e4fcc7acefbc5a7769f93e31e97bef169dda7e4e6c797efbc5a7769f93731e3bbef169dda7e4dac7acc634b8c65f18c763189862fbdf727bef6ec9efbdb427bef6289efbd6e27bef4d49efbcee27bef3849efbce027bef2a89efbc5a8b46d7de2d43036bef16a0a1b5f78b4facdafbc5a776eed16fbc5a776e7d16fbc5a776e3916fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776bf516fbc5a776af116fbc5a776acd16fbc5a7769f93f2a5f78b4eed3f2694d2c77de7745a7769f93231df7b15169dda7e4bec77deb745a7769f92d31df78b4eedcfa7e4acc7b1063598c69718cbe318ec63130c61b18bef7dc9efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcb927bef2a89efbc5a8b46d7de2d43036bef16a0a1b5f78b4facdafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776ccd16fbc5a776c1916fbc5a776b7116fbc5a776b1116fbc5a776af116fbc5a7769f93f2a5f78b4eed3f26954bef169dda7e4a6a97de2d3bb4fc92d25b1df78b4eed3f24b486c77de2d3eb7769f91c31df78b4eed3f24b444c77de5545a7769f90cb1df78b5051dda7e424c77de9ac5a7769f906b1df78b4eed5e27e402c77de2d3bb60c9f8fdb1eb318d2e3197c631d8c62618c4a317defb93df7b764f7dec513df7adc4f7deb493df7a6b169dda7e3e459c6500690 []
def K_93 : List (List ℕ) := dc 100 0x69718d243197c631d8c62618bef7dc9efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcde27bef2a89efbc5a8b46d7de2d43036bef16a0a1b5f78b4facdafbc5a776eed16fbc5a776e7d16fbc5a776e1916fbc5a776de516fbc5a776d3916fbc5a776ccd99aa5f78b4eedc333054bef16a183bb45bef169ddb9f45bef169ddb33644a97de2d3bb666c4953598c69718cbe31920631d8c62618bef7dc9efbdd227bef7409efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a8286d7de2d3eb36bef169ddbbb45bef169ddb9f45bef169ddb8645bef169ddb4245bef169ddb3345bef169ddb2045bef169ddb0660ca97de2d3bb60cbd553598c69718cde3197c631d8c62618bef7dc9efbdf327bef6ec9efbd8a27bef5b89efbd3527bef4209efbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a8286d7de2d3eb36bef169ddbbb45bef169ddb9f45bef169ddb8645bef169ddb6d45bef169ddb3345bef169ddb2045bef169ddb0645bef169ddabc578a97de2d3bb578aad53598c69718cbe318ec63130c5f7bee4f7dedd93df7b144f7deb713df7a6a4f7de7713df79c24f7de5513df78b5169dda7e4fc59c6500690 []
def K_94 : List (List ℕ) := dc 100 0xcbe318ec63130c5f7bee4f7dee913df7b764f7dec513df7b044f7deb713df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d42236bef16a0a1b5f78b4fadf5a2df78b4fadeda2eb318d2e3197c631d8c62618bef7dc9efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a8286d7de2d3eb36bef169ddbbb776a9acefbc5a776ed5532fdf78b4eedd62a5f7b15169ddba954c777de2d3bb74ca989afbc5a776e9153598c69718cbe318ec63130c5f7bee4f7dedd93df7b524f7dec513df7adc4f7deb513df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef16a051b5f78b4facdafbc5a7ba6d7de2d3bb7768b7de2d3bb73ee7d53620c6b318d2e31a28632f8c63b18c4c317defb93df7b764f7dec513df7adc4f7de9f13df7a6a4f7de7713df79c24f7de5513df78b5168dafbc5a8606d7de2d41436bef169fb1b5f78b4facdafbc5a776eed16fbc5a776e7d16fbc5a776e6916fbc5a776e4916fbc5a776e19c32a5f78b4eedc337d54bef4d62d3bb6cea97de2d3bb70cd8d52fbce18b4eedab2a5f79dd169ddb5354bef16a0a3bb678a97de2d3eb776ce952fbcaa8b4eed9b2a6b3bef169ddb334fc59c6500690 []
def K_95 : List (List ℕ) := dc 100 0xbef3ba731b6b618d6631a5c632f8c63b18c4c317defb93df7ba04f7dee013df7b764f7dec513df7adc4f7de9a93df7a104f7de7713df79c3384dafbce19a46daf463598c69718cbe318ec63130c5f7bee4f7deee13df7b764f7dec513df7adc4f7deaa13df7a6a4f7de8413df79dc4f7de7093df79552a8dafbcaa91c6dacc634b8c65f18c763189862fbdf727bef6ec9efbd8a27bef5b89efbd3527bef3b89efbce127bef2a89efbc5a8b516916fbdbb8b5159174bdf78b513516fbcee8b5119172fdf78b511116fbd8a8b50f9171ddf78b50e517135f78b50d917598c69718cbe318ec63130c5f7bee4f7dedd93df7b144f7deb713df7ac44f7de9a93df7a4a4f7de7713df79c24f7de6993df79544f7de4a93df78b5168dafbc5a8610c117598c6a818d2e3197c631d8c62618bef7dc9efbdf327bef7709efbdbb27bef6289efbd6e27bef4d49efbcee27bef3849efbcaa27bef16a2d1b5f78b50c0dafbc5a8446d7de2d4148288b7de2d41480e8bacc63510c697bef169f5bbb4fc59c6500690 []
def K_96 : List (List ℕ) := dc 100 0x69718d0a319bc632fe5f27d7231acc63510c69718d0a3197c63240c63bc764fad863598c6af18d2e319bc632f8c64818c763189b1313eb318d2e3197c631d8c62618bef7defb9b6b318d5e31a5c632f8c63b18c4c317defb93df7be64f7dee913df7b804f7dedddbb36bef6eed39b6c418d6631a5c632f8c64c18c763189862fbdf727bef71c9efbdbb27bef6549efbd9127bef62c9efbd8ab146d7dec558336d8031acc634b8c65f18c763189862fbdf727bef7709efbdc027bef6ec9efbd8a27bef6089efbd6eadc6d7deb755c36d7231acc634b8c65f18c763189862fbdf727bef7409efbdbb27bef6289efbd8227bef5b89efbd5427bef4d69a9b5f7a6b48cdb620c6b318d2e319cc632f8c63b18c4c317defb93df7bc04f7dedd93df7b144f7deb713df7a6a4f7de8093df79ee4f7de7793df79dd3ba2d3bb4fc59c6500690 []
def K_97 : List (List ℕ) := dc 14 0xd8031af4635c8c6b618d67acc9f600c6b318d5e31aa063510c697d2e4faf463598c6a8cbf7de2d3bb4fc59c6500690 []
def KA : List (List ℕ) := ((((((K_0 ++ (K_1 ++ K_2)) ++ (K_3 ++ (K_4 ++ K_5))) ++ ((K_6 ++ (K_7 ++ K_8)) ++ (K_9 ++ (K_10 ++ K_11)))) ++ (((K_12 ++ (K_13 ++ K_14)) ++ (K_15 ++ (K_16 ++ K_17))) ++ ((K_18 ++ (K_19 ++ K_20)) ++ (K_21 ++ (K_22 ++ K_23))))) ++ ((((K_24 ++ (K_25 ++ K_26)) ++ (K_27 ++ (K_28 ++ K_29))) ++ ((K_30 ++ (K_31 ++ K_32)) ++ (K_33 ++ (K_34 ++ K_35)))) ++ (((K_36 ++ (K_37 ++ K_38)) ++ (K_39 ++ (K_40 ++ K_41))) ++ ((K_42 ++ (K_43 ++ K_44)) ++ ((K_45 ++ K_46) ++ (K_47 ++ K_48)))))) ++ (((((K_49 ++ (K_50 ++ K_51)) ++ (K_52 ++ (K_53 ++ K_54))) ++ ((K_55 ++ (K_56 ++ K_57)) ++ (K_58 ++ (K_59 ++ K_60)))) ++ (((K_61 ++ (K_62 ++ K_63)) ++ (K_64 ++ (K_65 ++ K_66))) ++ ((K_67 ++ (K_68 ++ K_69)) ++ (K_70 ++ (K_71 ++ K_72))))) ++ ((((K_73 ++ (K_74 ++ K_75)) ++ (K_76 ++ (K_77 ++ K_78))) ++ ((K_79 ++ (K_80 ++ K_81)) ++ (K_82 ++ (K_83 ++ K_84)))) ++ (((K_85 ++ (K_86 ++ K_87)) ++ (K_88 ++ (K_89 ++ K_90))) ++ ((K_91 ++ (K_92 ++ K_93)) ++ ((K_94 ++ K_95) ++ (K_96 ++ K_97)))))))
def bld : ℕ → ℕ → List (List ℕ) → BT × List (List ℕ)
  | 0, _, l => (BT.lf, l)
  | _ + 1, 0, l => (BT.lf, l)
  | d + 1, n + 1, l => match bld d (Nat.div n 2) l with
    | (L, k :: r) => match bld d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BT.nd L (keyL k) k R, r2)
    | (L, []) => (L, [])

noncomputable def T_cert : BT := (bld 40 9714 KA).1

theorem c_0 : K_0.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_1 : K_1.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_2 : K_2.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_3 : K_3.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_4 : K_4.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_5 : K_5.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_6 : K_6.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_7 : K_7.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_8 : K_8.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_9 : K_9.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_10 : K_10.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_11 : K_11.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_12 : K_12.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_13 : K_13.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_14 : K_14.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_15 : K_15.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_16 : K_16.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_17 : K_17.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_18 : K_18.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_19 : K_19.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_20 : K_20.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_21 : K_21.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_22 : K_22.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_23 : K_23.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_24 : K_24.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_25 : K_25.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_26 : K_26.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_27 : K_27.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_28 : K_28.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_29 : K_29.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_30 : K_30.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_31 : K_31.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_32 : K_32.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_33 : K_33.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_34 : K_34.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_35 : K_35.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_36 : K_36.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_37 : K_37.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_38 : K_38.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_39 : K_39.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_40 : K_40.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_41 : K_41.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_42 : K_42.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_43 : K_43.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_44 : K_44.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_45 : K_45.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_46 : K_46.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_47 : K_47.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_48 : K_48.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_49 : K_49.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_50 : K_50.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_51 : K_51.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_52 : K_52.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_53 : K_53.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_54 : K_54.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_55 : K_55.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_56 : K_56.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_57 : K_57.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_58 : K_58.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_59 : K_59.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_60 : K_60.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_61 : K_61.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_62 : K_62.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_63 : K_63.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_64 : K_64.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_65 : K_65.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_66 : K_66.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_67 : K_67.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_68 : K_68.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_69 : K_69.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_70 : K_70.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_71 : K_71.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_72 : K_72.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_73 : K_73.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_74 : K_74.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_75 : K_75.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_76 : K_76.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_77 : K_77.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_78 : K_78.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_79 : K_79.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_80 : K_80.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_81 : K_81.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_82 : K_82.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_83 : K_83.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_84 : K_84.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_85 : K_85.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_86 : K_86.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_87 : K_87.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_88 : K_88.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_89 : K_89.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_90 : K_90.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_91 : K_91.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_92 : K_92.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_93 : K_93.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_94 : K_94.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_95 : K_95.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_96 : K_96.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel
theorem c_97 : K_97.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hK_cert : T_cert.toList = (KA.map fun k => (k, ([] : List (ℕ × ℕ)))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
theorem hKA : KA.all (fun k => stepOK M_ Y_ PD_ PM_ G_ T_cert k []) = true := (all_app (all_app (all_app (all_app (all_app (all_app c_0 (all_app c_1 c_2)) (all_app c_3 (all_app c_4 c_5))) (all_app (all_app c_6 (all_app c_7 c_8)) (all_app c_9 (all_app c_10 c_11)))) (all_app (all_app (all_app c_12 (all_app c_13 c_14)) (all_app c_15 (all_app c_16 c_17))) (all_app (all_app c_18 (all_app c_19 c_20)) (all_app c_21 (all_app c_22 c_23))))) (all_app (all_app (all_app (all_app c_24 (all_app c_25 c_26)) (all_app c_27 (all_app c_28 c_29))) (all_app (all_app c_30 (all_app c_31 c_32)) (all_app c_33 (all_app c_34 c_35)))) (all_app (all_app (all_app c_36 (all_app c_37 c_38)) (all_app c_39 (all_app c_40 c_41))) (all_app (all_app c_42 (all_app c_43 c_44)) (all_app (all_app c_45 c_46) (all_app c_47 c_48)))))) (all_app (all_app (all_app (all_app (all_app c_49 (all_app c_50 c_51)) (all_app c_52 (all_app c_53 c_54))) (all_app (all_app c_55 (all_app c_56 c_57)) (all_app c_58 (all_app c_59 c_60)))) (all_app (all_app (all_app c_61 (all_app c_62 c_63)) (all_app c_64 (all_app c_65 c_66))) (all_app (all_app c_67 (all_app c_68 c_69)) (all_app c_70 (all_app c_71 c_72))))) (all_app (all_app (all_app (all_app c_73 (all_app c_74 c_75)) (all_app c_76 (all_app c_77 c_78))) (all_app (all_app c_79 (all_app c_80 c_81)) (all_app c_82 (all_app c_83 c_84)))) (all_app (all_app (all_app c_85 (all_app c_86 c_87)) (all_app c_88 (all_app c_89 c_90))) (all_app (all_app c_91 (all_app c_92 c_93)) (all_app (all_app c_94 c_95) (all_app c_96 c_97)))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert (by rw [List.all_map]; exact hKA)

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_79029__k10_aux

theorem PEqualNP.Outside.V_meta_79029__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368772107821183168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79029__k10_aux.upper, PEqualNP.Outside.V_meta_79029__k10_aux.lower⟩
