import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109350__k10_aux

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

noncomputable def L_ : List ℕ := [5,7,13,14,19,20,25,27,34,36,38,44,50,52,56,58,61,66,67,68,69,70,72,77,82,93,98,100,111,114]
noncomputable def M_ : ℕ := 1073741823
noncomputable def Y_ : ℕ := 1069933722
noncomputable def XS_ : List ℕ := [311754967,891721114,448343599,314689740,587329776,1006763776,1073610752]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x40000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000000000040000000,0x2000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000),(0x4000000000000004000000000000014000000000000014000000000000014000000000000094000000000000194000000000000194000000000000590000000000000d98000000000000d88000000000002dac000000000006de0000000000006d7c000000000006c44000000000006e34000000000006ad400000000008631000000000008709800000000028578c0000000006819a0000000000e885f8000000000e9bd4c000000000ebcc20000000000ef2ef8000000000e6eb4c000000000f56024000000000d276f00000000009c5b5c0000000,0x3fffffff),(0x1e,0x6cc),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d),(0x1e,0x1d)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,1069933722),(2,1069933722),(5,1069933722),(6,1069933722),(8,1069933722),(9,1069933722),(11,1069933722),(12,1069933722),(17,1069933722),(19,1069933722),(20,1069933722),(21,1069933722)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xffffffffffffff0ffffff5ffffffccfffffe6bfffff2ffffffc03ffffeffffffe3f3ffff5faffffc3dfffff0f0ffffc003fffeeffffffbbbffffeeccffffb8bffffee00ffff777bfffc8dfffff237bfffc8ccffff2003fffc0c0ffff0003fffbfbffffebabffff95dffffdb9bffff6a65fffcbbfffff2eeffffcbb5ffff2ebffffcb8bffff2e20fffcb833fff2e0afffcb81ffff2e00fffc90abfff2420fffc902bfff2400fffc8083fff2000fffc2033fff00d7fffc0343fff00c4fffc024bfff0007fffc0003ffeff28fffb4743ffe959afffa5403ffe9090fffa126bffe848afffa1223ffe809afffa0223ffe8080fffa0003ffe3733fff8b8a3ffe2623fff83c3fffe049afff8124bffe040afff81003ffe00fffff8026bffe0092fff80243ffe0080fff800cfffe0028fff8004fffe0008fff8000bffe0000ffeffcbfffb2e2fffe80003febffecffa80003fe7ffdeff9a566bfe60000ff07fff3fc1ff00ff07c3c3fc1eeecff072333fc00000fefffffffbfffbffefefffffbfbfbffefebabffbf3f3ffefcdfdffbf2efffefcbafffbf2e2ffefa566bfbe0000fee7fffffb92e2ffedfff7ffb7bfdffe57ffdff95ff00fe57c3dff95f0f0fe54bbdff9500d7fe500003f27fffafc9a566bf01fff0fc07fe43f01ff00fc07d7c3f01f0f0fc04b883f000000fbe7ffbfef9eeeffbe4b8bfed9ff65fb57ff7fed5eedffb57237fed52edffb54035fec5ffdefb17fc03ec5eedefb17237bec1ffccfb07fe23ec1ff0cfb07fc03ec1eeccfb07b833ec1c8ccfb04b833ec00000faf7ffffebd2efffaf4b8bfebc0000fae7fcbfeb9ff00fae7b8bfeb9bf2ffae4b8bfeb80000fa57ff5fe95ff00fa57bb5fe95c8d7fa54bb5fe952e07fa54035fe940000fa47fc1fe81ffc4fa07fe33e81ff0efa07fc33e81ff04fa07fc03e01ffd0f807ff03e01ff20f807fc03dfeff2ff7fb7f7fdfe9f9ff7f8fcffdfe0000f5bbfeebd6e959af5affca3d47ffd0f4fffccfd3eb7bbf49ffe6bd27ff00f49fd66bd27bf9af49e566bd272e0af49cb803d26959af4980003d05ff92f407fe63d01ff90f407fc03cffff0ff307fc33c41ff08f097fe6bc21ff0af017fe6bc05ff92f017fc03c05ee92f014ba4bc040092f007ffffc01ff9af007fe43c01ff88f007fe03c01ff0ff007fc23c01ff02f007fc03c01fe00f007d403c01f000f007b803c01c800f006fc03c016e00f004b803c010000f003fc03c009500f0000003bfdfeffefe7fbffbf9eeefefe4b8bfbc1fefcef07c3c3bc1eecceef7fbffbbdf0f7eef7c3c3bbdbebfeef4bbffbbd2e2feee7fbffbb9f0f0eee7bbbfbb9bebfeee4bbffbb92e2feee2526bbb80000ee57fbdfb95f0f0ee54bb5fb01fef0ec07c3c3b012e00eb07bb33ab9fe2feae4b8bfa95fed7ea54bb5f801fe00e004b8037fe95ffdfdf777f7e7fdfedf9f777b7e7cccedf9f23337e6959adf9800037d7f1f7df5f475f7c7d9dcdedfd7ff7b795dfdede567f7b700d7deda566b7b60000de9e767b7a795dede9a566b795f5f7de57c7df727f5fadc9fd6eb727f59adc9fc3c3727d5dadc9ed6eb72795dadc9e566b727242adc9a566b7260000dc17d7cb701f5f8dc07d7c3701f0f0db17237b6c1ddccdb072333695d1d7da56575f69500d7d5bb56eb56e95bad59b576b566d59ad59a566b527ffffd49fd66b527dd9ad49f566b527b59ad49e566b526f5bad49b566b526b5bad49a566b5269500d49a526b5269090d49a0223526049ad498102b5260092d49800035049592d4025643424959ad082542b404959ad012564b404849ad010024b401f500d00774034019500d00256234009500d00000033d5f8ffcf57c3df3d5f0f0cf57237f3d500d7cf17e3fb3c5f0f0cf17237b3c1f8fccf07c3e33c1f0f4cf07c3c33c1e8eccf0763733c1c8dccf0723333c00000ced7d3ff395f1f7ce57c3ff395f0f7ce57c3d3395f0f2ce57c3c3395f0d7ce57c003395e0f7ce57835f395c0d7ce56c3df395b0b7ce56435f39560f7ce54c3df39520f7ce54809f39500d7ce500003391f0f7ce47c3c3385f0f6ce07e3f3381f0fcce07c3d3381f0f0cc97d3eb321f4facc17d3eb305f4f2cc17c3eb305f0f2cc17c3c33040092cc07e3c3301f4f8cc07d3c3301f0f8cc07c3cb301f0f0cb07e3332c1c8ccca57c35f29500d7c492526b120949ac417c24b1049492c412424b1040092c4024263001f800c007c002fff7f77bffbfffeffe37ffbff80002ffbff6dbfe80002fdffbf5bf780002fdbfb65bdafffe2f3ff7f3b5fbfceed7ef7f3b5f8fceed6efff8b5affffed6aff28b5a8b8a2d6a0000b4fffffed3e3733b4f8988ed3e0000b4e8dc86d2a3720b478ccc6c40ff08b007fc02c01fb00b007dc02c017f00b003fc02c00f700b000dc02bd9faf5af67c3c27fed1ff9d1fc7c2705f1f09c07c7c256ad128951ffffe546d1d095180002542d10094f844ce526959a9498566a5261512948a566a5229508941a566a506919094184442404d1d0900344023fff0ff8f67c3d63c1f0fc8e57c3de391f0f58d07c3c2315f0f38c17c3c2301ffff8c07d7ea301f1f08c07c3fe301f0f78c07c3c2301f0e08c07c342301f0c08c07c2c2301f0908c07c182301f0208c07c002301e0e08c078302301d0d08c070302301b0b08c06434230170708c05818230120208c040342300f0f08c03c08230090908c000002201f0d08807c302201f0208407c3c2101f0d08407c242101f0308407c082101f0008403c3c2100f0b08403c0c2100f0208403434210090908400c0c210000008007c002000900080000001ffe0fff7bff3f3deff6f6f7bfcbcbdeff2e2f7bfc3f7deebcfcc7b073f31e950fd773fffffdcfe0f0f73f8383dcfe00007007fc01c016f0070003c01bffeeff6ffdbbfdbff2eff6ffcb8bdbfb2e2f6efcbafdbbf2e3f6ef4bbfdbb92eff6bfcb8bdafdeeff6bf7bbbdafd6eff6bf4bbfdafd2e2f6be7bbfdaf9eeef6be7bb31af9ee2f6be7b801af9c8cc6be6babdaf96e6f6be5b8bdaf92eef6be4b9bdaf92e2f6be00001ae9eeec6b87bb39addeaff6b75bbddadd6af76b75a995add0ad76b74035dad9eaed6b65b995ad5eeff6b57bb7dad52ed76b54035dad1eecf6b17bbf9ac5eede6b07bbf1ac1eeef6b07bbb1ac1eedc6b07bb39ac1eecc6b07ab31ac1c8cc6b04b801ac000006af7bbfdabdaeff6af6bafdabd2eff6af4bbbdabd2ed76af4bafdabd2e3f6af4b8bdabd2e006af49bddabd00d76af01269abc00006ae7fffdab9eeff6ae7bbbdab9eeaf6ae7b8bdab9aeef6ae6babdab9ae2f6ae5b9bdab96e2f6ae4bbfdab92eef6ae4bafdab92eaf6ae4b9bdab92e2f6ae4b881ab92e0c6ae4b829ab92e076ae4b801ab926276ae490a9ab920206ae42031ab900076ae0b8a1ab826236ae01029ab800006ad4bb7dab12e0f6aa4b8b1aa12e0e6a74bbfda9d2ef76a74abdda9d22f76a64b895a95eef76a57bb5da95aedf6a56bb5da956ed76a55ab5da952eff6a54bbdda952edf6a54bb5da952e976a54ba49a952e006a549b5da9500d76a500001a91eec76a44b89da912e0f6a44b81da912e006a14bb59a852e9e6a07b831a812ecc6a04bb11a812e2c6a04b839a812e0c6a04b811a812e006884b8a9a052ed26814bac9a01eee06807bb01a012ef06804bb41a012e206804b8018b92e2f62e4b83d8b82e2f62e0383d8392e2360e098ad8292e2860a0b8a98252e9a6087ba298212e0a6084b8018152e136017ba49805ae9a6014ba49801ee006006ba21801ae006005b8018012e2f6004b8218012e026004b80180000005b1f27316c3c9cc54981669426959a50981669426050a4fff23fd3ff00ff4ff813fd3ebc8ec4f0723f139560f74e5403dd2f5ccdf4b9733792e1ecee4b8733392dd00f74b57bbfd2d5e8ff4b57237d2d5c8de4b57235d2d5c8cc4b57035d2d580df4b55235d2d540d74b54237d2d500df4b54035d2d4809a4b5000012d1c8cf4b17bbfd2c5ecde4b17a3f92c5ccde4b17237d2c5c8de4b1723712c5c8cc4b1002492c400004b07fffd2c1eeff4b07bbbd2c1eeec4b07bb312c1ecec4b07b3312c1eaed4b07a3f12c1e8ec4b07a3712c1e8cc4b073f3d2c1cccc4b0723fd2c1c8df4b0723712c1c8ce4b0723312c1c8884b0720312c1c8004b0703212c1c0c44b0703012c1080c4b0403112c0c8084b0202212c000004ad493fd2b504df4ac490bd2b1040f4a84b0b92a10c0e4a57fffd295eeff4a5783dd295e0d74a57475d295c8df4a57235d295c0df4a57035d29588df4a56227d29584df4a56037d29580d74a55abdd29560f74a54bbfd2952ed74a54a3fd29526f74a5493dd29524d74a5483dd29520d74a543f7d29508df4a54235d29504d74a5403fd29500df4a54035d29500d64a54034929500d04a54031129500974a54024929500174a54001d29500004a50035d29400924a50004d29400024a5000012912e2f4a44809d291080f4a44035d29100c74a44001d29000004a14227928500d64a14025928400924a072331281c8c44a072031281c0cc4a070311281c0c04a06223128180cc4a04b8bd281282c4a04233128108c44a042039281080c4a04035128100c44a0400112800000489493e922524ba488793a9221242a48170369205c0d24814934920520b248140349205009248100249201c8c048070321201242048040341126049a430723310c1c80c430323310c0c80c4300203109500d74250035d09400974250005d094000740949269024849a409012690212e2f40849029020848a4080102902000004054004d01400934017fffd005c89a401722490052ebf4014035d005009240125669004849a40120269004809240101669004049a4010124900400d240100269004009240100001001c8884007200100124004004200100100004002122100080884002000100004004000020100000084000000900000003ff83ffcedb6b6533e83c34c6a0f0f31a83c20c6a0e0830f81c0cbff6aff2b67fffcad96a652b600000ab92e2d2ae4b89cab82e2f2ae098bca992e2f2a64a894a39262328a4b8a08d80a0521a3b8a08486a2020f098cc8392e2f20e0b8ac838262320e098848292e2f20a0b8a0828262020a0382081822212050984c8016a002000b8008002600149816684460100110804003ffffff0ff803fc3fe00000e5583dc39400f70c07c3c030160f00c0003c02d800650b50037c2c1c8cc0b0721302c1c0cc0b0521102c0c8cc0b0303302c000cc0ae4b8bc2b8002f0a54035c29500570a50035c29100450854034c201e0e008078300201c0d00807030020160600804b8bc20120f00804834020120200804034020100c008040000200000005a800a014600d004f800cc126959a049802680fe000f01032020040c0c00101010001500d70050034c01400130014bbfc00500d700100340004009200100048001ffff0007fc00001f0f00007bbbc001c8cc000700000016a650004bbfc0012e2f0004b80000120000004035c00100000003fca0000d1d00002566800080800000dccc0002e280000988c0000f0f000003fc00000900000002400000080000001c00000060000001400000040000000c0000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 30 i)) 1073741823
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 11) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 2047)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 11 nn))) q (Nat.add kk nn)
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
noncomputable def U_0 : BT := (ns (ns (bq 32 0xf61e7aeb3e884f61d82eb3aa84f61d82eb3a48500db030633802ec091ec3ab5d66707dd5ae32323a545ec34b47e4c109ec35847e4645e28bd86b048f81a5a3f26084f81a5a9a337c0d611f919174a3005a5a3f23225145ec34b47e76109ec34b47e75509ec34b53a66f61ac923f1157b0d2d1f9d2427b0d2d1f929124a2f61a5a3f3a484f61a5a3f25223945f78abe46968fce9213e46968fc91214016968fc8c88a004c0fc5a5a3f3b082fc5a5a9d327e2d651f9d2417b0f31759941f798b8c7480150) 0x1ec3cc5c685c7480260 [] (bq 32 0x1f8b4b47e7e909f334b47e72909f30abe46968fce3a13d86c0c18cdec3b05d666f91ac123f1157ccd2d1f9b0260a2f61a5ae35704a945ec3475c6ac90a068ac0a7e8d2d4d2140d15814fd1ac19bd86acb8d1fa13e6696a68cdf30abe46b08fce5213e6696a68cdf30abe46b08fce3a13e6696a68cdf335847e6c109ec3b05d664509ec3b05d663d09f234b47e5848ca8bd8730baccdec3975c68fd09ec3985c68e109ec3985c68dd09ec3985c688c7480260)) 0x1ec3475c68fc9800260 [] (ns (bq 32 0x3d8696b8d60a13d87a2d2ccdec34b62c66f61cc923d0696b8d1f9dd517b0d2d71a3f3b2a2f61a5ae357084f61a5ae353484fd1ec34b337b0d6091f00abd8696b8d1f9d8517c0d6171a3f3a6a2f81a5ae357084f61a5ae356284f81a5ae353484f81ac2e347e7494604bcd696b8d0a04bd16968fd09ec3cf5d66c0a1a8bd8696b8d1f935517b0d2d71a3f268a3025fa34b53485025fa3583383c2b07456068ac0a158122b011fa123f4780d2cce01b4b5c68fc9800260) 0x1ec34b672b8cee80260 [] (ns (bq 32 0x3e4696b8d5b213d8686b8d55214097e8d2ccdf234b5c6a6909ec34b57066f61a5ab5337b0d2d4d28d427b0d2d4d28c427b0d2d5c28a427c8d2d5c289427b0b8d5c268427b0d2d71a5e427c8d2d6a99be4696a251fa13d85c6ae0a7919517b0d2d1f9d2124a2f61a5ab82321e945ec34b5c674909ec34b5c651d09f234b5c666f61a5a8d2321dd45ec34b5c64643b28bd8696ae0e9213d8696ae0a3a13e4696ae08c872517b0b8d5c1d2427c8b8d5c19bd8570a348c85351696b8d5c1d242696b8d5c12903c00d81ec39e696b8d09ec398696b511f80260) 0x1ec34b5c2ae08c80360 [] (bq 24 0x1ec3885c68fce928bd8696b8d5c157517b0d2d71ab82aca2f61a5ae357052545ec34b5c6ae0a428bd8696b8d5da13d86b448f61a5ae357084f61a5ae356a84f61a5ae353451d45ec34b5c68fc9928c097e8d2ccdf234b5c666f61a5a8c47e4c145ec34b5c6ae094a8bd8696b8d5c11e517b0d2d83ae3427b0d2d71aba428062afc055f30abe4157c6d2c91ec34a5c6ae08c80360))))
noncomputable def U_1 : BT := (ns (ns (bq 32 0x3d8696b8d1f9300c4c2f61a5ae347e4c030b0bd8696b8d1f9300bec2f61a5ae347e4642db0bd8696ae0d81190aec2f61a5ae357074829b0bd8696b8cd81190a2c2f61a5ae347e63c22b0bd8696b8d1f9d207ec2f91a5a3f2322281a30bd8696b8d1f9d2048c2f61a5ae347e46411b0bd8696b8d5c11902ec2f61a5ae347e4c149ec34b47e46447016617b0d2d1f9b026003c01b83d8696b8d5c1d2517b0d2d71ab828ea2f91a5ae357084f61a5ab851a46402303d8730d2ccdec34b630b8d5c28be4696b8d5c213d8696ae146a70517b0d2d71ab84d6a2f61a5ae357095d45ec3995c6ae0fa28bd8696b8d5c1e7517b0d2d71a3f3b0a2f61a5ae357075545ec34b5c6ae109ec34b5c6ad4e900360) 0xf61a5ae35704643280370 [] (ns (bq 32 0x3d868eb8d1fa1bf0167c8d2d1f9f4437cc2cf91a5a3f39486f9859f234b47e71d0dec3ae257b0d81831a3d8696be8d1ec3b05d668f91a5a9a347b0d2d219a3e46b04afc059f30b3e46968fcd821bd86968fcd4a1be46968fcac919527b0d2d1f919178a4f61a5a3f26086f61a5a9a347b0d6095f00b3d86968fc8c8ba527b0d2d1f91913ea4f61a5a3f3a486f61a5a3f2442744530bd872ab8d1f8e910ec2f61a5a3f3a422841b0be46968fc8c88a0e4c2f61a5ae347e4c03800370) 0x100da5ae347e4644500370 [] (bq 32 0x3d86968fcd821bd86968fcc821bd86968fcbe119527b0d2d1f9191ee23985ec34b5c68fce908d617b0e61a5ae347ea4f61a5ae347e76149ec34b5c68fceaa93d86b04af61a5ae347e74d49ec34b5c6ae10dec34b5c6a690dfa3d869668f61ac12be0167b0d2d71a3f3a4a4f61ce2e347e6ed49ec34b60caf4d8294097e8d2d1fa1be46968fcd8130527b0d2d71a3f252a5025fa34b53487025fa3583483a2d0345a050b40916808fd09604be425806f6095fa3c069668f61a5afe47e4644500370))) 0xf61a5a3f3604644780370 [] (ns (bq 32 0x1ec358257c0d2d1f9b0260a4f61ac23f39486f61ac23f38e86f81a5a9a347c0d611f9b0437b0d2d1f96123227585ec39c5c68fcd8098617b0e7171a3f36025d85ec34b5c68fc8c896617b0d2d71a3f3a4a5025fa34b47e86f61d82eb347c8d2d1f9b0232a4f61a5a3f2322e949ec34b47e4644f894617b0d2d1f9ca23224d85ec34b5c68fd0dec34b47e774e9293d86968fce91b0527b0d2d1f9d22b2a4f61a5a3f3ba86f61a5a3f3a486f61a5a3f36086f61a5a3f31e86f61a5a3f2b246549ec34b47e74874892617b0d2d71a3f3a4a5025fa34b47e86f61a5af9347c8d2d1f9b0232a4f61a5a3f2322e84880370) 0xf61a5a3f38e4c04e80370 [] (ns (bq 32 0xf61a5a3f2323a45e30bd8696b8d620e9176c2f61a5ae347e4c149ec36060c68f61ac23f2323a45d30bd8696b8d1f91916ec2f61a5ae347e7494a04bf46966900da5ae347e86f61b03063604645ab0bd86968fc8c8ba168c2f61a5ab840486f61a5ab83604645730bd86968fc8c8e9146c2f61a5a3f3f486f61a5a3f3604c05130bd86968fce521bd86968fce3a1bd86968fcd8130527b0d2d1f9e4437b0d2d4d1a3d86b08fce521bd8696a68d1ec35847e71d0dec34b53468f61ac23f36086f61a5a3f31e46549ec34b47e46478a93d86968fce921bd86968fc91a1bd86968fc910e9142c2f61d82eb2323a44f80370) 0xf61a5ae35704645e80370 [] (bq 4 0x7b0d2d71a3f3a439185ec34b5c68fce90de617b0d2d71a3f3a4a5025fa34b47e4646900370))))
noncomputable def U_2 : BT := (ns (ns (bq 32 0x100c5a010b40116800d2c95ec347257b0d1171a3f437b0d0d71a38437b0d0d71a37437b0d1d71a36437b0d0d71a23437b0d0d71a1c43806d2d8321a437b0ead71a17437b0ec1759f4437b0ec1759ca437b0ec1b49a3d875e4af61b112bd86c24af61b0306347b0ec095ec3ae60868f61e792bd87604af61d712bd86c0bacd1f235847e6c10dec3b05d65c90dec3ac257b0be571960437b0ec175959232a4f61a1ae347e45c7480370) 0xf61a1aeb47e4647480370 [] (ns (bq 32 0x7b0e7171a3f376a4f61a5aeb57a8704dce2e347e6c149ec39c5c68fcc0a93d8738b8d1f967527b0e5971a3f2c0a5025fa34b47e4c149ec34b5c68fc95293d8696b8d5c21bd8696b8d1f929527b0d2d71a3f250a4f61a5ae347e49d49ec34b5f2b8d0dec34b5c68fc93293d8696b8d1f925527c8d2d71a3f244a5025ec36060c87025ec3b05d68707e04bb034841025d71a420812d80d204bcd69669009a5af95c68700da592bd868eb8d5c21c097e8d2d4d21c09696b8d30a1c097e8d60d204bd125806dac95fa36669669005a5aeb47e4647480370) 0xf61ce2e347e6f07480370 [] (bq 32 0x3d8696bf4d1ec34b5d668f61a5ae8347b0d2d739a3d875c4af61cc92bd87104af61c092bd86fa4af61bc12bd86c04af61ac12bd86a04affc59ff0b3f7167de2cfb459f20b3e3167c02cf6059e834b257b0d2095ec3475c668f6171ad247e86f61a5ae347a86f61a5ae346e86f61a5ae346a86f61a5ae344686f61a5ae343886f61d82e342e7487480370))) 0xf61a5b0147e7487480370 [] (ns (bq 32 0x3d87344af61aeae347e86f61ce2e346e86f61ce2e344686f61e7ae342e7d149ec39c5c68fcf9293d8696b8d1f9d8527b0d2d71a3f3aea4f61a5ae347e75949ec34b5c6ae10dec34b5c68fd0dec3b05c685ceaa93d8696b8d1f9d4527b0d6095ec34b5c68fce9a93d8758d2cd1ec34b67268f61a5b25347b0d2d7cae3437b0d2d71ac1437b0d2d71ab8437b0d2d71ab5437b0d2d71aa6437b0d2d71aa1437b0d2d71a9a437b0d2d71a96437b0d2d71a95437b0d2d71a94437b0d2d71a92437b0f4495ec36469668f61a5b1647e7487480370) 0xf61cdae347e7d07480370 [] (ns (bq 32 0x7b0d2d71a3f2323dd85ec34b5c68fc8c8f6617b0d2d71a3f2323d185ec34b5f2b8d0dec34b5c68fc8c8f3617b0d2d71a3f2323c985ec34b5c68fce9293e4696b8d1f9191e2c2f61a5ae347e7487830bd8696b8d1f9d21dcc2f61a5ae347e74876b0bd8696b8d1f9d21d8c308204b4b5c6af549ec398696b8d5c2941b7b0e70d20ebd8734690985a12bd873068f61cc38f347b0e71c69a3d8730dacd1ec3cc257b0e61a59a3d87304af61cb347347b0d2d9c1a3d8696c8d71a3f527b0e6171a3f42ea4f61a5aeb58886f61a5ae358686f61a5ae349486f61ce2eb47e7d07480370) 0xf61a5ae35704647b80370 [] (bq 28 0x3d86b04af8059ec34b5c68fcb0a93d8706b8d1f960527c0d6171a3f2b4a4f81a5ae357086f81a5ae353486f81ac2e347e56549ec34b5706c0aaa93d8696b8cd814c527b0d2d71a3f28aa500da592bd868eb8d1fa1bd86c0c18d1ec3b05d66c0a1a94097e8d2d1f930232c2f61a5ae347e7748730bd8696b8d5c11921ac2f61a5ae347e4648330bd8696b8d621f4527b0d2d71ac436041585ec34b5c68fce9104617b0d2d71a3f3a4a4f61ce2e347e6ec80b0bd8696b8d1f9d21fec2f61a5ae347e7487e30bd8696b8d1f9d21f6c2f61a5ae347e4a47b80370))))
noncomputable def U_3 : BT := (ns (ns (bq 32 0x3d87324af61be92bd86f04af61b012bd86b04af61a812bff167fc2cfdc59f68b3e5167c82cf8c59f00b3d86964af61a42e347e86f61a5ae346e86f61a5ae344686f61d82e342e63d49ec34b5c68fcc7293d8696b8d1f98d527b0d2d71a3f316a4f61a5ae347e60d49ec34b5c68fcc1293d8696b8d1f978527b0d2d71a3f2eea4f61a5ae35705a149ec34b5c68fcb2293d8696b8d1f963527b0d2d71a3f2c4a4f61a5ae357086f61a5ae35345848c80370) 0xf61d72e347e63c8c80370 [] (ns (bq 32 0x1ec34b5c68fccaa93d8696b8d1f994527b0d2d71a3f324a4f61a5ae357086f61a5ae347e86f61d82e342e64549ec34b5c6ae10dec37d257b0d4095ec34b5c68fcc8293d8758d2cd1ec34b65068f61a5b25347b0d2d7cae3437b0d2d71ac1437b0d2d71ab8437b0d2d71ab5437b0d2d71aa6437b0d2d71aa1437b0d2d71a9c437b0d2d71a9a437b0d2d71a95437b0d2d71a94437b0d2d71a92437b0d91a59a3d8696c58d1ec34b60268f61a5afd347b0d2d789a3d8696bacd1ec34b5d068f61a5ae747e63c8c80370) 0xf61a5ae347e6588c80370 [] (bq 32 0xf7459edb4b5c668f61a5ade347e8d2d6e2b8437c0d2d71ab6437b0d2d71ab2437b0d2d71aac437b0d2d75aa8437dcd2d71a9b437f8fd095fa3e069668f81a5b06347c0d6095fc8b3e0167bed2d71a9a437b0d2d83298437b0d2d83288437b6d2d71a46437f8fd095fa3e06b068f81ac306347dcd6495fc8b3e0167bed6171a3f360a4f61a5ae357068549ec34b5c68fccea93d8696b8d1f99c527b0d2d71a3f330a4f61a5ae357086f61a5ae347e65c8c80370))) 0xf7da5ae35706c08c80370 [] (ns (bq 32 0x7b0d2d71ab8390a4f61ac12be0167b0d2d71ab8437b0d2d71ab6437e8f61a59a3d86b04af8059ec34b5c6a690dfa3d86b068f61ac306347c02cf61ac2e347e71d49ec34b5c6ae10dec34b5c6918e3293d8696b8d5c1c3527b0d2d71ab837ca4f61a5ae357086f61a5ae353486f61ac2e347e6d549ec34b5c6ae10dec34b5c6a690dec3585c68fcd9a93fc696c58d1f034b60c68ff1cc92be06b04afe459f70b3e6167c22cf81a5ae35706c08c80370) 0xf61a5a5147e7288c80370 [] (ns (bq 32 0x3d875c4af61cc92bd86c44af61b012bd86b04af61a812bff167ee2cfb459f30b3e4167c02cf61a5ae3347b0d2d6f2b8437b0d2d71ab6437b0d2d71ab4437b0d2d71aa4437b0d2d71a9b437e8f61a59a3d86b04af8059ec34b5c6a690dec34b570a350dec34b5c6a2d0dec34b5c69250dec34b5c69190dfa3d86b068f61b112bd86b24af8059ec3585c668f61a5ad647e7288c80370) 0xf61a5ae75707288c80370 [] (bq 28 0x7b0d2d71ab83eaa4f81a5ae357086f61a5ae356486f81a5ae353486f81ac2e347e7d149ec34b5c68fcf2a93e4696b8d1f9e4527b0d2d71a3f3bca4f61a5ae357086f61a5ae347e77549ec34b5c68fcee293d8696b8d1f9d8527b0d2d71ab839aa4f61a5ae357286f61a5ae357073149ec34b5c6ae10dec34b5c6a6d0dec3595c68fce5a93d876ed2cd1ec34b61068f61a5afb5c686f61a5ae359686f61a5ae357286f61b234b347b0d2d8b1a3d8696bf4d1ec34b5dc68f61a5aeb5707288c80370))))
noncomputable def U_4 : BT := (ns (ns (bq 32 0xf61c2b6b348142d025f012c0d16814f61ac1a3d876a4af61d212bd87444af61c392bd870a4af61aab4b347b0e1da39a3d8696c9cd1ec34b63eb8d1fa93d8696b8d5c204527b0d2d71ab8406a4f61a5ae357086f61a5ae353486f61a5ae349286f61ac2e347e80949ec34b5c6ae0ffa93d8696b8d5c1fe527b0d2d71ab83faa4f61a5ae35707f149ec34b5c6ae10dec34b5c6a6d0dec34b5c6a690dec359257b0d61719a3d8696b591f9fa527b0d2d71ab83f0a4f61a5ae35967dc8c80370) 0x1029ec34b5c6a688c80370 [] (ns (bq 32 0x3d8696b8d5c1f4527b0d2d71ab8394a4f61a5ae35706d549ec34b5c6ae10dec34b5c6a690dec3585c68fcd8293d8696b8d1f98f236c2f61dbb92696b8d4a023fc25812fec9606bf4258142d025f012c1e1681a2d02c5a053d8257b0f0895ec3c1257b0e4895ec38569668f61a5b33347b0d2d96ae34381a2d025ec34b5bcae14a0e8b4097b0d2d71ab252841025a5ae3554a508204b4b5c6aa14a050b4097c04b035ec34b5c6a688c80370) 0xf61a5ae35707d48d80370 [] (bq 32 0x3d8696c190d21bd8760b8d0b9b0527b0d2d71a3f356a4f61a5ae347e63d49ec34b5c68fcc2a93d8696b8d1f97d527b0d2d71a3f2f8a4f61a5ae347e5c949ec34b5c68fcb3293d8696b8d1f961527b0d2d71a3f2c0a4f61ac12bd8696b8d1f95a527b0d2d71ab8437b0d2d71a9a437e8f61a59a3d86b04af8059ec34b5c68fcac930617b0d2d71ab83604bd85ec34b5c68fca2a93d8696b8d1f943252c2f61a5ae357072949ec34b5c6ae0d8123617b0d2d71ab8394a4f61a5ae347e63c9130bd8696b8d1f98f242c2f61a5ae347e63c9030bd8696b8d1f98f23cc2f61a5ae35706c08eb0bd8696b8d5c1b0238c3025ec34b5c6ae08d80370))) 0xf61a5ae34466c09800370 [] (ns (bq 32 0x7b0e7c95ec399257b0df895ec37d257b0d8095ec359257c02cf61ac12bd86ae4af61a892bd86a04af61a792bd86984affc59fc8b3f7167dc2cfb459f20b3e0167be2cf7859ec8b3d8696b8cd1fa34b5b668f61a5ad6347b0d2d461a34b5c69fcd1ec2e34d268f6171a6547e86f61a5ae347286f61a5ae346e6c09800370) 0xf61d72e347e6c09800370 [] (ns (bq 32 0xf8059ec34b5c6ae10dec34b5c6ad50dec34b5c6a990dec34b5c6a910dec34b5c6a850dec34b5c6a6d0dfa3d869668f61ac12be0167b0d2d71a9a437b0d2d71a99437b0d2d71a94437b0d2d71a93437b0d2d71a92437e8f61ac1a4171682c2d02459fe3f4257e8f8095fa3d8257b0efc95ec36469668f61a5b16347b0d2d869a3d86b04af81a5b06347b0d2d809a3d8696bf4d1ec34b5d668f61a5ae747e6c09800370) 0xf61ac2e35706c09800370 [] (bq 28 0x1ec34b5c68fce9293d8696b8d1f9cb527b0d2d71ab8437b0d2d71a9a437e8f61a59a3d86b04af8059ec34b5c68fce5293d8696b8d5c21bd8696b8d4d21bf47b0d2cd1ec34b60c68f61ac12be0167b0d2d71a3f38ea4f61a5ae347e71549ec34b5c68fcdf293d8696b8d1f9bd527b0d2d71a3f376a4f61a5ae347e6e549ec34b5c68fcdaa93d8696b8d1f9b4527b0d2d71a3f366a4f61a5ae347e6c949ec3ac69668f61a5af95c686f61a5ae358c86f61a5ae35826c09800370))))
noncomputable def U_5 : BT := (ns (ns (bq 32 0x204bf47b0d2d0e04bd86b0690820492c097e84b0285a04be02583c2d0745a068b40a168122d011ec12bd87804af61c5b4b347b0d2da19a3d8696cb171a3f527b0d2d71a3f404a4f61a5ae357086f61a5ae353486fd1ec34b347b0d6095f00b3d8696b8d1f9fa527b0d2d71a3f3eca4f61a5ae357086f61a5ae353486fd1ec34b347b0d6095f00b3d8696b8d1f9f4527b0d2d71a3f3dca4f61a5ae347e7a89800370) 0x1025ec34b5c6a689800370 [] (bq 32 0xf61ccae357086f61a5ae349486f61e8b4b347b0e6495fe0b3d8696c58d1ec39c5d668f61e712bd87364af61cd12bfc167b0e6495ec35d257a62cf4059e534b5c68fd0dec39c5c68dd0dec39c5c688d0dec3cf5c685cd8293d8732b8d1f97a527b0e7171a3f2c0a4f61a5ae358286f61a5b16347b0e6571a3f2b2a4f61a5ae347e520a1b0bd8696b8d1f9d2272c2f61a5ae347e6c099b0bd8696b8d1f9b0527b0d2d71a3f31ea4f61a5ae347e5649930bd8696b8d1f9b0262c3025ec34b5c6ae09800370)) 0xf61a5b165706c0a180370 [] (ns (bq 32 0x4097b0d2d8b21c097b0e68d204bd873268f61cc12bd872a4b025ca34b5c68fd49ec34b5c6b050dec34b62c68f61ccae347e7e949ec34b5c6b050dec34b62c68f61ccae347e7d149ec34b5c6b050dec34b62c68f61ccae347e7a949ec34b5c68fcf4293d8696b8d1f9e7527b0d2d71a3f3aaa4f61a5ae357086f61a5ae347e74949ec34b5c68fce7a93d8696b8d60a1bd8696c58d1ec3995c68fce5293d8738b8d1f9bb527b0f35a5ae3437b0d2d75ac4437b0d2d71ac3437b0d2d71ac2437b0d2d8b1a3d87324af61a5ae35826c0a180370) 0x1025fa34b6328fca180370 [] (ns (bq 32 0x1fe3d8696b8d5c293d8706d2d71a1bd8696b8d5423f527b0d2d71a3f3c8a4f61a5ae357086f61a5ae347e77549ec34b5c68fceda93d8696b8d1f9d83a4c2f61a5ae347e774e730bd872cd2d71a1bd8696b8d5eab8527b0d2d71ab83a472985ec34b5c6af95c293d873ad2cd1ec34b5eeb8d0dec34b5c6b151fa93d8696b8d1f9d8360c2f61a5ae347e748cbb0bd8696b8d1f9d5322c2f61a5ae347e748c830bd872cd2d71a1bd8696b8d5ea3f527b0d2d71ab8437b0d2d71a3f3a4a4f61a5ae347e740c7b0bd8696b8d1f9d2314c2f61a5ae347e76149ec34b5c68fce9161617b0d2d71a3f3b056585ec34b5c6ae0d814d61841025a5ae3588a5025ec34b5c6b04a180370) 0xf61a5ae347e778ea80370 [] (bq 26 0x1a5ae356a68d2d71a9a36086d2d71a3f31e86d2d71ab82b246549a5ae347e4647ba934b5c68fce921b4b5c68fc94a1b435c68fc8c8e9526968fcd8119142a4d2d1f9b023224c0f30bd8696ae0d8119030c2f61a5ae357046549a5ae35704640f016617b0d2d71ab823204185ec34b5706c08c80f008e0f61d2398347b0e61c2b4b5c68fd85ec39c696b8d0dec34b5c6b115c293d8740d2d71a1bd8696b8d63a3f3f4c2f61e912bd8738d2cd1ec34b67468f61a5b195c686f61a5ae35888fcee80370))))
noncomputable def U_6 : BT := (ns (bq 32 0xf61a5ab836032d49ec34b5704644e872617b0d2d71ab84e0a4f61a5ae347e50d49ec34b5c6ae08c862617b0d2d71ab823217d85ec34b5c6ae08ca93d8696b8c8c8770bac2f61a5ae35704642b30bd8696b8d5c1190aac2f6171a3f3604c14a04bd8257b0cdc95ec3315c6ae10dec2e35708090dec2e35707d10dec2e35707290dec2e357068f6171ab5347b0b8d4d1a3d85c6924d821bd85c68fcc7a1bd85c6ae0ac919527b0b8d1f9d2437c8b8d1f9191d2a4f6171ab836032d49ec2e35704644e85361696b8d1f9b0260a5025a5ae357086d2d71ab83e886d2d71ab839486fd1a5ab83604640f00470) 0xf61a1a3f2323a43900470 [] (bq 25 0xf61a5b37347b0d2d98ae3437b0d2d719f4437b0d2d719ca437e8f61a59a3d8696b8cd821bd8696b8cac919527b0d2d719b0196a4f61a5ae32322743bb0bd86968fcd813052812f61a59a3d8696cdcd1ec34b662ae10dec34b5709690dec34b5707d10dec34b5707b90dec34b5707290dec34b57068f61a5ab5347b0d2d4d1b0437b0d2d1f98f437b0d2d5c159232a4f61a5a3f3a486f61a5a3f28e86f91a5a3f2323a43900470))
noncomputable def U_7 : BT := (ns (bq 32 0x7b0d2d1f9b023228585ec34b5c6ae10dec34b5707d10dec34b5706c08c89e617b0d2d71ab84e0a4f61a5ae357051d49ec34b5c68fc98293d8696b8d5da1bd86b44af9059ec34b5c6ae10dec34b5c6ad50dec34b5c6a690dec34b570a250dec34b5aa68f61a5a8947e4644eb0b4b5c68fcd8119132c2f61a5a3f36046449b0bd8696b8d1fa1bd86968fcc791911ac2f61a5ae347e74949ec34b5c68fca3a94097e8d2cd1f234b5c668f61a5a8c47e86f61a5a9e347c8d2d1f9b0232a4f61a5a3f2322e84530bd8696b8d5c119100c2f61a5ae33604643cb0bd8696b8cd81190f0c2f61a5ae34e06c03b80470) 0xf61ada3f3604645080470 [] (bq 25 0x1ec34b66e68f61a5b315c6ae149ec34b5c6ae0d80cf617b0d2d71ab836033985ec34b5c6ae0d80cd617b0d2d71ab836033185ec34b66e68f61a5b315c6ae149ec34b5c6ae12d293d8696b8d5c1ca527b0d2d71ab837aa4f61a5ae35706c065b0bd8696b8d5a9b0194c2f61a5ae35706c064b0bd8696b8d5c1b0190c2f61a5ae35704645d30bd86968fcfa21bd86968fcd8119144c2f61a5a3f36052549ec34b5c6ae10dec34b4b48fd0dec34b47e7d10dec34b5707290dec34b57068f61a5a9f3604645080470))
noncomputable def U_8 : BT := (ns (bq 32 0x3e46964af61a1ae357086f61a5ab851a86f61a5ae34ba86f61a5ae348486f61a5b2b347b0e5495ec384258062cfc059f30b3e4167c6d2c95ec34a257b0d1c95ec3435c668f61a5ae1347b0d2d469a3d85c69a11fa1bd8686b8d1721be46964af61a1ae341486f61a5ae341286f61b0306347b0ec1759b0437b0b551f985437b0eb095ec2f95c668f616aa3f2b286f6171a3f29e46474b0be4696b8d1f9191b8c2f61a5ae347e7486d80470) 0xf61a1ae35884647480470 [] (bq 25 0xf61a5ae347e79d49ec34b5c68fceaa93d8696b8d5c21bd8696b8d1fa1bd8696b8d051d2527b0e7171a3f376a4f61ce2e347e6e54a0b3f469669055a5ae358887059fa39c348282cfb5ce12bd8730b8d1f9b0527b0e5971a3f2b2a4f61a5ae347e55d49ec2e347e6c0a7293d8696b8d1f949527b0d2d71a3f290a4f61a5ae357086f61a5ae353c86f61ad12bd8696b8d1fa1bd8696b8d05147527b0d2d71a3f252a4f61a5ae347e4787480470))
noncomputable def U_9 : BT := (ns (bq 32 0xf61a5ae356a86f61a5ae353486f61c412bd8706b8d1f959527b0d2d71ab828ea4f91a5ae347e50c8cb0bd8696b8d5c1b022cc2f61a5ae35706c08a30bd8696b8d5c1b0226c2fd1ec34b347b0d2d71ab836043d85ec34b5c6ae0fa10e617b0d2d71a3f28ea4f61a5ae357086f61a5ae353c86f61ad2e347e4648630bd8696b8d5c119216c2f61a5ae35704648530bd8696b8d5c119210c2f61a5ae347e46481b0bd8738b8d1f9b01f6c2f61a5ae347e4647bb0bd8696b8d1f9191d8c3025ec398347b0e61a59a3d8730d0cd1ec34b630b8d0df234b257b0d0d71a70437b0d2d71a6b437b0d2d71a5747ea4f61a5ae35827d07480470) 0xf61a5ae35705648c80470 [] (bq 25 0x7b0d2d3e1a3d869694d1fa1bd86968fcf1a1bd86968fce09b0527b0d2d71ab8356a4fd1ec34b347b0d2d71ab8346a5025a5ae357068949ec34b5c68fccba93d8696b8d1f991527b0d2d71a3f320a4f61a5ae357086f61a5ae347e86f61a5ae341463d49ec34b5c68fcc6293d8696b8d5c187527b0d2d71ab843704d2d719a3d8696b551f985527b0d2d71ab82f8a4f61a5ae35705c949ec34b5c6ae0b6a93d8696b8d5c166527b0d2d71a3f2c2a4f61a5ae35705808c80470))
noncomputable def U_10 : BT := (ns (bq 32 0x20b0b3d8696b8d5aa1bd8696b8d5a21bd8696b8d59a1bd8696b8d57a1bd8696b8d5721bd8696b8d55a1bd8696b8d5521bd8696b8d54a1bd8696b8d5221bd8696b8d4fa1bd8696b8d4da1bf47b0d2cd1f00b3d8696b8d4d21bd8696b8d4ca1bd8696ae146a1bd8696ae14621bd8696b8d45a1bd8696c1944a1bd8696b8d24a1bd8696b8d2321bd8696b8d22a1bd8710c34d1f0358257b0d5c95ea8b3d316720d2d719a3d8696b60d1ec34b5ac68f61a5a8d47e6c08c80470) 0xf61c42e356a6c08c80470 [] (bq 25 0x7b0e2095ec35a257b0d40960a8b414167fe2cfec59fb8b3ed167c82cf8059ec0b3be167662ce5059c50b3826964af61a42e3347b0d2d6d1a3d8696b555c21bd8696b8d5ba1bf47b0d2cd1ec34b5c6ad90dfa3d869668f61a5b0d56a6c08c80470))
noncomputable def U_11 : BT := (ns (bq 32 0x3d86b0b8d1f9c7527b0d2d71ab8437b0d2d71ab538aa4f61a5ae35706f549ec34b5c6ae0dda93d8696b8d5c1b9527b0d2d71ab836aa4f61a5ae35706d149ec3b7257b0ed9a59a3d8696cd8d1ec34b66a68f61a5b08347b0d2d7dae3437b0d2d71acb437b0d2d71aca437b0d2d71abb437b0d2d71ab94382cfd096070b3f47b04af61df92bd86c8d2cd1ec34b62c68f61a5b0d347b0d2d859a3d8696bf4d1ec34b5d668f61a5aea347b0d2d739a3d87704af61d72e35706c08c80470) 0xf61a5ae353471c8c80470 [] (bq 25 0x1f234b257b0d0d71a74437b0d2d71a73437b0d2d71a5c437b0d2d71a4e47ea4f61a5ae357080949ec34b5c68fd00293d8696b8d5c1fa527e8f61a59a3d8696b8d5c21bd8696b8d5aa1bd8696b8d4d1f4527b0d2d71ab83dca4f61a5ae35707a949ec34b5c68fceea93d8696b8d5c1d2527b0d2d982e3437b0d2d71ab8437b0d2d71ab5437b0d2d71a9e437b0d2d71a9a437b0d6895ec35825714d2d71a3f394a4f61a5ae357071c8c80470))
noncomputable def U_12 : BT := (ns (bq 32 0x1025ec34b5c6aa94a04bd8696b8d54a93d8696b8d5c29e52812f61a59a3d8696cdcd1ec34b662b8d4d293d8696cdcd1ec34b5c6ae146a93d8696cc4d1ec34b5c6ae146293d8696b8d5c27e527b0d2d71ab84c0a4f61a5ae357097d49fa3d869668f61a5ae357086f61a5ae356a86f61a5ae353496949ec34b5c6ae12c293d8696b8d5c250527b0d2d71ab849ea4f61a5ae357093549ec34b5c696922a93d87ac4af91c492bd870a4af61c234b347b0e15a19a3d8696ca4d1ec34b64068f61a5af45c686f91a5ae357086f61a5b3151a8fc8c80470) 0xf61a5b315c6ad48c80470 [] (bq 25 0x404167ea2cf91ec12bd87804af61c5b4b347b0d2da19a3d8696cf8d1ec34b67a68f61a5b37347b0d2d9a1a3d8696cc8d1ec34b66268f61a5b2e347b0d2d961a3d8696ca4d1ec34b64c68f61a5b22347b0d2d8f1a3d8696c50d1ec34b62668f61a5b125c686f61a5ae35ba86f61a5ae3576ae14a04bd869668f61a5b375c6ad48c80470))
noncomputable def U_13 : BT := (ns (bq 32 0x3d8696b8d60a1bd8696b8d50a1bd8696c58d1ec399257b0df495ca34b5c68fcd8293d8696b8d1f947286c3025ec34b347b0d2d98ae3437b0d2d71a5a47ea4f61a5ae347e7e949ec34b5c68fcfa293d8696b8d1f9ca527b0d2d71a3f38ea4f61a5ae357086f61a5ae353486fd1ec34b347b0d6095f00b3d8696b8d1fa1bd8696b8d051b0527b0d2d71a3f2b24c185ec34b5c69691fa93d8696b8d1f9b025ec2f61a5ae347e6c09730bd8696b8d5c1b0244c2f61a5ae35706c08db0c208124b025fa12c241683a2d035ec34b5c6ae08c80470) 0xf61a5ae347e748a180470 [] (bq 25 0x3d8696b8d5c270394c2f61cb34b347b0d2d8bae3437b0d2d71abd570a4f61a5ae35709dd49ec34b5c6ae10dec34b5c6ad50dec34b5c6aad0dec34b5c6a6938293d8696b8d38246527b0d2d71a6d47ea4f61a5ae357083949ec34b5c6ae0e91b0617b0d2d71a7047ea4f61a5ae347e748c7b0bd8696b8d5c270527b0d2d71ab83a456585ec34b5c68fcd8149617b0e25a5ae3437b0d2d71ab8437b0d2d71a7447ea4f61a5ae347e72949ec34b5c6ae0d8293d8696b8d1f94a28ec2f61a5b125c68fca180470))
noncomputable def U_14 : BT := (ns (bq 32 0xf61a5b315c6ae149ec34b5c6ae12d293d8696b8d5c1f4527b0d2d71ab8394a4fd1ec34b347b0d2d71ab8437b0d2d71ab5437b0d2d71a9a360a4f61a5ae347e63d49ec34b5c6ae0ac919617b0d2d71a3f3a4a4f61a5ae347e51d49f234b257b0d0d71a3f2323a585ec34b5c6ae0d80cb617b0d2d1f9b023228585ec34b5c6ae08c89d617b0d2d719b02321dd85ec34b5706c08c872617b0b8d5c1b023214d85a5ae35706c08c81e00ae1025ec34b347b0d2d9b9a3d8696cc571ab84e0c2f61a5ae35709c12d30bd8738d2cd1ec34b632b8d0dec34b5c6b115c293d8696b8d5c2703e8c2f61c4b4b5c686f61a5ae357086f61a5ae34e88fce900470) 0xf61a5b375c6ae08c80570 [] (bq 29 0x1ec34b5c68fcc7919627b0d2d71a3f2323dd89ec34b5c68fce929bd8696b8d1f9291d2079c5ec34b5c68fc8c8e9036e2f61ce2e347e6c074819717b0d2d71a3f2323a40bb8bd8696b8d1f943232c4f61a5ae347e4647bb13d8696b8d1f929537b0d2d71ab8447b0d2d71a3f2323a589ec34b5c68fc8c88a02ce2f61a5ae347e46474815717b0d2d71a3f31e46589ec34b5c68fce90e9028e2f61a5ae35706c08c813717b0d2d1f9b023222807b8bd8696b8d1f9191d2031c5ec34b5c68fc8c8e9016e2f61a5ae35706c08c809717b0d2d71a3f3604c189ec34b5c6ae111ec34b5c6a6911ec3585c68fcd811901001201ec34b5c6ae0d811900ce0f61a5ae35709c0d830bd8696b8d1f9b0260c3025ec34b5c6ae08c80570))
noncomputable def U_15 : BT := (ns (ns (bq 32 0x7b0d2d71ab836046d8a04bd8696b8d5c29bd8696b8d5c1f4537b0d2d71ab8394a6f61a5ae35706d54dec34b5c6ae111ec34b5c6a6911ec3585c68fcd829bd8696b8d1f98f232c4f61a5ae347e74874833717b0d2d71ab83604641738bd8696b8d5c1b02320b5c5ec34b47e6c08c8e9058e2f61a5ae35706c08c82b717b0e7171a3f3603a414b8bd8696b8d1f9b0232099c5ec34b5c68fcd811904ae3025ec34b5c68fd4dec34b5c68fcfa29bd8696b8d1f9ca537b0d2d71a3f38ca6f61a5ae357088f61a5ae348c88f6c5dec34b5c68fcd829bd8696b8d1f959232c4f61a5ae347e46431024717b0d2d71a3f3604641138bd8696b8d5c1b0232085c5ec34b5c68fcd8119040e2f61a5ae347e6c08c81f717b0d2d71a3f3604c00f00480) 0x7b0d2d71a3f3604c01980480 [] (bq 32 0xf61a5ae347e6c08c841717b0d2d71a3f3604642038c097b0d2d71a3f537b0d2d71a3f404a6f61a5ae347e7d14dec34b5c68fce529bd8696b8d5c223d8696b8d24a23d8696b8d1f9b0537b0d2d71a3f2b24641fb8bd8696b8d1f9b02320f5c5ec34b5c6b10fa29bd8696b8d621b01d20f1c5ec34b5c68fce90e9076e2f61a5ae347e6c098313d8696b8d5c1b02320e9c5ec34b5c68fcd8130627b0d2d71ab8394a6f61a5ae347e63c8cb13d8696b8d1f9d21d20e5c5ec34b5c68fc8c8e906ee2f61a5ae35707294dec34b5c6ae0d8119627b0d2d1f9191d22841b38bd8696b8d1f98f2320d5c5ec34b5c68fcd8130627b0d2d71ab8394a6f61a5ae347e63c8cb13d8696b8d1f9d2537c8d2d71a3f2323a589ec34b47e464748a1627b0d2d1f91913a2281a00480)) 0x7b0d2d71a3f2323a42180480 [] (ns (bq 32 0x1ec34b5c68fca1919627b0d2d71a3f2323a42f38bd8696b8d1f9191d2165c5ec34b5c68fc8c8e90b0e2f61a5ae347e6c098314097b0d2d71ab8537b0d2d71ab8404a6f61a5ae35707d14dec34b5c6ae0e529bd8696b8d5c223d8696b8d4d223d8696b8d24a23d86b0b8d1f9b0537b0d2d71a3f31ea6f61a5ae35705648cb13d8696b8d1f9d21d214dc5ec34b5c6ae111ec34b5c68fcd81190a0e2f61a5ae33604647484f717b0d2d719b02323a42738bd8696b8d5c1b0232135c5ec34b5c68fcd8119096e2f61a5ae347e6c07484a717b0d2d71a3f3603a589ec34b5c68fcd808a092e2f61a5ae347e6c074848717b0d2d71a3f36050c23b8bd8696b8d1f9b01d2119c5ec34b5c68fcd829bd8696b8d1f9591d2115c5ec34b5c68fcd8143627b0d2d71a3f3e83a42200480) 0x7b0d2d71a3f2322282f80480 [] (ns (bq 32 0x7b0d2d71ab83604643db8bd8696b8d5c1ca2321ddc5ec34b5c6ae0d81190e8e2f61a5ae347e6c098313d8696b8d5c1ca537b0d2d71a3f31e46589ec34b5c68fce929be4696b8d1f9191d2c4f61a5a3f2323a450b13d86968fc8c89d1141c9c604b4b5c68fc8c8e90e2e2f61a5ae347e46474b13d8696b8d1f9191141c1c5ec34b5c68fc8c8e90dee2f61a5ae347e4647486e717b0d2d71a3f2323a436b8bd8696b8d1f9191d21b1c5ec34b5c68fc8c8e90d4e2f61a5ae347e46474869717b0d2d71a3f2323a433b8bd8696b8d1f9191d2195c5ec34b5c68fc8c8e90c8e2f61a5ae347e46474863717b0d2d71a3f28646589ec34b5c6ae111ec34b5c68fc8c8e9627b0d2d71a3f2322283138bd8696b8d1f9191d2181c5ec34b5c68fca1919627b0d2d71ab8447b0d2d71a3f447b0d2d71a1c2323a42f80480) 0x7b0d2d71a3f3604c03e00480 [] (bq 7 0x1ec34b5c6ae0e529bd8696b8d1f98f232c4f61a5ae347e74874882717b0d2d71a3f31e46589ec34b5c68fce90e9100e2f61a5ae347e6c09807f717b0d2d71a3f3604c03e80480))))
noncomputable def U_16 : BT := (ns (ns (bq 32 0x1025ec34b47e88f61a5a3f3e888f61a5a3f39488f61a5a3f38e88f61a5a9a357b0d6099f20bbe0177b0d2d1f9b0447b0d2d1f9592322744538bd8696b8d1f9b0260225c5ec39c5c68fcd80e9110e2f61ce2e347e6c0a1b13d8696b8d1f9b0260c4f61a5ae35707294dec34b5c68fcc7919627b0e7171a3f3604058a04bd8738b8d1fa9bd8696b8d1f9d2537b0e7171a3f376a6f61ce2e347e6c14dec39c5c68fcbe29bd8686b8d1f9191d2c4f61ce2e347e6c045087717b0d2d71a3f2323a44338bd8696b8d1f98f232c4f61a5ae347e74874885717b0d2d71a3f3604c189ec34b5c6ae0e529bd8696b8d1f98f232c4f61a5ae347e74874884717b0d2d71a3f3a43a44180480) 0x7b0d2d1f9b02602744500480 [] (bq 32 0x3d8696c190d223d8760b8d0b9b0537b0d2d71a3f356a6f61a5a3f36068d4dec34b5c68fcc7a9bd8696b8d1f985537b0d2d71a3f2f8a6f61a5ae347e5c94dec34b5c68fcb329bd8696b8d1f961537b0d2d71a3f2c0a6f61ac133d8696b8d1f95a537b0d2d71ab8447b0d2d71a9a447e8f61a59abd86b04cf805dec34b5c68fcaca9bd86968fcd8152232c4f61a5ae347e7494e04bf46968fd11f234b47e6c08c8e9627b0d2d831abd8696b8d1fa23d86968fcd8119537b0d2d1f9191d22e989ec34b47e72911ec34b47e71d11ec34b47e6c08c8a1627b0d2d1f9f4447b0d2d1f9b02322784500480)) 0x7b0d2d71a233604644500480 [] (ns (bq 32 0x3d87324cf61be933d86c04cf805dec358267b0d5c99ec351267b0d4099ec34f267b0d3099ff8bbf7177da2ef905df00bbdf177bc2ef645dec34b5c66af61a5add357e8d2d6d9abd8696b5cd5ec34b59e6af61a5a9e357b0d2d461ab4b5c69fcd5ec2e34d26af6171a65357b0d2d2923f447b0d2d71a39447b0d2d71a37447b0d2d832293604644500480) 0x7b0eb971a3f3604644500480 [] (ns (bq 32 0x3d8696b8d50a23f47b0d2cd5ec34b60c6af61ac133e0177b0d2d71a9a447b0d2d71a99447b0d2d71a94447b0d2d71a93447b0d2d71a92447e8f61ac1ac16178122eff1fa133f47c04d0885dfa0bbe47b04cf61df933d86c8d2cd5ec34b62c6af61a5b0d357b0d6099f00bbd8696c18d5ec34b6046af61a5b01357b0d2d801abd8696bf4d5ec34b5de6af61a5aeb357b0d2d73a3f3604644500480) 0x7b0d2d71aa63604644500480 [] (bq 7 0x1ec34b60cb1111ec34b5c6b0511ec34b60c6af61ac133e0177b0d2d71ab8447b0d2d71ab53604644500480))))
noncomputable def U_17 : BT := (ns (ns (bq 32 0xf61a5ae357088f61a5ae353488fd1ec34b357b0d6099f00bbd8696b8d1f9f4537b0d2d71a3f3dca6f61a5ae347e7a94dec34b5c68fce929bd8696b8d5c223d8696b8d4d223f47b0d2cd5ec358267c02ef61a5ae347e7294dec34b5c6ae111ec34b5c6a6911fa3d86966af61a5b06357b0d6099f00bbd8696b8d1f9c7537b0d2d71a3f38aa6f61a5ae347e6f54dec34b5c68fcdda9bd8696b8d1f9b9537b0d2d71a3f36aa6f61a5ae347e6d14dec34b5c68fcd9a9bd8696b8d1f9b2537b0ec1a5b06447b0eb1a5ae33604644500480) 0x7b0d2d71a3f3f44644500480 [] (bq 32 0xf61a5ae357088f61a5ae353488fd1ec34b357b0d2d831abd86b04cf805dec34b5c68fcd829bd8696b8d1f959260c4f61a5ae347e6c097313d8696b8d1f9b0244c4f61a5ae347e6c08db13d8696b8d1f9b0234c5025ec34b5c6ae14e04bd8696b8d4d29c097e8f61a5a24097b0d2d83224097b0d60d61040926812fd09a050bc097c04d0745e068bc0a178122f011ec133d87804cf61c5b4b357b0d2da19abd8696cb171a24097b0d2d6ea3f537b0d2d71a3f4044644500480)) 0x7b0d2d71a3f38e4c04500480 [] (ns (bq 32 0x204bd8696b8d1fa9bd8696b8d1f9fa537b0d2d71a3f3e8a6f61a5ae347e72d4dec34b5c68fce529bd8696b8d5c223d8696b8d4da23f47b0d2cd5ec34b6206af61a5b06357b0d6499f70bbd8696b8cd5ec34b59c8fcd829bd8696b8d1f959232c4f61a5a3f3604644e891717b0d2d71a3f3604644838bd8696b8d1f9b0537b0d2d71a3f31ea6f61a5ae347e5648c88d717b0d2d71a3f3604644638bd8696b8d1f9b023222dc5ec39c696b8d11ec34b5c6b111f9f4627b0e59a5ae3447b0d2d71abd47ea6f61a5ae347e748d8313d8696b8d1f9d22b2c5025ec34b5c68fd4dec34b5c68fcfd29bd8696b8d1f9f4537b0d2d71a3f3944c04500480) 0x7b0d2d71a3f3604c04880480 [] (ns (bq 32 0x1ec34b5c68fcf229bd8696b8d5c1ca537b0d2d71a3f31e46589ec34b5c68fc8c8f1627b0d2d71a3f3a4a6f61a5ae347e4894dffb4b5c68fd11ec35847e6c08c8e913ae2f61a5ae347e6c08c89b717b0d2d71a3f3604644d38bd8696b8d1f9b0232261c5ec34b5c68fcd811912ee2f61a5ae347e6c08c895717b0d2d71a3f3604c18a04bd8696b8d1fa9bd8696b8d1f9f4537b0d2d71a3f394a6f61a5ae347e71d4dec34b5c6ae111ec34b5c6a6911fa3d86966af61a5b06357b0d2d759abd8696b9cd5ec358267f22ef61a5ae347e88f61a5ae34466c14dec34b5c68fcb329bd8696b8d1f959232c4f61a5a3f3604644e894717b0d2d1f9b02323a44980480) 0x7b0d2d71a3f3604c04e80480 [] (bq 7 0x1ec34b47e71d11f30bbd86968fcd8223d86968fcac9191d2285c5ec34b5c68fc8c8e9140e2f61a5aeb357b0d2d71a3f2323a44f80480))))
noncomputable def U_18 : BT := (ns (ns (bq 32 0xf61a5a3f40488f61a5a3f360464748ae717b0d2d71a3f3603a456b8bd8696b8d1f9b01d22b1c5ec34b5c68fcd80e9156e2f61a5ae347e6c0748aa717b0d2d71a3f36050d89ec34b5c68fcfa0e9152e2f61a5ae347e6c08c8a8717b0d2d71a3f36046453b8bd8696b8d1f9b0232299c5ec34b5c68fcd811914ae2f61a5ae347e7288c8a4717b0d2d1f9fa447b0d2d1f9b028646589ec34b47e7e911ec34b47e7d111ec34b47e72911ec34b47e6c08c8e9144e2f61a5ae357088f61c4b4b357b0d2d5c23f394a6f61a5ae357088f61c4b4b357b0d2d5c23f360a6f61a5a3f39488f61a5a3f36050c8cb140d17812f61a5a3f447b0d2d1f9fa447b0d2d1f9f4447ccd2d1f9ca2323a45080480) 0x7b0d2d71ab83604645780480 [] (bq 32 0xf61a5ae35707294dec34b5c68fcc7919627b0d2d71a3f3a43a46038bd8696b8d1f9191d22f5c5ec34b5c68fc8c8e9176e2f61a5ae347e50c8cb13d8696b8d5c223d86d6d2cd5ec34b6026b00c5dec34b5c68fd11ec34b60c8688c8e9174e2f61a5ae347e6c08c8b9717b0d2d71a3f3604645c38bd8696b8d1f9b02322d9c5ec34b5c68fcd813062812f61a5ae347ea6f61a5ae347e7d14dec34b5c68fce529bd8696b8d5c223d8696b8d4d223f47b0d2cd5ec34b5c68fd11ec34b60c868d829bd8696b8d1f959232c4f61a5ae347e4645d0b5717b0d2d809abd8696b8d1f9b02322d1c5ec34b5fa6af61a5ae347e6c08c8b3717b0d2d7cae3447b0d2d71a3f2323a45800480)) 0x7b0d2d71a3f3604c06000480 [] (ns (bq 32 0x1ec34b5c68fce90e91b6e2f61a5ae347e464748da717b0d2d71ab83944646cb8bd8696b8d5c1b023235dc5ec34b5c68fcd8130627b0d2d71ab8394a6f61a5ae347e63c8cb13d8696b8d1f9d21d2355c5ec34b5c68fcd81191a6e2f61a5ae347e6c098314097b0d2d71a3f537b0d2d71a3f3e8a6f61a5ae347e7294dec34b5c6ae111ec34b5c6a9111fa3d86966af61a5ae347e6c14dec34b5c68fcac9191a4e2f61a5ae347e6c08c8d1717b0d2d8b1abd8696b8d1f9b0232341c5ec39c5c68fcd80e919ae2f61a5ae35707288c8cb717b0d2d71a3f2323a463b8bd8696b8d5c1ca232315c5ec34b5c68fcc7919188e2f61a5ae347e6c0980c3717b0d2d71a3f3604c189ec34b5c6ae0e529bd8696b8d1f98f232c4f61a5ae347e748748c2717b0d2d71ab83604646080480) 0x7b0d2d71a3f31e4646d80480 [] (ns (bq 32 0x3d8696b8d1f9191eec4f61a5ae347e748748e9717b0d2d71a3f3604647438bd8696b8d1f9b023239dc5ec34b5c6ae0d81191cce3025ec34b5c68fd4dec34b5c68fcfa29bd8696b8d1f9ca537b0d2d71a3f38ea6f61a5ae357088f61a5b06357b0d2d71a3f360a6f61a5ae347e5648c8e4717b0d2d71a3f36046471b8bd8696b8d1f9b0232389c606bd8696b8d1fa9bd8696b8d1f9ca232385c5ec34b5c68fcd81191bee3025fa134097b0d2d71a3f537b0d2d71a3f3e8a6f61a5ae347e7294dec34b5c68fce3a9bd8696b8d5c223d8696b8d5b223d8696c18d5f00bbd8696b8d1f9b0537b0d2d71a3f2b24646f38bd8696b8d1f9b0232375c5ec34b5c68fcd8130627b0d2d71ab83944646d80480) 0x7b0d2d71a3f2324247480480 [] (bq 7 0x1ec34b5c68fcfa112627b0d2d71a3f36044189ec34b5c68fcfa10f627b0d2d71a3f3a443989ec34b5c68fc8c90d627b0d2d71ab8447b0d2d71a3f23242c7480480))))
noncomputable def U_19 : BT := (ns (ns (bq 32 0x3d86f04cf61b0133d86b04cf61a8133ff177fc2efdc5df68bbe4177c62ef805dec34b267b0d2099ec3465c66af6171ad2357b0b8d689abd85c6994d5ec2e349a8fd11ec34b5c68dd11ec34b5c688d11ec34b5c687111ec3b05c685caca9bd86968fcd8155537b0d2d1f9b02a8a6f61a5a3f36054d4dec34b5c68fca429bd8696b8d1f929232c4f61a5ae347e6c08c314097b0d2d71a3f537b0d2d71a3f36045d89ec39c5c68fcd8116627b0d2d71a3f3604547480480) 0x7b0df571a3f2b24647480480 [] (bq 32 0x7b0b8d6723f2c0a6f61a5ae347e57d4dec34b5c68fcaf29bd8696b8d1f95d537b0d2d71a3f2b8a6f61a8133d8696b8d1f95b537b0d6099ec34b5c68fcad29bd8758d2cd5ec34b64a6af61a5af95c688f61a5ae358288f61a5ae357088f61a5ae356a88f61a5ae354c88f61a5ae354288f61a5ae353488f61a5ae352a88f61a5ae352888f61a5ae352488f61b234b357b0d2d8b1abd8696c04d5ec34b5fa6af61a5aeb357b0d2d741abd8696b9cd5ec3ae267b0e6499ec388267b0e0571a3f2b24647480480)) 0x7b0cfd71a3f2c04647480480 [] (ns (bq 32 0xf61a5ae347e5ed4dec399267b0d2d71a3f2f4a6f61a5ae347e5e54dec34b5c68fcbb29bd8696b8d1f975537b0d2d71a3f2e8a6f61a5ae347e5cd4dec34b5c6ae111ec34b5c68fd11ec3b05c685cb929bd875c4cf61a5ae347e5c54dec34b5c68fcb829bd8696b8d1f96f537b0d2d71a3f2dca6f61a5ae347e5b14dec34b5c68fcb5a9bd8696b8d1f96a537b0d2d71a3f2d2a6f61a5ae347e5a14dec34b5c68fcb3a9bd8696b8d5c223d8696b8d1fa23d8696b8d11966537b0d2d71a3f2caa6f61a5ae347e5854dec34b5c6ae111ec3b0267b0e7099ec389267b0d2d71a3f2c04647480480) 0x7b0d2d71a3f2f84647480480 [] (ns (bq 32 0x3d8696b8d1f9ad537b0d2d71a3f358a6f61a5ae357088f61a5ae347e88f61a5ae346e6ad4dec34b5c68fcd529bd8696b8d1f9a9537b0d2d71a3f34aa6f61a5ae347e6914dec34b5c68fcd0a9bd8696b8d1f9a0537b0d2d71a3f33ea6f61a5ae347e6794dec34b5c68fccca9bd8696b8d1f997537b0d2d71a3f322a6f61a5ae347e6414dec34b5c6ae111ec34b5c68fcc7a9bd8696b8d1f98c537b0d2d71a3f310a6f61a5ae357088f61a5ae347e61d4dec34b5c68fcc329bd8696b8d5c223d8696b8d1f985537b0d2d71a3f308a6f61a5ae347e6014dec34b5c68fcbfa9bd8696b8d1f97e537b0d2d71ab8447b0df571a3f2f84647480480) 0x7b0d2d71a3f35c4647480480 [] (bq 7 0xf61e7933d87604cf61d7133d86c0b8d0ba23d85c68fd03a23d85c68fd031b0537b0d2d71a3f35e4647480480))))
noncomputable def U_20 : BT := (ns (ns (bq 32 0x3d8696c10d5ec3b0267b0eb899ec39c267b0d2d71a37447b0d2d71a36447b0d2d83232447b0d2d71a30447b0d2d71a2f447b0d2d71a2c447b0d2d71a2b447b0d2d8322a447b0d2d75a29447b0d2d71a25447b0d2d71a24447b0d2d831abd8696bacd5ec3b0267b0e7099ec360267b0d2d71a23447b0d2d71a22447b0d2d71a21447b0d2d71a20447b0d2d71a1f447b0d2d71a1e447b0d2d71a1d447b0d2d731abd8696b8d0e223d86c04cf61a5b06357b0d2d75a1a3604647480480) 0x7b0d2d71a383604647480480 [] (bq 32 0xf405de50bb726964cf61a5133d86924cf61a3933d8682b8cd5ec34b5c26af61a5ade357e8d2d6e9abf4696b70d5ec34b5b06af61a5ad6357b0d2d469ab4b5c6a04d5a5ae34fe6ad2d71a7d357b0b8d351abd85c69a4d5ec2e34ce6af6171a66357b0b8d329abd85c6990d5ec34b4ac6af61a5a55357b0d2d28a3f447b0d2d71a3e447b0d2d71a3d447b0d2d71a3c447b0d2d71a3b447b0d2d71a3a447b0d2d71a393604647480480)) 0x7a6d2d71a3f3604647480480 [] (ns (bq 32 0x3d86a24cfb45dec350267b0d3c99ec34e267b0d3499ec34c268262f00c5dff8bbfe177f22efdc5df80bbee177da2efb05df58bbe6177c82ef8c5df08bbe0177be2ef785dee8bbdc177b62ef685dec8bbd8177aad2d71a3f3604647480480) 0x7b0d4971a3f3604647480480 [] (ns (bq 32 0x1ec3b0267b0e7099ec34b5d66af61a5ae9357b0d2d741abf7177b0d2d739abd8696b98d5ec34b5ca6af61a5ae4357b0f3899ec3af267b0eb899ec39b267b0e6899fe0bbd87324cf61bf933d86fa4cf61be133d86f64cf61bb933d86c44cf61b0933d86c04cf61af933d86ba4cf61ae133d86b24cf805dec358267b0d5d71a3f3604647480480) 0x7b0d2d76a3f3604647480480 [] (bq 7 0x3d8696c10d5ec34b6026af61a5aff357b0eb899ec34b5fa6af61a5af0357b0d2d7723f3604647480480))))
noncomputable def U_21 : BT := (ns (ns (bq 32 0xf61a5ae351688f61a5b0651288f61a5b0650e88f61d82e350a88f61a5ae34c288f61a5ae34ba88f61a5ae349688f61a5ae349488f61a5ae349288f61a5ae349088f61a5ae348e88f61a5ae348c88f61a5ae348a88f61a5ae348688f61a5ae348488f61a5ae348288f61a5ae348088fd1ec358357b0f4499ec3b1267b0dc099f236b267b0da499ec367267b0d91a59abd87324cff05dec34b62c6af61a5b09357b0d8099ec358267c0d2d8323f3604647480480) 0x7b0d2d5c28d3604647480480 [] (bq 32 0x7b0d4099ff8bbf7177da2ef905df00bbd8696b8d5c223d8696b8d5ba23d8696b8d5b223d8696b8d5aa23d8696b8d5a223d8696b8d59a23d8696b8d53223d8696b8d52a23d8696b8d52223d8696b8d51223d8696b8d50a23d8696b8d50223d8696b8d4da23f47b0d2cd5ec358267c02ef61a5ae353488f61a5ae353288f61a5ae352a88f61a8133ed177b0d2d71a94447b0d2d71a93447b0d2d739abf7177b0d2d71a923604647480480)) 0x7b0d6171ab83604647480480 [] (ns (bq 32 0x1ec3ac6966af61d8348357b0d2d929abd8696c20d5ec3ae267b0d81831abd8696becd5ec34b5f46af61a5af9357b0d2d7c1abd8760bad71a23d8696c196ca23d8760b8d69223d8696b8d65a23d8696b8d65223d8696bad62223d8696b8d61a23d8696b8d61223d8696c58d5ec399267b0d2d71ac1447b0d2d71ab9447b0d91a59abd8696c58d5ec34b6026af61a5afd357b0d2d759abd8696b9cd5ec3ae267b0e6499ec362267b0d8171ab83604647480480) 0x7b0eb5a5ae33604647480480 [] (ns (bq 32 0x1ec34b5c68fcdea9bd8696b8d1f9bc537b0d2d71ab8447b0e7099ec34b5c68fcdda9bd8696b8d1f9ba537b0d2d71ab8447b0d2d71a94447b0d4099f68bbd8696b8d1f9b9537b0d2d71a3f370a6f61a5ae347e6dd4dec34b5c68fcdb29bd8696b8d5c223d8696b8d1f9b5537b0d2d71ab8447b0d2d71aa1447b0d2d71a3f368a6f61a5ae347e6cd4dec34b5c68fcd929bd8696b8d1f9b1537b0eb1b234b447b0ec1b59abd86c0d2d83223d8760d2d75a241f7b0ec0d6103d875c6b081ec360357b0f3499ec3b7267b0ed9a5ae33604647480480) 0x7b0d2d71ab837a4647480480 [] (bq 7 0x7b0d2d71a3f38ca6f61a5ae357088f61a5ae356a88f61a5ae347e7154dec34b5c68fce229bd8696b8d1f9c3537b0d2d71a3f37c4647480480))))
noncomputable def U_22 : BT := (ns (ns (bq 32 0x1ec34b6026af61a5afd357b0d2d771abd8696bacd5ec34b5ce6af61d7133d87324cf61be933d86c04cf61ac133d86a04cffc5dfb8bbed177cc2ef905df00bbd8696b8cd5ec34b5bc6af61a5ad8357b0d2d46a3f447b0d2d71a37447b0d2d71a23447b0d2d71a1c447b0ec171a17394a6f61a5ae347e7254dec34b5c68fce429bd8696b8d5c223d8696b8d4d223d8696c18d5ec358267c0d2d71a3f38e4647480480) 0x7b0d2d8b23f3944647480480 [] (bq 32 0x7b0d2d71a3f3d8a6f61a5ae347e7ad4dec34b5c6b0511ec34b5c6ae111ec34b62c6af61cc933d8696b8d1f9ea5383a2f025a5ae347e7a54dec34b5c68fcf429bd8696b8d1f9e7537b0d2d71a3f3bea6f61a5ae347e7754dec34b5c68fced29bd8696b8d1f9d5537b0d2d71ab8447b0d2d71a3f3a4a6f61a5ae347e73d4dec34b5c68fce6a9bd8696b8d1f9cc537b0d2d71a3f396a6f61d634b357b0d2d7cae3447b0d2d71ac1447b0d2d71ab8447b0d2d71ab5447b0d2d71aa6447b0d2d71aa1447b0d2d71a9a447b0d2d71a94447b0d2d71a92447b0d91a5a3f3944647480480)) 0x7b0d2d71a3f3da4647480480 [] (ns (bq 32 0xf61a5ae352488f61b234b357b0d2d8b1abd8696c04d5ec34b5fa6af61a5aeb357b0d2d739abd875c4cf61cc933d86fa4cf61b0133d86b04cf61a8133ff177ee2efc05df68bbe4177c02ef61a5933d868eb8d1fa23d8696b8d1ba23d8696b8d1b223d8696b8d11a23d8696b8d0e223d8760b8d0b9f4537b0d2d71a3f3e6a6f61a5ae347e7c94dec34b5c68fcf8a9bd8696b8d1f9ef537b0d2d71ab8447b0d2d71a3f3dc4647480480) 0x7b0d2d71a943e84647480480 [] (ns (bq 32 0x1025ec34b5c68714e04bd8696c191210409696b8d0d29c097b0ec171a23d8686b8d1fa17537b0d2d71a3f420a7025a5ae347e8214dec34b5c68fd0229bd8696b8d1fa03537b0d2d71ab8447b0d2d71a3f404a6f61a5ae347e8054dec34b5c68fd0029bd8696b8d1f9ff537b0d2d71a3f3fca6f61a5ae347e7f14dec34b5c68fcfda9bd8696b8d5c223d8696b8d1f9fa537b0d2d71a3f3f2a6f61a5ae347e7e14dec34b5c68fcfba9bd8696b8d1f9f6537b0d2d71a3f3eaa6f61d634b357b0d2d7cae3447b0d2d71ac1447b0d2d71ab8447b0d2d71ab5447b0d2d71aa6447b0d2d71aa1447b0d2d71a9a3e84647480480) 0x812f61a5ae34464647480480 [] (bq 7 0x204bd85c69951fa9c097b0d2d71a3853812f61a5ae346ea70745e04bd8696b8d1b29c20812d2d71a2e53841025a5ae34524647480480))))
noncomputable def U_23 : BT := (ns (ns (bq 32 0xf61c2133d86cc4cf61b2b4b35812f61a51ac1d1782c2f025ec133d8696d1cd6130bc257b04cf61c7933d86d64cf61a5b43357b0d2d9e1abd8696cecd5ec34b6666af61a5b32357b0d2d979abd8696cb4d5ec3ae267b0d2d961abd8696c90d5ec34b6426af61a5b1d35806d2d831abd8696bf971a24097b0d2d70a240d17812f61a5ade44812fd1a5add447b0d0d71a74447b0d2d71a7347e4647480480) 0x7b0e15a5ae347e4647480480 [] (bq 32 0x10445e078bc0d178182f02c5e050bc09178102f01c5e030bc05178082f00c5df48bbe87b04cf61eb133d878a4cf61e1133d87824cfd05dec3c0267b0ef099ec3ab267b0ea099ec3a7267b0e6099ec39526812e5099ec392267b0e4499ec38d267b0e2da5ae347e4647480480)) 0x834f61a5ae347e4647480480 [] (ns (bq 32 0x204bd875c6b025ec39a35812f61cc9ac097b0df4d604bd86c06b025ec35835812f61a81ac22178402f07c5e0a409268410109a04bff26808ff09a04bfb26812fdc9a04bf52683a2f0345e048bc047e84d025f9934097e44d0445e04bed26812f909a050bc097c04d0785e0e8bc1c17836f61a5ae347e4647480480) 0x812f61a5ae747e4647480480 [] (ns (bq 32 0xf61d638b69689025ec34b5f2b8d4e10409696b8d6229c097b0d2d71ac1538410249a04bf42683a2f0345e048bc047b04cf61e0133d8716d2cd5ec34b6866af61a5b32357b0d2d962e3570a7025ec34b5c6ad54e04bd8696b8d5329c097b0d2d71aa153812f61a5ae3534a7025ec34b5c6a514e04bd8696b8d4929c097b0d2d71a4253812fd1b59ac097b04cf61c5b6469689025fa34b63289025ec34b62c89025fa34b60c89025ec34b60289025ec34b357b0d2d962fd44812f61a5aeb47e4647480480) 0x812f61d634b5c64647480480 [] (bq 7 0xf61a5ae347e7294dec34b5c68fcdaa9bd8696b8d5c223d8696b8d1f9b0537b0d2d71a3f2b246d89ec34b5c68fcd811a62841025d834b5c64647480480))))
noncomputable def U_24 : BT := (ns (ns (bq 32 0x7b0d2d71a3f3e8a6f61a5ae347e7294dec34b5c68fce3a9bd8696b8d5c223d8696b8d4d223f47b0d2cd5ec358267c02ef61a5ae347e6c14dec34b5c68fcac930627b0d2d71a3f3604bd89ec34b5c68fcd812e627b0d2d71a3f3e84ad89ec34b5c68fcd8129627b0d2d71a3f36049189ec34b5c68fce529bd8696b8d1f9b0246c5025ec34b5c68fd4dec34b5c68fcfa29bd8696b8d1f9ca537b0d2d71ab8447b0d2d71a3f360a6f61a5ae347e56491313d8696b8d1f9b0537b0d2d71a3f2b248189ec34b5c68fcd811f627b0d2d71a3f360a6f61a5ae347e5648f313d8696b8d1f9b023ac4f61a5ae347e6c08e314097b0d2d71a3f537b0d2d71a3f3ea46c7480480) 0x7b0d2d71a3f3f44c07480480 [] (bq 32 0x7b0d2d71abe447b0d2d7e9abd875c4cf61a5ae357a88f61a5ae35208fd4dec34b5c6af50ba9bd8696b8d1fa0d537b0d2d71a3f3aaa6f61a5ae357088f61a5ae347e7494dec34b5c68fce8a9bd8696b8d1f9d0537b0e7171a3f3766c189ec34b5c68fce91a2627b0d2d71a3f3a463d89ec34b5c68fce917c627b0d2d71a3f3aa5c989ec39c5c68fcfa29bd8696b8d1f9d2537b0e7171a3f36058189ec396696b8d11ec34b5c6af51fa9bd8696b8d5c223d8696b8d1f9d2537b0d2d71a3f3a056589ec34b5c68fce9158627b0d2d71a3f36053589ec34b5c68fce929bd8696b8d60a23d8696c58d5ec3995c68fcd814362812f61a5ae347e4c07480480)) 0x7b0d2d71ac047e6c07480480 [] (ns (bq 32 0x3d8696b8d38223d8696b8d30223d8696b8d2d223d8696b8d2ba23d8696b8d1fa3f537b0d2d71a3f452a6f61a5ae347e8694dec34b5c68fd0ba9bd8696b8d1fa0a537b0d2d71a3f3e8a6f61a5ae347e7754dec34b5c68fce91d2627b0d2d71a3f3a473989ec396696b8d11ec34b5c6af51fa9bd8696b8d1f9d2394c4f61ce34b5c688f61a5ae35888fcdeb13d8738d2d71a23d8696b8d6223f376c4f61d6396696b8d4e103d86966af61a5b065c6af54dec396696b8d11ec34b5c6af55c29bd872cd91a5a24157b0e70d5ec3cb267b0e6099ec3966966af61ce346357b0d2d7aae347e6c07480480) 0x7b0d2d71a7447e7487480480 [] (ns (bq 32 0x1ec39c5c68fd0b9f4627b0ec1a5ae347e7558a128bc20178382f0585e048bc04177f82efd05dec3d8267b0f4899ec3c6267b0ec099ec39c267b0e3c99ec389267b0dac99ec368267b0d2da59abd8696cfcd5ec34b6746af61a5b31357b0d2d931abd8696c64d5ec34b6206af61a5b06357b0d2d71ae3447b0d2d71adb447b0d2d71ace447b0d2d71ac4447b0d2d71ab847e7487480480) 0x7b0d2d71ac442e7d07480480 [] (bq 7 0x1ec3966966af61a5b12357b0d2d7b2e3447b0d2d71ac4447b0d2d71abf447b0d2d71abd447b0d2d71a9147e7d07480480))))
noncomputable def U_25 : BT := (ns (ns (bq 32 0xf61a5ae347e7294dec34b5c6ae111ec37d267b0d2d71a3f360a6f61a5ae347e5648c8ee717b0d2d71a3f360a6f61a5ae347e5648c8ed717b0d2d71a3f360a6f61a5ae347e5648c8ec717b0d2d71a3f36046475b8bd8696b8d1f9b02323a9c60ebd87386b025ec39835812f6099ec3a872c6af61cb38b69688f61cc34b686b8d4e0ebd8696b8d6229c097b0d2d71ac053812f61a59abd8696cf0d5ec34b658b8d5ea3f627b0e71a5ae3447b0d2d71ac447e7e98a103d86966af61a5b065c6b114dec39c696b8d11ec34b5c6b115c29c257b0e70d5ec39c71e6af61ce36b357b0f3da5ae347e7d07480480) 0x7b0d2d71a3f3e84647700480 [] (bq 32 0x1ec34b5c68fcd81191fce2f61a5ae347e6c08c8fd71812f61a5ae347ea6f61a5ae347e7d14dec34b5c68fce629bd8696b8d1f9ca537b0d2d71a3f372a6f61a5ae357288f61a5ae357088f61a5ae352888f61a8133ed177b0d2d71a3f360a6f61a5ae347e5648c8fb717b0d2d71a3f3604647d38bd8696b8d1f9b02323e5c5ec34b5c68fcd81191f0e2f61a5ae347e6c08c8f7717b0d2d71a3f3604647ab8bd8696b8d1f9b0244c5025ec34b5c68fd4dec34b5c68fcfa29bd8696b8d5c223d8696b8d1f9ca537b0d2d71ab8447fe2ef61a5ae347e6c14dec34b5c68fcac9191e2e2f61a5ae347e6c14dec34b5c68fcac9191e0e2f61a5ae347e6c08c8ef71812f61a5ae347e4647700480)) 0x7b0d2d71a3f2b24647f80480 [] (ns (bq 32 0x3fc177b0d2d71a3f360a6f61a5ae347e564a1b13d8696b8d1f9b0260c4f61a5ae35707294dfe34b5c6ae0d829bd8696b8d1f98f232439c5ec34b5c6ae0d8119218e2f61a5ae347e7288c907717b0d2d71a3f3e8a6f61a5ae347e6c08c905717b0d2d71a3f3604648138bd8738d2d71a23d8696b8d6223f360c5025ec34b5c68fd4dec34b5c68fcfa29bd8696b8d1f9cd537b0d2d71a3f394a6f61a5ae347e6ed4dec34b5c6ae111ec34b5c68fcd829bd8696b8d1f959232405c5ec34b5c68fcd8119200e2f61ce34b5c688f61a5ae35888fcd8314097b0d2d71a3f537b0d2d71a3f3e8a6f61a5ae347e7354dec34b5c68fce529bd8696b8d1f9bd537b0d2d71ab8447b0d2d71a3f3604647f80480) 0x7b0e6571a3f36050c8700480 [] (ns (bq 32 0xf61a5ae347e5649cb13d8696b8d1f9b0270c5025ec34b5c68fd4dec34b5c68fcfd29bd8696b8d1f9f4537b0d2d71a3f394a6f61a5ae347e71d4dec34b5c6ae111ec34b5c6a6911fa3d86966af61ac133e0177b0d2d71a3f360a6f61a5ae347e56498313d8696b8d1f9b025ac4f61a5ae35706c08db13d8696b8d5c1ca537b0d2d71a3f31e4648cb8bd8696b8d1f9b0286459c5ec34b5c68fcd8143226e3025ec34b5c68fd4dec34b5c68fcd8143224e2f61a5ae347e6c0a1911717b0d2d71a3f36050c87b8c097b0d2d71a3f537b0d2d71a3f3f4a6f61a5ae347e7d14dec34b5c68fcf529bd8696b8d1f9ca537b0d2d71ac1447b0d2d71ab8447b0d2d8b23f36050c8700480) 0x7b0d2d71a3f3604e48c80480 [] (bq 7 0x3d8696b8d1f9ea537b0d2d71a3f394a6f61a5ae359688f61a5ae358288f61a5ae357088f61a5b16357b0e6571a3f3604e48c80480))))
noncomputable def U_26 : BT := (ns (ns (bq 32 0xfb85df68bbe4177c02ef61a5ae3357b0d2d6b1abd85c69951fa23d8696b8d1ba23d8696b8d11a23d8696c190d223d8760b8d0b9b0537b0d2d71a3f356a6f61a5ae347e63d4dec34b5c68fcc329bd8696b8d1f985537b0d2d71a3f2f8a6f61a5ae347e5c94dec34b5c68fcb329bd8696b8d1f960537b0d2d71ab8447b0d2d71a3f2b250d89ec34b5c68fcd8142627b0d2d71a3f36050589ec34b5c68fcd813f627b0d2d71a3f3604f989ec34b5c68fcd813d627b0d2d71a3f3604f18a04bd8696b8d1fa9bd8696b8d1f9b0276c4f61a5ae347e6c09d314097b0d2d71a3f537b0d2d71a3f3ee4e48c80480) 0x7eed2d71a3f36050c8c80480 [] (bq 32 0x3d8696b8d1f9be537b0d2d71a3f37aa6f61a5ae347e6ed4dec34b5c68fcdca9bd8696b8d1f9b5537b0d2d71a3f368a6f61d634b357b0d2d7cae3447b0d2d71aca447b0d2d71ac1447b0d2d71ab8447b0d2d71ab5447b0d2d71aa6447b0d2d71aa1447b0d2d71a9b447b0d2d71a9a447b0d2d71a94447b0d2d71a92447b0d91a59abd8696c58d5ec34b6026af61a5afd357b0d2d759abd8696b9cd5ec3ae267b0e6499ec37d267b0d8099ec359267b0d6099ec350267fed2d71a3f36050c8c80480)) 0x7b0d2d71a3f38a50c8c80480 [] (ns (bq 32 0x1ec34b5c68fcc7958627b0d2d71ab836054589ec34b5c6ae0d8150627b0d2d71a3f36052d89ec34b5c68fcd8146627b0d2d71a3f3605118a04bd8696b8d5c29c208124d025fa1341e1783a2f0345e048bc047b04cf61e0133d8716d2cd5ec34b6866af61a5b2c5c68fd4dec34b5c68fd0129bd8696b8d5c223d8696b8d1f9fa537b0d2d71a3f3eca6f61a5ae357088f61a5ae347e7d14dec34b5c68fcf729bd8696b8d1f9ea537b0d2d71a3f3baa6f61a5ae347e7494dec34b5c68fce5a9bd8696b8d5c223d8696b8d1f9ca537b0d2d71a3f38e50c8c80480) 0x7b0d2d71a3f2c25648c80480 [] (ns (bq 32 0x3d8696b8d30223d8696b8d2e223d8696b8d2d223d8696b8d1fa3f537b0d2d71a3f452a6f61a5ae347e8694dec34b5c68fd0ba9bd8696b8d1fa0a537b0d2d71a3f3e8a6f61a5ae347e7754dec34b5c68fce929bd8696b8d1f9ca537b0d2d71ab8447b0d2d71a3f360a6f61a5ae347e6894dec34b5c68fcc798f627b0d2d71a3f36062989ec34b5c68fcc7989627b0d2d71a3f31e61589ec34b5c68fcc817c627b0d2d71a3f3225c989ec34b5c68fcd8161627b0d2d71a3f32e58189fe3d8696b8d5c29bd8706d2d71a23d8696b8d5423f537b0d2d71a3f3c8a6f61a5ae347e7754dec34b5c6ae0e529bd8696b8d5c223d8696b8d1f98f537b0d2d71a3f3145648c80480) 0x7b0d2d71a7047e63c8c80480 [] (bq 7 0xf61a5b06357b0d2d71ae3447b0d2d71adb447b0d2d71ace447b0d2d71ac4447b0d2d71ab8447b0d2d71a7447e63c8c80480))))
noncomputable def U_27 : BT := (ns (ns (bq 32 0x7b0d2d71a3f36066d89ec34b5c68fcd819a627b0d2d71a3f3e8a6f61a5ae347e6c0cbb13d8696b8d1f9b0326c4f61d834b5c68fd4dec34b5c68fcd8191627b0e71a5ae347ea6f61a5ae347e6c0c831425178402f0585e058bc09178082eff05dfa0bbd87b04cf61e3133d87744cf61d8133d87384cf61c7933d87124cf61b5933d86d04cf61a5b4b357b0d2d9f9abd8696cc4d5ec34b6526af61a5b26357b0d2d8cae347e63c8c80480) 0x7b0d2d71ab83946888c80480 [] (bq 32 0x3d8696b8d64223e0696b8d5c223d8696b8d58223d8696b8d55223d8696bf4d5ec3ae267b0d2d71aa8447c0d2d71a9a447b0d2d71a98447b0d2d71a8e447b0d2d71a8847ea6f61a5ae35708b54dec34b5c6aa10ba9bd8696b8d5c214537b0d2d71ab841ea6f61a5ae347e8314dec34b5c6ae10129bd8696b8d5c1fa537b0d2d71a3f3cca6f61a5ae357088f61a5ae347e7914dec34b5c68fcf129bd8696b8d1f9e1537b0d2d71a3f3baa6f61a5ae357088f61a5ae353488f61ac2e347e7294dec34b5c6ae111ec34b5c6a6911ec3585c68fce3a9bd8696b8d5c1c2537b0d2d71ab836a6c08c80480)) 0x7b0d2d71ac947e6c08c80480 [] (ns (bq 32 0xf61db933d8758e0da5ae35384aff099fe3f4268302f0345dfe0bbfb177c42ef81ec133d8706d2cd5ec34b61cb8d11ec34b5c6b715c29c207b0d2cd5ec34b60cb8d11ec34b5c6ae15429bfc177c0f61a5ae3534a6f61c1b6469688ff05df03d86b06af61da133d87464cf61d0933e07124cf61c3133d870a4cf61c1933e06b04cf61aa34b357b0d2d792e3447b0d2d71ad347e6c08c80480) 0x7b0d2d71ab847e6d48c80480 [] (ns (bq 32 0x1ec34b5c6ae12c29bd8712dacd5ec3b9267b0e9499ec389267b0e0c99ec3586966af61a5b13357b0d2d79ae3447b0d2d71ad5447b0d2d71acc447b0d2d71ab8447b0d2d71aad447b0d2d71aa8447b0d2d71a9a447b0d2d71a8f447b0d2d71a89447b0d2d71a5b47ea6f61a5ae35708a54dec34b5c6ae10d29bd8696b8d5c217537b0d2d71ab8414a6f61a5ae35707e94dec34b5c6ae0fa29bd8696b8d1f9e4537b0d2d71ab839472989ec389267b0d61a5ae3447b0d2d71ab8447b0d2d71a9a47e71d89ec34b5c6ae0e51c0627b0e25a5ae347e6d48c80480) 0x7b0d2d71ab84b47288c80480 [] (bq 7 0x3d8696b8d62223d8696b8d5c2b8537b0d2d71ab854ea6f61a5ae3570a254dec34b5c6ae142a9bd8696b8d5c274537b0d2d71ab84e07288c80480))))
noncomputable def U_28 : BT := (ns (ns (bq 32 0x3d8696b8d1f9f4537b0d2d71a3f3dc79189ec34b5c68fcee9d26284a2f0845e100bc161781a2f0245dfe0bbf4177b0f6099ec3c7267b0f1899ec3b9267b0ec099ec39c267b0e4c99ec38f267b0e2499ec36b267b0d2da59abd8696cfcd5ec34b66e6af61a5b31357b0d2d8c9abd8696c44d5ec34b6206af61a5b06357b0d2d71ae3447b0d2d71adb447b0d2d71ace5707288c80480) 0x7b0d2d71a3f3f07908c80480 [] (bq 32 0x7b0d2d71a3f3604c09638bd8696b8d1f9b02864adc5ec34b5c68fcd8144627b0d2d71a3f36050c9138bd8712d2d71a23d8696b8d5c23f360c4f61a5ae347e6c0a191b7181b0249a068bc097f8f61a5ae3570c5035ec38935812f61c29ac097b04cf61c9133d8716e0da5a23d870ad2da1ae35381af61a5ae3570a7025ec34b5c6aa94e04bd86966af61a5b33357b0d2d962e35508fd89ec389696b8d11ec34b5c6ae11fa02627b0e9499ec389696b8d11ec34b5c6b3111ec34b5c6ae11f9fa627f8f61a5ae3570a6f61c1b4b5c688f61a5ae35508fd4dec34b5c6ae0fd1f462812f61a5ae347e7908c80480)) 0x7b0d2d71a3f3604c09800480 [] (ns (bq 32 0xf61ac133d8696d2cd5ec34b67e6af61a5b31357b0d2d8c9abd8696c40d5ec34b60c6af61a5ae35c688f61a5ae35b688f61a5ae359c88f61a5ae358e88f61a5ae358888f61a5ae357088f61a5ae353488f61a5ae350088f61a5ae34e888f61a5ae34e088f61a5ae34da88f61a5ae34b488f61a5ae347e8fd4dec34b5c68fd14a9bd8696b8d1fa1a537b0d2d71a3f42ea6f61a5ae347e8294dec34b5c68fcfd29bd8696b8d1f9f4537b0d2d71a3f394a6f61a5ae347e71d4dec34b5c68fcd81b0627b0d2d71a3f36068989ec34b5c68fcd8159627b0d2d71a3f36050c9800480) 0x7b0dada5ae347e6c09800480 [] (ns (bq 32 0xf61a5af65c688f61a5ae358888f61a5ae358288f61a5ae357e88f61a5ae357a88f61a5ae357888f61a5ae352288f61ce2e34e88fd4dec34b5c6b1111ec39c5c68fd0ba9bd8696b8d1f9d2360c4f61ce34b5c68fcbe313d8738d2cd5ec34b632b8d11ec34b5c6b111fa9bd8696b8d1f9d22b2c4f61a5ae347e6c0a39437184a2f0805e0b8bc16178122eff05dfa0bbe0177b0f6099ec3c6267b0ec099ec3a0267b0e7099ec38f267b0e25a5ae347e6c09800480) 0x7b0d2d892e347e6c0a180480 [] (bq 7 0x3d872c4cf61ca34b357b0d2d8d1abd8696c64d5ec34b62e6af61a5b16357b0d2d8aae347e6c0a180480))))
noncomputable def U_29 : BT := (ns (bq 32 0x7b0e59c1b4b5c6a6f61a5ae3592af54dec34b5c6af55423f627b0d2d71a3f3ba748d838bd8696b8d1f9d236063dc5ec34b5c68fcee9d2627b0d2d71a3f3a463cacb8c097b0e71a5a24097b0d2d8cae353812f61a5ae35888fd89ec39c6966af61a5b195c688f61a5ae35888fcfd313d8738d2cd5ec34b632b8d11ec34b5c6b111f9f4627b0e71a59abd8696c6571a23d8696b8d6223f394c5081ec34b357b0d2d832e3588a6f61ce34b357b0d2d8cae3447b0d2d71ac4570a6fd1ec34b63289095ec39c357b0e71c79abd8738dacd5ec3d4267b0f4899ec3cf267b0e71a5ae347e6c0a180480) 0x7b0e8dcb34b5c68fcd800480 [] (bq 32 0x7b0d2d71ab836046589ec39c5c68fcd80e9072e2f61a5ae35706c08c834717b0d2d71ab836046419b8bd8696b8d1f9b0232c4f6171a3f3604647482f717b0b8d1f9b02323a416b8bd8696b8d3823f360c4f61a5ae347e6c08c824717b0d2d71a5a47ea6f61a5ae347e6c08c821717b0d2d71ab844712d2d719ab4b5c6ae11fa234b5c68fce51b053696b8d1f9b028646589a5ae347e6c08c90762812d2d71a3f44696b8d1f9f444696b8d1f9ca44696b8d5c1abf46964ce705da5ae347e6c111a5ae347e5648c8e962696b8d1f9b023236d89a5ae347e6c08c88a03ce2f61a5a3f36046474818717b0d2d71a3f2323a589a5ae347e4647481e02ce2f61a5ae347e46474810717b0d2d1f9b02323a40780580))
noncomputable def U_30 : BT := (ns (bq 32 0x1ec34b47e7b911ec34b47e72911ec34b5706af61ce133d86968fcd8223d86968fcac9191d2c4f61a5a3f3604646db13d86968fc8c8e913ac4f61a5a3f36046445072717b0d2d71a7047ea6f61a5ae347e46474862717b0d2d71a7447e46589ec34b5c68fc8c8e90bee2f61a5ae347e46474856717b0d2d71ab8447b0e25719abd85c6ae0d5ec2e34e88fcd829bd85c68fcd8143232c4f6171a7047e6c14e04bd8267b0cc571a3f447b0b8d1fa02447b0b8d1f9f4447b0b8d1f9ca447b0b8d5c1abd85c68fcd8223d85c68fcac9191d2c4f6171a3f3604646db13d85c68fc8c8e913ac4f6171a3f36046445053717b0d2d71a3f3604641f80580) 0x7b0d2d1f9f42323a43900580 [] (bq 9 0xf61c4b4b357b0d2d5c1abd86969d11fa23d86968fcf2223d86968fce51b0537b0d2d1f9b02864658a04bd86966af61a5b31357b0d2d2d23f2323a43900580))
noncomputable def U_31 : BT := (ns (bq 32 0x3d8696b8d1f9b0232245c5ec34b5c69c11f9b0627b0d2d71a3f3604c18a04bd86966af61a5b315c688f61a5ae34b48fd4dec34b5c68fcfa29bd8696b8d1f9ca537b0d2d71a3f38ea6f61a5ae357088f61a5ae353488fd1ec34b357b0d2d831abd86b04cf805dec34b5c68fd11ec34b5c6828d829bd8696b8d1f959232c4f61a5ae347e88f61a5a3f3604644e88a717b0d2d71a3f36046444b8bd8696b8d5c1b0232c4f61a5ae358888f61ce2e347e6c074887717b0d2d71ab83604644238bd8696b8d5c1b0232c4f61ce2e347e6c074882717b0d2d71a3f2323a44038bd8696b8d5c223d8696b8d1f9b0232c4f61a5ae336046474877717b0d2d719b02323a43a80580) 0x7b0d2d71a3f3604644a00580 [] (bq 9 0xf61a5ae34e08fd4dec34b5c68fca3a9bd8696b8d5c223d8696b8d4f223d86b44cf905dec34b5c68fd11ec34b5c68288c8e9627b0d2d71a3f23236c4e80580))
noncomputable def U_32 : BT := (ns (bq 32 0x1ec34b5c68fcd80e919ee2f61c4b4b5c68fcd8313d8696b8d1f9b01d2339c5ec34b5c68fcd80e919ae2f61a5ae35708fcd8313d8696b8d5c1b0232c4f61a5ae357088f61a5ae347e6c0748cb717b0d2d71a3f3603a464b8bd8696b8d1f9b01d2321c5ec34b5c68fcd8143627b0d2d71ab83604646138bd8696b8d1f9b0286c4f61a5ae35706c08c8c0717b0d2d71a3f2323a45d38bd8696b8d1f9b02322d5c5ec34b5c68fd11ec34b5c6828d8119148e2f61a5ae347e88f61a5a3f3946c08cb13d8696b8d1fa23d86968fce5223d86968fcd81191d2285c5ec34b5c68fd11ec34b47e7d111ec34b47e6c08c8e913ce2f61c4b4b5c688f61a5ae357088f61a5ae34e88fd4dec34b5c68fce529bd8696b8d5c1b0537b0d2d71a3f2864644e80580) 0x7b0d2d98ae347e3a46780580 [] (bq 9 0x7b0d2d869abd87104d0585dec34b5c68fd11ec34b5c6828d829bd8696b8d1f95923236dc5ec34b5c6ae0d81191b2e2f61a5ae35706c08c8d5717b0d2d71a3f3604646900580))
noncomputable def U_33 : BT := (ns (bq 32 0xf61a5933d867eb8cd5ec2e359c8fd11ec34b5c6828aca9bd85c68fcd8151537b0b8d1f9b02a0a6f61a5ae347e51c8cb13d8696b8d1f9b022cc4f61a5ae347e6c089b13f47b0d2cd5ec34b5c68fcd810f627b0d2d71a3f3e843989ec34b5c68fc8c90c627b0d2d71a3f23242989ec34b5c68fc8c9081d2e2f61a5ae347e6c08c8e6717b0d2d71a3f36046472b8bd8696b8d1f9b0232391c604bd8696b8d1fa9bd8696b8d1f9b0232385c5ec34b5c68fcd81191c0e2fd1ec34b357b0d2d71a3f3604646f38bd8696b8d3823f360c5025ec34b357b0d2d98ae3447b0d2d71a5a47ea6f61a5ae347e7d14dec34b5c68fce529bd8696b8d1f9c5537b0d2d71ab8447b0d2d71ab53604646d80580) 0x7b0e2571a3f2b24647480580 [] (bq 9 0x1ec34b5c68fcb929bd8696b8d1fa23d8696b8d0516d537b0d2d71a3f2cca6f61a5ae347e5814dec34b5c6b1111ec34b5c6ae111ec3b0267b0e7171a3f2b24647480580))
noncomputable def U_34 : BT := (ns (bq 32 0xf605ddf0bb94177142ee09a5933d86904cf61a2933d8686b8cd5ec389267b0d2d6a9abd8696a30d5ec2e34ca6af6171a6347e88f61a5ae346e88f61a5ae346488f61a5ae345c88f61a5ae344688f61a5ae343888f61a5b0643488f61a5ae343288f61d82e342e88f61a5ae342688f61a5ae341e88f61a5ae34146c14dec34b5c68fcd5a9bf47b0d2cd5ec34b5c68fcd1a9c09696b8d1f9a2537b0d2d71a3f31ea6f61c4933d8696b8d1f985537b0e7171a3f2f84647480580) 0x7c0d2d71a3f3604647480580 [] (bq 9 0x1ec358267b0d409a0a8bc14177fe2efec5dfb8bbed177c8d2d71a3f3604647480580))
noncomputable def U_35 : BT := (ns (bq 32 0x1ec34b5c6a5d11ec34b5c6a5111ec34b5c6a4911fa3d87386afd1ec3893582cfd09a070bbf47b04cf61df933d86c8d2cd5ec34b62c6af61a5b0d357b0d2d859abd8696c04d5ec34b5fa6af61a5aeb357b0d2d751abd8696b9cd5ec3ae267b0e9499ec39c267b0e6499ce394267b0e2499ec38826712e0899ec381267b0e0099ec37d267b0de899ec379267b0d8171a3f3604647480580) 0x7b0d2d71a9a3604647480580 [] (bq 9 0xf61a5ae358888f61a5ae358288fd1ec34b357b0d2d71ab8447b0d2d71ab5447b0d2d71aa6447b0d2d71aa3447b0d2d71aa1447b0d2d71a9e3604647480580))
noncomputable def U_36 : BT := (ns (bq 32 0x3d8696b8d2d223d8696b8d2c223d8696b8d28223d8696b8d27a23d8696b8d26a3f53812f61a5ae345ca7025ec34b357b0d2d98ae3414a6f61a5ae347e8094dec34b5c68fcfd29bd8696b8d5c223f47b0d2cd5ec34b5c68fd11ec34b5c6828fa29bd8696b8d1f9ee537b0d2d71a3f3d4a6f61a5ae347e7494dec34b5c6b1111ec34b5c6ae111ec34b5c68fd11ec34b5c6828e529bd8696b8d1f9c7537b0d2d71a3f38aa6f61a5ae347e6f54dec34b5c68fcdda9bd8696b8d1f9b9537b0d2d71a3f36aa6f61a5ae347e6d14dec3ac6966af61a5b30357b0d2d7cae3447b0d2d71acc3604647480580) 0x7b0e2571a5a47e4647480580 [] (bq 9 0x1ec34b5c6b7511ec34b5c6a7911ec34b6626af61a5ae351888f61a5ae34fc88f61a5ae34c088f61a5ae34be88fd1ec34b357b0e7171a5a47e4647480580))
noncomputable def U_37 : BT := (ns (bq 32 0xf61a5ae347e6c08db14097b0d2d71ac453812f61a59abd8696cdcd5ec34b662b8d5c29bd8696b8d62223d8696b8d5c25a537e8f61a5b3144812f61ce1ac097b0e24d61040926812fd09a120bc1d1781a2f0245e020bbf5177c8f6099ec3c0267b0e2da59ac097b04cf61a5b43357b0d2d9e9abd8696cdcd5ec34b6626af61a5b2e357b0d2d961abd8696c98d5ec34b6446af61a5b1e357b0d2d89ae347e4647480580) 0x7b0d2d71a3f3604887480580 [] (bq 9 0xf61a5ae34e08294dec39c5c68fcfa29bd8696b8d1f9d2360c4f61a5ae34e08fd4dec34b5c68fce9159627b0d2d71a3f36051d89ec34b5c6b1111ec39c5c68fcd8143627b0d2d71a3f3604c07480580))
noncomputable def U_38 : BT := (ns (bq 32 0x7b0d2d71a3f36050189ec34b5c68fcd8139627b0d2d71a3f3604dd89ec34b5c68fcd8130627b0d2d71ab83604648cb8bd8696b8d1f9b0286c4f61a5ae35706c08c90e717b0d2d71a3f3604648638bd8696b8d1f9b023241dc5ec34b5c68fcd8119202e2f61a5ae347e6c08c8ff717b0d2d71a3f3604647db8bd8696b8d1f9b02323c5c5ec34b5c68fcd81191dce3025ec34b357b0d2d98ae34e0a6f61a5ae34e09691fb13d8738d2cd5ec34b632b8d11ec34b5c6b1111ec34b5c69c11f9f4627b0d2d71a7047e7298a0b3d8696b8d6229bd8696b8d62223d8696b8d5c2705382cf61ce1abd872cd2cd5ec34b62eb8d11ec34b5c6af511ec39c267b0d2d71a70447b0b8d3826347e6c07480580) 0x7b0d2d71a3f2b250c8c80580 [] (bq 9 0xf61a5b315c688f61a5ae34b48fd4dec34b5c68fcfd29bd8696b8d1f9f4537b0d2d71a3f394a6f61a5ae357088fd1ec34b357b0d2d71a3f447b0d2d71a0a36050c8c80580))
noncomputable def U_39 : BT := (ns (bq 32 0x1ec34b5c69b111ec2e34e899511ec34b5c696111ec34b5c69491fa9bd8696b8d5c229537b0d2d71a74438a6f61a5ae35708694dec34b5c6ae10ba9bd8712d2d71a23d8696b8d5c223d8696b8d3a20a537b0d2d71a3f3f4a6f61a5ae35707d14dec34b5c68fcf229bd8696b8d5c223f47b0d2cd5ec39c267b0d2d71a3f394a6f61a5ae347e71d4dec34b5c68fce2a9bd8696b8d1f9c2537b0d2d71a3f380a6f61a5ae35706c0d8313d8696b8d1f9ca537b0d2d71ab836068989ec34b5c68fcd818f627b0e25a5ae347e61589ec389696b8d11ec34b5c6ae111ec34b5c69d11fa9bd8696b8d5c1b0537b0d2d71a3f31e5648c80580) 0x7b0d2d71a7247e6c08c80580 [] (bq 9 0xf61a5ae351e88f61a5ae351288f61a5ae350088f61a5ae34f688f61a5ae34ea88fd1ec34b357b0e7099ec389267b0d2d71a7447e6c08c80580))
noncomputable def U_40 : BT := (ns (bq 32 0x7b0d2d71ab8570a6f61a5ae3570a9d4dec34b5c6ae144a9bd8696b8d5c285537b0d2d71ac4447b0d2d71ab84e8a6f61a5ae35709c14dec34b5c6ae12d29bf47b0e25a5a23d87ae4cf61ea133d87724cf61d2933d87264cf61c4933d87104cf61c1933d817712e0899ec36f267b0d61a59abd8696cdcd5ec34b5e6b8d11ec3896966af61a5ae35aa88f61a5ae359888fd1ec34b357b0d2d71ab8447b0d2d71ab5447b0d2d71aad447b0d2d71aa8447b0d2d71aa747e6c08c80580) 0x7b0d2d71ac45706c08c80580 [] (bq 9 0xf61a5b31357b0d2d8c9abd8696c44d5ec34b6206af61a5b06357b0d2d71ae3447b0d2d71adb447b0d2d71ace447b0d2d71acc5706c08c80580))
noncomputable def U_41 : BT := (ns (bq 32 0x7b0d2d98ae34e8a6f61c4b4b5c688f61a5ae357088f61a5ae34e89691fb13d8712d2d71a23d8696b8d5c223d8696b8d3a23f537b0d2d71a3f3f47d189ec38f267b0e25a59abd8696cc571a23d8696b8d5c223d8696b8d3a223d8696b8d2d23f537b0d2d71a3f3e87298a128bc21178402f0585e048bbfc177e82ef61ec133d878c4cf61dc933d87604cf61ce133d871e4cf61c4933d86d64cf61a5b4b357b0d2d9fae35706c08c80580) 0x812f61a5ae34e88fc8c80580 [] (bq 9 0x3d8696c6571a23d8696b8d62223d8696b8d3823f36050dc604bd8712d2d11ec3896966af61a5b37662b8d4e04bd86966af61a5b37357b0d2d98ae35708fc8c80580))
noncomputable def U_42 : BT := (ns (bq 32 0x7b0d2d71a3f36046474b93d8696b8d1f9b02322280440bd8696b8d1f9b02323a400005907b0d2d71a3f36046474807807b0e25a5ae3447b0d2d71ab8447b0d2d71a7447ea6f61a5ae347e728d8313d8696b8d1f9b0286465c5ec34b5c69c11f9b062812f61a59abd8696cc571a23d8696b8d2d23f537b0d2d71a3f3e8a6f61a5ae347e7294dec34b5c6b1111ec34b5c6ae111fa3d86966af61ce133d87124cf61a5ae347e88f61a5ae34146c14dec34b5c68fcac9191d2e2f61a5ae347e6c08c8db717b0d2d71a3f2323a44eb8bd8696b8d1f9b0232229c5ec34b47e6c08c8e90e4e2f6171a3f3604647485371696b8d1f9b02323a40f006807b0e25a5ae3447b0d2d71ab8447b0d2d71a744e08fcd800580) 0x3d8696b8d1f9b02323a40480590 [] (bq 3 0x3d8696b8d1f9b02323a40740bd8696b8d1f9b02323a406c0bd8696b8d1f9b02323a40500590))
noncomputable def U_43 : BT := (ns (ns (bq 32 0xf61a5ae347e6c08c8e905d02f61a5ae347e6c08c8e905b02f61a5ae347e6c08c8e905702f61a5ae347e6c08c8e905502f61a5ae347e6c08c8e905302f61a5ae347e6c08c8e905102f61a5ae347e6c08c8e904f02f61a5ae34e08fcd8119727b0d2d71a3f36046474824817b0d2d71a3f36046474821817b0d2d71a3f36050c8cb94097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c6ae115ec34b5c68fcd82a3d8696b8d1f9592323a5c9ec34b5c68fcd811911407a05ec34b5c68fcd81191d207605ec34b5c68fcd81191d207205ec34b5c68fcd81191d206a05ec34b5c68fcd81191d206605ec34b5c68fcd81191d206205ec34b5c68fcd81191d2e4f61a5ae347e4647481e02d02f61a5ae347e6c151ec34b5c68fcac9191d205205ec34b5c68fcd81191d204e05ec34b5c68fcd81191d204a05ec34b5c68fcd81191d20460604bd8696b8d1faa3d8696b8d1f9b02323a40800590) 0x3d8696b8d1f9b02323a41780590 [] (bq 32 0xf61a5ae347e6c08c88a07302f61a5ae347e6c08c8e907102f61a5ae347e72951ec34b5c68fcd81191d20da05ec34b5c68fcd8143232e4f61a5ae347e6c08c8f1727b0d2d71a3f3604898e04bd8696b8d1faa3d8696b8d1f9f4547b0d2d71a3f394a8f61a5ae35708af61a5b01367fe30f61a5ae347e6c151ec34b5c68fcac9191d2e4f61a5ae347e4647489d727b0d2d71a3f36046445034817b0e25a5ae3457b0d2d71ab847e6c18dec34b5c68fcd8143232e4f61a5ae347e6c08db1c097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c68fcdaaa3d8696b8d5c22bd8696b8d1f9b0547b0d2d71a3f2b246474b93d8696b8d1f9b023222819c0bd8696b8d1f9b02323a41940bd8696b8d1f9b02323a418c0bd8696b8d1f9b02323a41800590)) 0x3d8696b8d1f9592323a41c80590 [] (ns (bq 32 0xf61a5ae347e6c0a191972812f61a5ae347ea8f61a5ae347e80951ec34b5c68fcfa2a3d8696b8d1f9ca547b0d2d71ab8457b0d2d71a3f360a8f61a5ae347e5648c8e9727b0d2d71a3f36046445053817b0d2d71a3f36046474852817b0d2d71a3f3604647484d817b0d2d71a3f3604647484c817b0d2d71a3f36046474847817b0d2d71a3f36046474844817b0d2d71a3f36046474842817b0d2d71a3f36046474b93d8696b8d1f9b023214c1fc0bd8696b8d1f9b02323a41f40bd8696b8d1f9f4547b0d2d71a3f3604647483c817b0d2d71a3f36050c8cb93d8696b8d1f9b02323a41d40bd8696b8d1f9b0286465c9ec34b5c68fcd81191fee4f61ce34b5c68af61a5ae35888fcd831c097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c68fcdeaa3d8696b8d5c22bd8696b8d1f9b02323a41c80590) 0x3d8696b8d5c23f3604642980590 [] (bq 6 0x3d8696b8d1f9b02323a42fc0bd8696b8d1f9b02323a42e40bd8696b8d1f9b02323a42d40bd8696b8d1f9b02323a42b40bd8696b8d1f9b02323a42a40bd8712d2d71a3f3604642980590)))
noncomputable def U_44 : BT := (ns (ns (bq 32 0x7b0d2d71a3f36046474881817b0d2d71a3f360a8f61a5ae347e5648c8e910102f61a5ae347e6c08c8e9727b0d2d71a3f3604644507f817b0d2d71a3f3604647487e817b0d2d71a3f36046474b93d8696b8d1f9b02322283ec0bd8696b8d1f9b02323a5c9ec34b5c68fcd81191141f205ec34b5c6ae115ec34b5c68fcd81191d21de05ec34b5c68fcd81191d21d605ec34b5c68fcd81191d21d205ec34b5c68fcd81191d21ce05ec34b5c68fcf21b0637b0d2d71a3f36050c8cb94097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e7b951ec34b5c68fce52a3d8696b8d5c22bd8696b8d1f9b0547b0d2d71a3f2b246474b93d8696b8d1f9191d2275c9ec34b5c68fcd81191141ca05ec34b5c68fcd81191d21c605ec34b5c68fcd81191d21ae05ec34b5c68fcd81191d21a205ec34b5c68fcd81191d219a05ec34b5c69c11faa3d8696b8d1f9b02323a43100590) 0x3d8696b8d1f9b02322284100590 [] (bq 32 0x1ec34b5c68fce52a3d8696b8d1f9bb547b0d2d71ab8457b0e709dec34b5c68fcd82a3d8696b8d1f9592323a5c9ec34b5c68fcd811911421e05ec34b5c68fcd82a3d8696b8d1f9592323a442c0bd8696b8d1f9b0286465ca04bd8696b8d1faa3d8696b8d1f9f4547b0d2d71a3f394a8f61a5ae35708af61a5ae35248af61a5ae7367ee30f61a5ae347e6c151ec34b5c68fcac9191d2e4f61a5ae347e6c08c88a10902f61a5ae347e6c0a1919727b0d2d71a3f3604647db94097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c68fcdcaa3d8696b8d5c22bd8696b8d4a22bd86a04efb461ec34b5c68fcd82a3d8696b8d1f9592323a44100590)) 0x3d8696b8d1f9f42323a44380590 [] (ns (bq 32 0x1ec34b5c68fcd8143637b0d2d71a3f3604c18dec34b5c68fcd8119232e4f61a5ae347e6c08c90e727b0d2d71a3f3604c18e04bd8696b8d1faa3d8696b8d1f9f4547b0d2d71a3f394a8f61a5ae347e71d51ec34b5c6ae115ec34b5c6a6915fa3d86966cf61a5b06367b0d609df00c3d8696b8d1f9b0547b0d2d71a3f2b246474b93d8696b8d1f9b023236dc9ec34b5c68fcd81191aae4f61a5ae347e6c08c8c2727b0d2d71a3f36046460393d8696b8d1f9b0232c6f61a5a3f3604647489d727b0d2d71a3f3604644508a817b0d2d71a3f36046474b93d8696b8d1f9b023222844c0bd8696b8d1f9b02323a44440bd8696b8d1f9b0286465c9ec34b5c68fcd8119202e4f61ce34b5c68af61a5ae35888fcd831c097b0d2d71a3f2323a44380590) 0x3d8696b8d1f9b02b24644500590 [] (bq 6 0xf61a5ae347e82951ec34b5c68fcfa2a3d8696b8d1f9ca547b0d2d71a3f38ea8f61a5ae347e6c0d831bd8696b8d1f9b03444644500590)))
noncomputable def U_45 : BT := (ns (ns (bq 32 0x20b0c409187f830fd061f00c3d87b04ef61e313bd87604ef61ce13bd871e4ef61c493bd86d64ef61ac13bd8696d2cd9ec34b67e6cf61a5b31367b0d2d8c9b3d8696c40d9ec34b60c6cf61a5ae35c68af61a5ae35b68af61a5ae359c8af61a5ae35888af61a5ae35708af61a5ae35348af61a5ae35008af61a5ae34e88af61a5ae34e08af61a5ae34b48af61a5ae347e8fd51ec34b5c68fd14aa3d8696b8d1fa1a3604644500590) 0x4207b0d2d71a3f3604644500590 [] (bq 32 0x7b0d2d71a3f2b2464748c0817b0d2d71a3f360464748bf817b0d2d71a3f360464748be817b0d2d832e347ea8f61a5ae347e6c08c8e917502f61a5b065c68fcd8119727b0d2d71a3f360464748b5817b0d2d71a3f360464748b2817b0d2d71a3f360464748b1817b0d2d71a3f360464748af817b0d2d71a3f360464748a9817b0d2d71a3f360464748a4817b0d2d71a3f394a8f61a5ae347e8af61a5a3f3946c08c8e914302f61a5ae347e7d151ec34b5c68fcd81191d227a05ec34b5c68fcd8143232e5025ec34b5c68fd51ec34b5c68fcfa2a3d8696b8d1f9ca547b0d2d71ab8457b0dada59b3e4187b0d2d71a3f360a8f61a5ae347e5648c8e913b02f61a5ae347e6c08c8e913902f61b5b4b5c68fcd8119727b0d2d71a3f36046474894817b0d2d71a3f36050c8cb93d8696b8d1f9b02323a448c0c257b0d2d71a3f3604644500590)) 0x3d8696b8d1f9b02323a46000590 [] (ns (bq 32 0x3d8696b8d1f9b0547b0d2d71a3f2b2464748d5817b0d2d71a3f360464748d4817b0d2d8cae347e6c08cb93d8696b8d1f9b02323a46940bd8696b8d1f9b02323a467c0bd8696b8d1f9b02323a46740bd8696b8d1f9b02323a466c0bd8696b8d5c22bd8696b8d1f9b02323a465c0bd8696b8d1f9b02323a464c0bd8696b8d1f9b02323a46440bd8696b8d1f9b02323a46340bd8696b8d1f9ca547b0d2d71a3f360464748c5817b0d2d71a3f36050c8cb93d8696b8d1f9b02323b9ca04bd8696b8d1faa3d8696b8d1f9f4547b0d2d71a3f394a8f61a5ae35708af61be93bd8696b8d1f9b0547b0d2d71a3f2b2464748c2817b0d2d71a3f360464748c1817b0d2d71a3f36050c8cb94097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c68fcda2a3d8696b8d5c22bd8696b8d509b02323a46000590) 0x3d8696b8d531b02323a46a80590 [] (bq 6 0xf61a5ae347e6c08c8e91ad02f61a5ae347e6c0a191972812f61a5ae347ea8f61a5ae347e7d151ec34b5c68fce52a3d8696b8d5c1b02323a46a80590)))
noncomputable def U_46 : BT := (ns (ns (bq 32 0x7b0d2d71a3f3604647db93d8696b8d1f9b02323c5c9ec34b5c68fcd81191dce5025ec34b5c68fd51ec34b5c68fcfa2a3d8696b8d1f9ca547b0d2d71ab8457b0d2d71a3f360a8f61a5ae347e5648c8e91d302f61a5ae347e6c08c8e91cd02f61a5ae347e6c08c8e91cb02f61e334b5c68fcd8119727b0d2d71a3f360464748e481812f61a5ae347ea8f61a5ae347e6c08c8e91c302f61a5ae347e6c08c8e91c102fd1ec34b5c68fcd8119727b0d2d71a3f360464748de817b0d2d71a3f36050c8cb94097b0d2d71a3f547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c68fce2aa3d8696b8d5c22bd8696b8d5aa2bd8696b8d1f9b0547b0d2d71a3f2b2464748db817b0d2d71ab8457b0d2d71a3f360464748d9817b0d2d71a3f36050c8cb93d8696b8d1f9b02323a46c40bd8696b8d1f9b02323a46b80590) 0x3d8696b8d1f9b02323fc7480590 [] (bq 32 0x1ec34b5c68fcd812b637b0d2d71a3f3604898dec34b5c68fcd811b63812f61a5ae347ea8f61a5ae347e7d151ec34b5c68fce52a3d8696b8d5c22bd8696b8d1f9b0547b0d2d71a3f2b24648cb93d8696b8d1f9b0232459c9ec34b5c68fcd8119226e5025ec34b5c68fd51ec34b5c68fcd8119224e4f61a5ae347e6c08c911727b0d2d71a3f36046487b93d8696b8d1f9b0286c7025ec34b5c68fd51ec34b5c68fcfa2a3d8696b8d1f9ea547b0d2d71a3f394a8f61a5ae35828af61a5ae35708af61a5b16367b0e649dfe0c3d8696b8d1f9b0547b0d2d71a3f2b246487393d8696b8d1f9b0232431c9ec34b5c68fcd8119214e4f61a5ae347e6c08c908727b0d2d71a3f36046483b93d8696b8d1f9b02324047480590)) 0x3d8696b8d1f9b02604647480590 [] (ns (bq 32 0x1ec34b5c698115ec34b5c696915ec34b5c68fd1faa3d8696b8d1fa29547b0d2d71a3f434a8f61a5ae347e85d51ec34b5c68fd052a3d8696b8d1f9f4547b0d2d71a3f3a4a8f61a5ae347e72951ec34b5c6ae115ec34b5c68fcd82a3d8696b8d1f9a2547b0d2d71a3f31ea8f61a5ae347e564acb1bd8696b8d1f9b0547b0d2d71a3f2b25618dec34b5c68fcd8152637b0d2d71a3f3605458dec34b5c68fcd8150637b0d2d71a3f36051d8e04bd8696b8d1faa3d8696b8d1f9fa547b0d2d71a3f3e8a8f61a5ae347e72951ec34b5c6ae115ec34b5c68fcd82a3d8696b8d1f959286c6f61a5ae347e6c0a031bd8696b8d1f9b0272c6f61a5ae347e6c09bb1bd8696b8d1f9b026c4647480590) 0x3d8696b8d3823f2b24647480590 [] (bq 6 0x3d8696b8d71a2bd8696b8d6da2bd8696b8d6722bd8696b8d6222bd8696b8d5c22bd8696b8d3a23f2b24647480590)))
noncomputable def U_47 : BT := (ns (ns (bq 32 0x7b0e25a5ae347ea8f61a5ae347e6c0c2b1bd8738d2d71a3f547b0d2d71a3f3605f18dec3b0696b8d1faa3d8696b8d1f9b02e4c6f61a5ae347e6c0b6b1bd86d6d2d71a3f547b0d2d71a3f3605998dec34b5c68fcfa2a3d8696b8d1f9b02c0c709462100c416188123101061fe0c3f4187b0f609dec3c6277b0ec09dec39c277b0e3c9dec389277b0dac9dec368277b0d2da59b3d8696cfcd9ec34b6626cf61a5b26367b0d2d8c9b3d8696c4171a3f2b24647480590) 0x3d8696b8d1f9b031e4647480590 [] (bq 32 0xf61a5ae347e7c151ec34b5c68fcf72a3d8696b8d1f9ea547b0d2d71a3f3d2a8f61a5ae347e79151ec34b5c68fcf02a3d8696b8d1f9d2547b0d2d71ab8457b0d2d71a3f394a8f61a5ae347e71d51ec34b5c68fce2aa3d8696b8d1f9c2547b0d2d71a3f380a8f61a5ae347e6fd51ec34b5c68fcdeaa3d8696b8d1f9bb547b0d2d71a3f372a8f61a5ae347e6d551ec34b5c68fcda2a3d8696b8d5c22bd8696b8d1f9b0360c7095ec34b5c68fd51ec34b5c68fcd81ab637b0d2d71a3f3606a18dec34b5c68fcd81a7637b0d2d71a3f3606998dec34b5c68fcd81a363812f61a5ae347ea8f61a5ae347e7d151ec34b5c68fce52a3d8696b8d5c22bd8696b8d1f9b03444647480590)) 0x3d8696b8d1f9f43604647480590 [] (ns (bq 32 0x4207b0d2cd9ec34b60cb8d15ec34b5c6ae115ec34b60c6cf61b013bd8696b8d1fa1a547b0d2d71a3f432a8f61a5ae347e86151ec3b0696b8d15ec34b5c6b1115ec34b5c6ae115ec34b5d66cf61d813bd87384ef61a5ae347e8af61a5ae34528af61a5ae343485d51ec34b5c68fd0b2a3d8696b8d1fa15547b0d2d71a3f428a8f61a5ae347e84d51ec34b5c68fd092a3d8696b8d1fa11547b0d2d71a3f41ea8f61a5ae347e82d51ec34b5c6ae115ec34b5c68fd052a3d8696b8d1fa08547b0d2d71a3f40aa8f61a5ae347e80951ec34b5c68fcfd2a3d8696b8d5c1f43604647480590) 0x3d8696b8d1fa1b3604647480590 [] (bq 6 0x7b0d2d71a3f44ea8f61a5ae347e89951ec36b696b8d15ec34b5c68fd11aa3d8696b8d3a22bd8696b8d1fa1c3604647480590)))
noncomputable def U_48 : BT := (ns (ns (bq 32 0x1ec2e34e899515ec34b5c698d15ec34b5c698915ec34b5c698115ec34b5c697d15ec34b5c696d15ec34b5c696915ec34b5c696515ec34b5c696115ec34b5c695115ec34b5c694915ec34b5c694115ec34b5c693d15ec34b5c693515ec34b5c693115ec34b5c691115ec34b5c68fd1faa4257b0d2d71a2bd8696b8d1fa37547b0d2d71a3f468a8f61a5ae347e8cd51ec34b5c68fd192a3d8696b8d1fa31547b0d2d71a3f45ca8f61a5ae347e8b551ec34b5c68fd152a4207b0d2cd9ec34b60cb8d15ec34b5c6ae115ec34b5fa6cf61d713bd8696b8d1fa293604647480590) 0x3d8696b8d32a3f3604647480590 [] (bq 32 0x3d8696b8d50a2bd8696b8d4f22bd8696b8d4d22bd8696b8d4ba2bd8696b8d4a22bd8696b8d4922bd8696b8d48a2bd8696b8d47a2bd8696b8d4622bd8696b8d44a2bd8696b8d43a2bd8696b8d4322bd8696b8d42a2bd8696b8d4222bd8696b8d41a2bd8696b8d4122bd8696b8d4022bd8696b8d3f22bd8696b8d3da2bd8696b8d3d22bd8696b8d3ca2bd8696b8d3c22bd8696b8d3b22bd8696b8d3aa2bd87384ef61c493bd8696b8d3a22bd8696b8d3922bd8696b8d38a2bd8696b8d3822bd8696b8d3722bd8696b8d3623f3604647480590)) 0x3d8696b8d51a3f3604647480590 [] (ns (bq 32 0xf61a5aeb367b0d2d751b3d8696b9cd9ec34b5c6b8d15ec34b5c6b8915ec34b5c6b8115ec34b5c6b7d15ec34b5c6b7515ec34b5c6b7115fa0c3d8696b8d6da2bd8696b8d6ca2bd8696b8d6ba2bd8696b8d6aa2bd8696b8d6922bd8696b8d68a2bd8696b8d6822bd8696b8d67a2bd8696b8d6722bd8696b8d66a2bd8696b8d6622bd8696b8d6222bd8696b8d60a2bd8696b8d5fa2bd8696b8d5ea2bd8696b8d5e22bd8696b8d5c22bd8696b8d5aa2bd8696b8d56a2bd8696b8d5422bd8696b8d53a2bd8696b8d5323f3604647480590) 0x3d8696bb171a3f3604647480590 [] (bq 6 0x7b0d2d7e9b3d8696bf0d9ec34b5f26cf61a5af6367b0d2d799b3d8696bbd71a3f3604647480590)))
noncomputable def U_49 : BT := (ns (ns (bq 32 0x1ec34b67e6cf61a5b3d367b0d2d9b9b3d8696cc4d9ec34b6606cf61a5b2e367b0d2d961b3d8696ca8d9ec34b64c6cf61a5b22367b0d2d8f1b3d8696c70d9ec34b6366cf61a5b1a367b0d2d8c9b3d8696c5cd9ec34b62c6cf61a5b15367b0d2d899b3d8696c48d9ec34b6226cf61a5b10367b0d2d879b3d8696c38d9ec34b61a6cf61a5b0c367b0d2d859b3d8696c28d9ec34b60c6cf61a5b03367b0d2d811b3d8696c0571a3f3604647480590) 0x3d8696d0171a3f3604647480590 [] (bq 32 0x7b0e049dec380277b0df49dec37a277b0de49dec378277b0dd89dec375277b0dd09dec373277b0dc49dec36f277b0db89dec36d277b0db09dec36b277b0da89dec368277b0d909dec363277b0d809dec35e277b0d689dec358277b0d4c9dec350277b0d2da59b3d8696d20d9ec34b68c6cf61a5b45367b0d2da19b3d8696d0971a3f3604647480590)) 0x3d8704d2d71a3f3604647480590 [] (ns (bq 32 0xf61e413bd878e4ef61e313bd87884ef61e193bd87804ef61df93bd877c4ef61de93bd87764ef61dc93bd87644ef61d813bd875c4ef61d613bd87544ef61d493bd874c4ef61d293bd87384ef61cc93bd872c4ef61ca13bd87264ef61c793bd871c4ef61c613bd87164ef61c513bd87124ef61c413bd8706d2d71a3f3604647480590) 0x3d8792d2d71a3f3604647480590 [] (bq 6 0x1f00c3d87b04ef61eb93bd87a84ef61e913bd879ed2d71a3f3604647480590)))
noncomputable def U_50 : BT := (ns (ns (bq 32 0x8443108462100c41f1883a31064620c0c4161882a3105062090c4101881c3103462048c404187fe30ff461fe0c3fb187f430fe061fb8c3f6187ea30fd061f98c3f2187da30fa861f38c3e47b0d2d71a3f3604647480590) 0x4237b0d2d71a3f3604647480590 [] (bq 32 0x1ec34b5c6ae153aa3d8696b8d5c289547b0d2d71ab850aa8f61a5ae35709d151ec34b5c6ae1382a3d8696b8d5c25a547e8f61b5b4b457b0d91a5b3f457e8f61a5b19457b0dada5b10457e8f609dec3c6277b0dada5b064584af61d81b4257b0e70d9ec39c71e6cf61d813bd87384ef61c4b6b368410249e12bfc2782c3102461fe3f427856310a862148c4281884e3109862128c4247b0d2d71a3f3604647480590)) 0x3d8696b8d5c2b83604647480590 [] (ns (bq 32 0x1ec3b0696c1971aa3d8696be571ace54840f61a59b3d8696c1971ac45484a3108462100c4161881230ff061fa0c3d87b04ef61e313bd87724ef61d813bd87384ef61c793bd87124ef61b593bd8696d2cd9ec34b67e6cf61a5b37367b0d2d989b3d8696c64d9ec34b6226cf61a5b10367b0d2d831b3d8696b8d71a2bd8696b8d6da2bd8696b8d6722bd8696b8d6622bd8696b8d622b83604647480590) 0x3d8758d2d9fae33604647480590 [] (bq 6 0x7b0d2d71a3f414a8f61a5ae347e7e951ec34b5c68fcfa2a3d8696b8d1f9ca394c6f61a5ae347e728e031c207b0ec1a5ae33604647480590)))
noncomputable def U_51 : BT := (ns (ns (bq 32 0x2068c409187f830fd061ec3d8277b0f1c9dec3c6277b0ec09dec39c277b0e4c9dec38f277b0e249dec36b277b0d2da59b3d8696cfcd9ec34b66e6cf61a5b31367b0d2d8c9b3d8696c40d9ec34b60c6cf61a5ae35c68af61a5ae35b68af61a5ae359c8af61a5ae35888af61a5ae35708af61a5ae34e88af61a5ae34e08af61a5ae34b48af61a5ae34b08af61a5ae347e8fd51ec34b5c68fd14aa3d8696b8d1fa1a3944647480590) 0x4167b0d2d71a3f3944647480590 [] (bq 32 0x3d87604ef61d493bd87384ef61c793bd87124ef61b593bd8696d2cd9ec34b67e6cf61a5b3d367b0d2d989b3d8696c64d9ec34b6206cf61a5b06367b0d2d71ae3457b0d2d71adb457b0d2d71ace457b0d2d71ac4457b0d2d71ab8457b0d2d71a74457b0d2d71a70457b0d2d71a5a457b0d2d71a4f457b0d2d71a3f47ea8f61a5ae347e8a551ec34b5c68fd0d2a3d8696b8d1fa17547b0d2d71a3f414a8f61a5ae347e7e951ec34b5c68fcfa1f4637b0d2d71a3f3e87a58e128c4207b0d2d71a3f3944647480590)) 0x3d878cd2d71a3f3e84647480590 [] (ns (bq 32 0x4097b04ef61c5b4b67e8b025ec34b6628b025ec34b6328b025ec34b6208b025ec34b60c8b025ec34b5c6b8d5204bd8696b8d6eaa4097b04ef61e034b5c6b6d5204bd8696b8d672a4097b0d2d71ac454812f61a5ae3570a9025ec34b5c69d15204bd8696b8d382a4097b0d2d71a5a54812f61a5ae347e8fd8e04bd8696b8d1fa2e63812f61a59b3d8696cb171a3f452c7025ec34b5c68fd0d31c097b0d2d71a3f42ec7025ec34b5c68fd0531c2b1884a31080620e8c4161881230ff061fa0c3d87b0d2d71a3f3e84647480590) 0x4097b0d2da1ae347e4647480590 [] (bq 6 0x812f61d81b4097b0e70da04bd871e6d025ec38936812f61b59b4097b0d2da5ae347e4647480590)))
noncomputable def U_52 : BT := (ns (bq 32 0x3d8696b8d1f9b0360c6f61a5ae347e6c0d131bd8696b8d1f9b02b2c6f61a5ae347e6c0a1943727b0d2d71a3f36050c9bb93d8696b8d1f9b02864648cc0bd8696b8d1f9b0286c6f61a5ae347e6c09c91921d03059ec39c6968af61cb34b67eb8d520b3d8696b8d6223f637b0d2d71abd47e8a58dec39c696b8d15ec34b5c6b111f9f4360e4f61a5ae347e748d8159727b0e71a59b3d8696c6571a2bd8696b8d6223f36050dca0ec162784c3109462120c4201883a3105862090c40d188130249e068c4097f84f025fa13c097b0f61a5ae347e4647480590) 0x3d8696b8d1f9ca36050c8c80590 [] (ns (bq 32 0x7b0f609dec3c6277b0ec09dec3a5277b0e709dec38f277b0e249dec36b277b0d2da59b3d8696cfcd9ec34b6626cf61a5b1b367b0d2d8c9b3d8696c40d9ec34b60c6cf61a5ae35c68af61a5ae35b68af61a5ae359c8af61a5ae35988af61a5ae35888af61a5ae35708af61a5ae34e88af61a5ae34e08af61a5ae34d88af61a5ae34b48af61a5ae347e8fd51ec34b5c68fd14aa3d8696b8d1fa1a547b0d2d71a3f42ea8f61a5ae347e82951ec34b5c68fcfd2a3d8696b8d1f9f436050c8c80590) 0x3f47b0d2d71a3f36050c8c80590 [] (bq 21 0x1ec34b5c68fcd81191d221205ec34b5c68fcd81191d220a05ec34b5c68fcd81191d21ca05ec34b5c68fcd81191d214e05ec34b5c68fcd81191d20e605ec34b5c68fcd81191d20d205ec34b5c68fcd81191d20ce05ec34b5c68fcd81191d207803483fc7b0e25a5a2bd8706d2d9fae3547f8f61a5ae35708fd8dec34b5c6aa11fa29637b0e25a5ae3457b0d2d71ab847e728d8393d8696b8d1f9b031e565ca128c420188303105862048c3fc7b0d2d71a3f36050c8c80590)))
noncomputable def U_53 : BT := (bq 32 0x1ec34b6626cf61a5b19367b0d2d881b3d8696c18d9ec34b5c6b8d15ec34b5c6b6d15ec34b5c6b3915ec34b5c6b1115ec34b5c6ae115ec34b5c69d115ec34b5c69c115ec34b5c696915ec34b5c68fd1faa3d8696b8d1fa29547b0d2d71a3f434a8f61a5ae347e85d51ec34b5c68fd052a3d8696b8d1f9f4547b0d2d71a3f394a8f61a5ae347e6c0d831bd8696b8d1f9b0344c6f61a5ae347e6c0acb1bd8696b8d1f9b0286c6f61a5ae347e6c08c919727b0d2d71a3f36046487393d8696b8d1f9b02323a474c0bd8696b8d1f9b02323a46dc0bd8696b8d1f9b02323a46ac0bd8696b8d1f9b02323a46140bd8696b8d1f9b02323a46040bd8696b8d1f9b02323a44ec0bd8696b8d1f9b02323a44500690)
noncomputable def U_54 : BT := (bq 14 0x425188403105862048c3fc187e830f61ec13bd878c4ef61d813bd87384ef61c793bd87124ef61b593bd8696d2d71a3f3604647480690)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0x1ec34b5c6a68e900360 [] (ns U_1 0xf61a3ae347e4487480370 [] U_2)) 0xfd1ec34b47e5848c80370 [] (ns U_3 0xf61a5ae35707dc8c80370 [] (ns U_4 0xf61a5ae347e7609800370 [] U_5))) 0xd2d71ab83604640f00470 [] (ns (ns U_6 0x1025ec34b5c64643b80470 [] (ns U_7 0xf61a5ae347e51c6d80470 [] U_8)) 0xf61ccae347e7d07480470 [] (ns (ns U_9 0xd2d71a7f47e6c08c80470 [] U_10) 0xf61ccae35706c08c80470 [] (ns U_11 0xf61a5ab851a8fc8c80470 [] U_12)))) 0x1025ec34b5c6ae08c80470 [] (ns (ns (ns U_13 0xf61a5ae347e774e900470 [] (ns U_14 0x7b0d2d71ab83944640f00480 [] U_15)) 0x7b0d2d71a3f3604c04100480 [] (ns (ns U_16 0x7b0d2d7cae33604644500480 [] U_17) 0x7b0d2d1f9ca2323a45080480 [] (ns U_18 0x83af61a5ae347e4487480480 [] U_19))) 0x7b0ec175a173604647480480 [] (ns (ns U_20 0x7b0d2d82a3f3604647480480 [] (ns U_21 0x7b0d2d71a3f38e4647480480 [] U_22)) 0x7b0d2d71a6f47e4647480480 [] (ns (ns U_23 0x7b0d2d71a3f3e846c7480480 [] U_24) 0x7b0e71a5ae347e7d07480480 [] (ns U_25 0x7b0d2d71a3f3e84e48c80480 [] U_26))))) 0x7b0d2d882e347e63c8c80480 [] (ns (ns (ns (ns U_27 0x7b0d2d71acc5707288c80480 [] (ns U_28 0x7b0e65a5ae347e6c0a180480 [] U_29)) 0x7b0b8d1f9b023214c1f80580 [] (ns (ns U_30 0x7b0d2d71ab83604643900580 [] U_31) 0x7b0d2d71a3f2324304e80580 [] (ns U_32 0x7e8f61a5a3f3604646d80580 [] U_33))) 0x7b0d2d71a3f2f84647480580 [] (ns (ns U_34 0x7b0d6971a3f3604647480580 [] (ns U_35 0x7e8f61a5ac43604647480580 [] U_36)) 0x7b0d2d892e347e4647480580 [] (ns (ns U_37 0x7b0d2d71a704326c07480580 [] U_38) 0x812f61a5ae347e50c8c80580 [] (ns U_39 0x7b0d2d71a9a47e6c08c80580 [] U_40)))) 0x7b0d2d9bae35706c08c80580 [] (ns (ns (ns U_41 0x7b0e71a5ae347e6c0a180580 [] (ns U_42 0x3d8696b8d1f9b02323a40780590 [] U_43)) 0x3d8696b8d3a23f2323a42f80590 [] (ns (ns U_44 0x3d8696b8d1fa173604644500590 [] U_45) 0x3d8696b8d1f9f42323a46b00590 [] (ns U_46 0x3d8696c1971a3f2b24647480590 [] U_47))) 0x3d8696b8d1fa283604647480590 [] (ns (ns U_48 0x3d8696c0171a3f3604647480590 [] (ns U_49 0x3e27b0d2d71a3f3604647480590 [] U_50)) 0x3d8696b8d1fa173944647480590 [] (ns (ns U_51 0x4097b0f19a5ae347e4647480590 [] U_52) 0x3d8696b8d1f9b02323a44380690 [] (ns U_53 0x3d8696cfd71a3f3604647480690 [] U_54))))))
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
theorem c_34 : U_34.allB P_ = true := by decide +kernel
theorem c_35 : U_35.allB P_ = true := by decide +kernel
theorem c_36 : U_36.allB P_ = true := by decide +kernel
theorem c_37 : U_37.allB P_ = true := by decide +kernel
theorem c_38 : U_38.allB P_ = true := by decide +kernel
theorem c_39 : U_39.allB P_ = true := by decide +kernel
theorem c_40 : U_40.allB P_ = true := by decide +kernel
theorem c_41 : U_41.allB P_ = true := by decide +kernel
theorem c_42 : U_42.allB P_ = true := by decide +kernel
theorem c_43 : U_43.allB P_ = true := by decide +kernel
theorem c_44 : U_44.allB P_ = true := by decide +kernel
theorem c_45 : U_45.allB P_ = true := by decide +kernel
theorem c_46 : U_46.allB P_ = true := by decide +kernel
theorem c_47 : U_47.allB P_ = true := by decide +kernel
theorem c_48 : U_48.allB P_ = true := by decide +kernel
theorem c_49 : U_49.allB P_ = true := by decide +kernel
theorem c_50 : U_50.allB P_ = true := by decide +kernel
theorem c_51 : U_51.allB P_ = true := by decide +kernel
theorem c_52 : U_52.allB P_ = true := by decide +kernel
theorem c_53 : U_53.allB P_ = true := by decide +kernel
theorem c_54 : U_54.allB P_ = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x1ec34b5c6a68e900360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xf61a3ae347e4487480370)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xfd1ec34b47e5848c80370)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xf61a5ae35707dc8c80370)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0xf61a5ae347e7609800370)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0xd2d71ab83604640f00470)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x1025ec34b5c64643b80470)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0xf61a5ae347e51c6d80470)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0xf61ccae347e7d07480470)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0xd2d71a7f47e6c08c80470)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0xf61ccae35706c08c80470)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0xf61a5ab851a8fc8c80470)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0x1025ec34b5c6ae08c80470)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0xf61a5ae347e774e900470)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0x7b0d2d71ab83944640f00480)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0x7b0d2d71a3f3604c04100480)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0x7b0d2d7cae33604644500480)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0x7b0d2d1f9ca2323a45080480)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0x83af61a5ae347e4487480480)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0x7b0ec175a173604647480480)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0x7b0d2d82a3f3604647480480)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0x7b0d2d71a3f38e4647480480)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0x7b0d2d71a6f47e4647480480)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0x7b0d2d71a3f3e846c7480480)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0x7b0e71a5ae347e7d07480480)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0x7b0d2d71a3f3e84e48c80480)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0x7b0d2d882e347e63c8c80480)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0x7b0d2d71acc5707288c80480)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0x7b0e65a5ae347e6c0a180480)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0x7b0b8d1f9b023214c1f80580)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0x7b0d2d71ab83604643900580)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0x7b0d2d71a3f2324304e80580)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0x7e8f61a5a3f3604646d80580)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0x7b0d2d71a3f2f84647480580)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0x7b0d6971a3f3604647480580)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0x7e8f61a5ac43604647480580)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0x7b0d2d892e347e4647480580)) [] = true := by decide +kernel
theorem s_37 : P_ (up (sk 0x7b0d2d71a704326c07480580)) [] = true := by decide +kernel
theorem s_38 : P_ (up (sk 0x812f61a5ae347e50c8c80580)) [] = true := by decide +kernel
theorem s_39 : P_ (up (sk 0x7b0d2d71a9a47e6c08c80580)) [] = true := by decide +kernel
theorem s_40 : P_ (up (sk 0x7b0d2d9bae35706c08c80580)) [] = true := by decide +kernel
theorem s_41 : P_ (up (sk 0x7b0e71a5ae347e6c0a180580)) [] = true := by decide +kernel
theorem s_42 : P_ (up (sk 0x3d8696b8d1f9b02323a40780590)) [] = true := by decide +kernel
theorem s_43 : P_ (up (sk 0x3d8696b8d3a23f2323a42f80590)) [] = true := by decide +kernel
theorem s_44 : P_ (up (sk 0x3d8696b8d1fa173604644500590)) [] = true := by decide +kernel
theorem s_45 : P_ (up (sk 0x3d8696b8d1f9f42323a46b00590)) [] = true := by decide +kernel
theorem s_46 : P_ (up (sk 0x3d8696c1971a3f2b24647480590)) [] = true := by decide +kernel
theorem s_47 : P_ (up (sk 0x3d8696b8d1fa283604647480590)) [] = true := by decide +kernel
theorem s_48 : P_ (up (sk 0x3d8696c0171a3f3604647480590)) [] = true := by decide +kernel
theorem s_49 : P_ (up (sk 0x3e27b0d2d71a3f3604647480590)) [] = true := by decide +kernel
theorem s_50 : P_ (up (sk 0x3d8696b8d1fa173944647480590)) [] = true := by decide +kernel
theorem s_51 : P_ (up (sk 0x4097b0f19a5ae347e4647480590)) [] = true := by decide +kernel
theorem s_52 : P_ (up (sk 0x3d8696b8d1f9b02323a44380690)) [] = true := by decide +kernel
theorem s_53 : P_ (up (sk 0x3d8696cfd71a3f3604647480690)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 (allB_nd c_1 s_1 c_2)) s_2 (allB_nd c_3 s_3 (allB_nd c_4 s_4 c_5))) s_5 (allB_nd (allB_nd c_6 s_6 (allB_nd c_7 s_7 c_8)) s_8 (allB_nd (allB_nd c_9 s_9 c_10) s_10 (allB_nd c_11 s_11 c_12)))) s_12 (allB_nd (allB_nd (allB_nd c_13 s_13 (allB_nd c_14 s_14 c_15)) s_15 (allB_nd (allB_nd c_16 s_16 c_17) s_17 (allB_nd c_18 s_18 c_19))) s_19 (allB_nd (allB_nd c_20 s_20 (allB_nd c_21 s_21 c_22)) s_22 (allB_nd (allB_nd c_23 s_23 c_24) s_24 (allB_nd c_25 s_25 c_26))))) s_26 (allB_nd (allB_nd (allB_nd (allB_nd c_27 s_27 (allB_nd c_28 s_28 c_29)) s_29 (allB_nd (allB_nd c_30 s_30 c_31) s_31 (allB_nd c_32 s_32 c_33))) s_33 (allB_nd (allB_nd c_34 s_34 (allB_nd c_35 s_35 c_36)) s_36 (allB_nd (allB_nd c_37 s_37 c_38) s_38 (allB_nd c_39 s_39 c_40)))) s_40 (allB_nd (allB_nd (allB_nd c_41 s_41 (allB_nd c_42 s_42 c_43)) s_43 (allB_nd (allB_nd c_44 s_44 c_45) s_45 (allB_nd c_46 s_46 c_47))) s_47 (allB_nd (allB_nd c_48 s_48 (allB_nd c_49 s_49 c_50)) s_50 (allB_nd (allB_nd c_51 s_51 c_52) s_52 (allB_nd c_53 s_53 c_54))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210036023319121032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210036023319121032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_109350__k10_aux

theorem PEqualNP.Outside.V_meta_109350__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210036023319121032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938461268210036023319121032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109350__k10_aux.upper, PEqualNP.Outside.V_meta_109350__k10_aux.lower⟩
