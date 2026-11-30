import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108560__k10_aux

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

noncomputable def L_ : List ℕ := [11,12,20,24,26,31,35,36,37,38,40,42,44,47,48,49,50,51,52,53,54,63,64,66,68,73,75,77,80,81,82,89,92,102,110,112,126]
noncomputable def M_ : ℕ := 137438953471
noncomputable def Y_ : ℕ := 137401187584
noncomputable def XS_ : List ℕ := [2922029409,95641873009,98939188134,92578790459,111404892220,128853213120,137434759168]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000000000000800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000000000000800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000000000000800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000000000000800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000000000000800000000000000000200000000000000000080000000000000000020000000000000000008000000000000000002000000000,0x800000000000000000400000000000000000200000000000000000100000000000000000080000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001000000000000000000800000000000000000400000000000000000200000000000000000100000000000000000080000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001000000000000000000800000000000000000400000000000000000200000000000000000100000000000000000080000000000000000040000000000000000020000000000000000010000000000000000008000000000000000004000000000000000002000000000000000001000000000),(0x8000000000000000006000000000000000003800000000000000001e00000000000000000f800000000000000007e00000000000000003f80000000000000001fe00000000000000007f80000000000000005fe00000000000000017f80000000000000005fc00000000000000017e80000000000000005f600000000000000217b00000000000000085da00000000000000216d800000000000000856e00000000000000213780000000000000087be00000000000000205f8000000000000008cfe0000000000002025ff000000000000080a1fa00000000000020337d80000000000048015ee000000000001206977800000000000482c5bc00000000000121015e80000000000048984f400000000000124a1fa0000000000004a481d000000000000132236800000000000041095400000000000016829200000000000006c0c700000000000,0x1fffffffff),(0x25,0xa68),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24),(0x25,0x24)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,137401187584),(1,137401187584),(2,137401187584),(3,137401187584),(4,137401187584),(5,137401187584),(6,137401187584),(7,137401187584),(9,137401187584),(14,137401187584),(22,137401187584),(25,137401187584)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0x7fffffffffffffffff9ffffffffbffffffff8ffffffff9bfffffffc3fffffffc0ffffffe1ffffffff0f3ffffff801ffffff3beffffff53effffff85f7fffff8079fffffc000fffff9dfbfffffacf9fffffd42cbffffc3fbfffffe1fd37ffff0f0ffffff87801ffffc33a6ffffe19c07ffff00093ffff80001ffffbab71ffffdd0b8ffffccf9effffe67ce3ffff33c3bffff99e007fffcca9c7fffe65481ffff30030ffff980007fffc08883fffd57af7fffeabd61ffff55ea07fffaaf4effffd57a01fffeabc3bffff55e007fffaac58ffffd56281fffeaa971ffff550bfffffaa85e7fffd542c3fffeaa160ffff550a07fffaa8483fffd54201fffea8020ffff540007fffa2f4effffd17a01fffe83d3bffff41e807fffa08483fffd04201fffe22061ffff01e1fffff80f0effffc07871fffe03c31ffff01e117fff80f087fffc07801fffe03022ffff018007fff80a0c7fffc05001fffe02021ffff010007fff8000e3fffc00001fffdfc3c4fffeaaf5fffff557a7bfff99ab1dfffca8140fffe440807fff0f3167fff807f87fffc03c03fffe01e007fff00706bfff803801fffc0003ffffe000007ffcfffeffffe7fe7fffff2abd3bfff9550b0fffc80f0efffd7ffcffffebfeb7dfff5550b0fffa80f0efffc7fffffffe3ffffdfff1550b0fff880f0efffb7ff7ffffdbfc03cffedf9dfbfff6f0ce9bffb6654e3ffd800000ffdeeefcf7fe4fffffbff27fff81ff93ff3beffc9ff81f7fe4ffc0f3ff27fc279ff93fc03cffc9f99db7fe4face9bff278677dff93c33a6ffc9550907fe4000003fefafbdbfff4bffffdffa5fffe07fd2ffa9f7fe97fd07bff4bfe83cffa5fe01e7fd2fca9d7fe97754e3ff4b32a79ffa599538ffd2000003fe3ffbd7dff03ffffcff81fffe07fc0fff0f3fe07fe779ff03fea7cff81ff11e7fc0ff00f3fe05542c1ff0203c38ff80000007f7fd5fafffbfc07877fcebffffbfe7501e1dfeedffff3bf76f9ef5dfaf3fffe7fd79550b0feb8ffffeff5c557af7fae2aa161fd7101e1dfe3cfffffff1e407877f8e3ffffbfc71fffe07e38aaf5eff1c5542c3f8e203c3bfc70000007e00ffffe3f007fff81f79fff3e6fb8efefef7d7f55ff7feb3faff7df55f77efffa8fffffffd47ffff7bea3ffff81f51d55e9efa8e00e0d7d47000003e9b7fffeff4dbfffc0fa6df9dfbfd36f0ce9be9b6654e3f093fffe6f849fffe07c24ffce9be12787f4df093c33a6f849550b07c2480f08be12000001f083fffe2f841fffe07c00ffff93e007fff81ef6ffffd9f7b79f73cfbbaffffc7ddd5542c3eae3fffe1f571fffe07ab8aaf587d5c5542c3eae203c21f570000007a80ffff83d407fff81e8e3fffe1f3afff5faf9c7ffff13ce3ffff81e70ffffc0f225ffff8f912ffff03c897fd4e3e44bf3bf1f225dd5b8f912ccf9c7c896654e3e44aaa161f22501e18f912000003c817fff81e403ffff0f201fffe07880ffff03c1fffff87e083fffe0f041fffe07810ffffc7c087fffc3e043fffc0f00ffffe07800ffffffc007fffc1e003fffc0f001fffc07800fff903c007ff801e003ff380f001ff5207800ff0003c00786701e00332a40f00155ea07800aa8503c00407801e00155e80f0000000077fb8ff1efbfdc07877dfe3ffd7feff1ffe1ff7f8fff003bfc7f8079dfe3c3c3feff199e1df7f8aaf5efbfc557877dfe2aa161eff101e1df7f8000003bf87ff07fdf83ffc3eefc1ff89f77e0ffc0fbbf07f8079df43ffc3defa1ff41ef7d0ff00f3be07ff879df03ff03cef81ff41e77c0ff80f3be07fb87ddf03fc03cef8101e0076fdb3f6ffb7ed17a77dbf603c3bec71ffe1df63880f0ef8007ffa81c003ffc00e00101e006fc7ff0ff33ffff807f9fe3fe17dcff1ff01ee7f8ff00f33fc7d42cb9fe3ba171cff1550bce7f8aa85873fc0000019fb7fd5becfc9fe01f67e0ff84f33f07fc0799f83fc03ccfb7fe63ee7d2ff00f73e87fc0fb9f43fe03dcfa1fe01e67c0ffffff3e07ff87f9f03fe17ccf81ff09e67c0ff80f33e07f807f9f03fc03ccf81fe01c67c0ff00c33e07f80499f03fc020cf81fe00067c0f000933e06600619f02aa140cf815401067c08000e33e04000019f01fc004cf80be00e67c00000033607f80199803fc038ca80aa00e6400ff00931e07f80318ae3fe161c571550b0e280ff00830807f80618003fffc0c001ff0a06000ff0003000554281800000000bfffe19dfdfffcca9feff278677d7f4b32a7dbf7dfddfbdfbeaa8586fdd777ef77eeaabd7bbf75550b0dfba80f0eefdb7f77ef7e93fb3b6bf25fd53adf92eea9e6f9f7e7fff7cfa03c3bbe7599f3ddf3accf0eef9d6654e37cea03c3bbe74000005f36fceffef996674f77c93f33bebe25f953edf12ccf9e6f896654f37c4b32a71bd79f5fffdebcfacf9ef5e7d42cb7af3c33a6bd7955ebddebcaac58ef5e5562c37af2aa161bd7901e1ddebc000002f527d677d7a93eb3a6bd49e19d35e3f80ffeef1fc0787778f3c3fbfbc79e1e1fde3cf0ce9ef1e78674d78f283d3bbc7901e1dde3c000002f1c787f7778e333e7bbc7181f1dde3880f0eef1a78777f7893c3fbebc49e19df5e24f0ce9ae9b7f77ef74dbf3ff7ba6df9dfbdd36fcefc6e9b7e77cd74dbf3bc0ba6df9ddbdd36fceedae9b7e676f74dbf33b6ba6df99d35d36fca9d6e9b7e006974dbd3bb7ba6de9ddb5d36f0eedee9b78774d74dbc33b7ba6de19d35d36ecadc6e9b6674e774db33a71ba6d9953bdd36cca9c6e9b00000174d3f3bb7ba65f9df9dd32fce9dee997e56eb74cbb3b73ba6599f39dd32cce9cee996654e3749bd3bb6ba49f99db5d24f0ce9ae8b6e75ef744bf3bf5ba25f953add12ccf9eee896654e370ffc3fe7b869f19f3dc34f0fedee1a78776f70d3c33a7b869e19d35c24fffffee127e77cd7093f33a6b849f59f35c24face9ae127c674d7093c3fbfb849e1fdf5c24f0fe9ae1278774d7093c33bfb849e19db5c24f0ce9ae127867497093c33a2b849e19d05c24f0ce1ae127867017093c2124b849e00125c24c08882e12554281709282120b84901e005c2480c08ae124060017091c1386b848e01c25c2450ce1ae1218230d709000000b841e19d15c20c0c88ae0228250d7003c33a4b801e11125bbaeeadc6ddd7742e36eeb32a71b775554b8dbbaaaa586ddd5542c36ee800000b765dd5b8db92eeadc6dc97754e36e4b32a71b67599538db12cca9c6d5c7d67c36ae3bab61b571d51b0dab8aa8586cc97756e364ff33ff3b26d99df9d932fcefc6c997756e364cbb2b71b26599538d916fcafd6c897fffff644bfbbf1b225f9ff8d912fcefdec897e77e3644bf2a71b225ddfb8d912eeadc6c897754e3644bba170b225d95b8d912eca9c6c89667fe7644b33ff1b22599f3dd912ccf9c6c89667861644b33a71b2259953fd912cca9c6c896654e1644b32a61b225995305912cca946c89665481644b32831b225994185912cc88c2c896640e3644b30030b225980005912c4a8c6c89604441644aaa140b22511030d91280f002c89405063644a02800b22498528d9124c0902c892254a3644910a31b2248850859120c2146c89000001640910a10b201995385900cc88c2c127867056083c33a0b041c11905812cca906c086654e3604332a61b02191130d810c0a8c6c007fff816003f3bc0b001f59e05800f0fe02c007867416003c3380b001dd5a05800ccf902c006654c1600332a40b001811105800c08802c00554281600203c00b0000000057ffaaf5febffc0787f5ffe03c3baff701e1dd7f880f0febdc777af75ee3bbc3baeff01e1fd73a80f0eeb9c7e787f5ce333c3bae7101e1dd6fd80f0feb5c7d7aff5ae3ebc3fad71f58b3d6b8aaf5eeb5c557af35ae2abd63ad7155eb0d6b8aaf502b5c557a775ae2abc3bad7155cb9d6b8aac5eeb5c5562c75ae2aa979ad71554b8d6b8aa85e6b5c5542c35ae28bd3bad7141e9dd6b880f0eeb5c0000015a82ab13aad0155ebc563f80f0eeb1e40787f58e3fffffac71e1e9fd638f0f0feb1c78787758e333c3bac7181e1dd638aaf5eeb1c557a7758e2abc3bac71550a05638a2f4eeb1c507a7758e283c3bac7111e3dd63888f0eeb1c40787f58e203c3bac7101e1cd63880f0e2b1c40786358e203c23ac7101e11563880f086b1c40780158e203023ac7101811563880a0c6b1c40404358e200038ac7001e01d6380070eeb1c00383558e000000ac5101e05562800706ab1040787558820303aac3000e0dd61080f0e6b08405073580203c38ac0101e0056008070eaa1c40784750e003c1ba86101e19d43080e0cea1258634d5083c3026a84155eb15420aac58aa10506245508203c3ba84101e1d542080f08aa10407801508203022a84000000541080f0eea00787849500203c3ba80101e10540080f06aa000038354ee3ba971a57155eb8d2b8aaf58695c5562c34ae2aa971a571554b0d2b8aa858695c4078014aa28bd00a54155e905280aaf08291c40786348e203c21a47101e00523880a0c690c407833480203c20a22519438d110cca0c688066786140e203c33a07101e01d020a0f4828104078414042abd71a021554b8d01088a1c6808407877404203c31a02101e10d01080f002808405063404000000a001fffe05000f0f0028006678014002abd40a00155e805000aaf0028005562814002aa940a001550a05000a2f402800507a01400203c3ba00101e18500080f082800407801400203000a0010140050008080828000038014000000008f71fd0bac7b8ee85e63806600711ae3ea17d8d71f50b2c6b8aa85e635c5542c31a03e80248d015401c46388080e63007800791802aa1788c0101e1dc6008000e23000000011403f00348849e08d34420f084922007d42c91003c002488010001044000000021dc7742e30ee2aa1618701dc01842b8fa858615c7742c30ae3aa1618571550b8c2b8aa85860896610e3044b30031822199038c100ee85c20806600610400000008001f50a04000f000020007742810003300008001800104000aa85020004000610002000007dfe67fe7bbff0fff6dcffbfff8ebffdfc3ff5ffe000002fef7f5f395ffffc7caaffeaa16157befe7eea9c7fffffd4e3bf8788a71ca8140538e000002947553a714a3aa8508a003fffc05000fe1e027ff3f777d3ff99ab7e9ffc3cc7f4f80fe01e27c07f003137eddebde9bf6aa1614ddbfffffa6ed3356393769102009bb4000004d81fe01e26c033003122288a91c8feebed7947f7550b0a3dbfffffd1ed8798b28f6c000004781fe01e23c0ff00911e03f80388f003c01845920620421c30f01010e03f8008850c14c18418a660c22000ffff0100019ab0080003cc403ffe01fff9c2430ce18d5fd57fc66afeaa16132249952099120ca944c1ffffffe60fc03fc3307e01e01983f000000c1278674c6091c33863048019c11812cca9c4c09005482601c01e823001fffe0180000ff00b1c00787658e003c0b257155eb1923880f08c91c00783640e203c3b207001e01900000f0008000038043091c13861848e01d30912cc89844892614a22449302711204981200824f08e9040f801f82201c003c01008e01c207fffffffc3ffd542fe1ffeaa1610ffe0001f87ff0000003fc5542fa1f03fc03c0f800001e06fdaa85bc37680001c1af2aa1670d7155ab586b8aa85ec354112a1418e203c3b0c7000e0d86380000ec31440787618a00140a0a8e0000f0424f0ce9821258634c1090c11a60848608c304240000981ffd542ca0feeaa17907b60000c83baaea5c41dd5542e20afeaa1630577556b082b8fffffc15c557af60ae2aad790571550bf82b8aa858415c5542c00ae2aa14005715509082b8aa848015c5540420ae2a802005714509082b8a0848015c4440c20ae20202105710100002b82a058415c1502820ae0a81400570450a082b822048415c1102000ae02a14105700001082b80000001585542c20aa2aa1610551550a002a8aa04801545142400aa0a814005504408002a0aa85801505542400a62aa1610531550a082982a050414c0500820a42aa1610521550308280aa85841405542c00a02aa1400501550900280aa05801405500400a00000000471550b08238aa850011c50424208e222061047101e1d823880808411c000000086203c3b04300060c8200aa8580100400040071c000040225995388112aea5440894650e204483087102241842881120000c405c1542820282aa1600121550b08080aa85840405542800200a8140010044080003f00000c01c5542c200e2aa1410070010a08030aa85840185442c200b4015820041550b08020aa85800105542800082aa1200041410900020808080010000000006c00c410021550b08010aa85000084440c20042020210020000000000fffffc0007fff800003fc03c0001e19d30000cca9c4000557af60002aa1610001550b00000aa85000005542000002a80000001410800000a00080000444080000220020000101e1d800080f0000004040400002020000000fe1ff80007f0f100002abd3c0000cd58e0000540b080002a050000011020000003cc59000001fe1800000f00c00000383400000003f000000004800000002000000000e0000000060000000028000000010000000006000000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 37 i)) 137438953471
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
noncomputable def U_0 : BT := (ns (ns (bq 32 0x3a7626b21379ae5174ec51642a14274ec516b19ba7628b21379a95174ec516b26f350a2ebc55d3b145909bcd028ba7628b21379915174ec516426f31ca2e9d8a2c854284e9d8a2c84e263545d3b145aca8509d3b145ac66e9d8a2cb3378ac51642714279a2aebd8a2c84de84f3d8a2c84d084f3d8a2c84c862145d3b145909bca828ba7628b213794f5174ec516426f266a2e9d8a2c84de4b945d7b145909bc94a8bbd628b58cde3b145909bd09deb145909a909deb145909a03f28bbd628b21378635177ac516426f0c200981ec8a3c9628b213780150) 0x1e4b145908d8f900260 [] (ns (bq 32 0x3a7628bc4d1deb145908d8fb293a7628bc4d1deb145908e90ddeb145e268ef58a2c846c7c949d3b145909bcc6a93a7628b58d1d3b1459668f158a2c84de86e9d8a2c84d086e9d8a2c84c862149d3ac346c7c89481e6174ec516426f31007585d3b145909c4c401b6177ac51642363e403d85d3b145909bcc400d6174ee097223643ca2f3d8a2f6337f2f4491eab145908d8f928ba7628b21379a95174ec516426f340a2ebd8a2c84de62145d3b825c89bc3f003607942af09d7923da15794e9c91d3ba462866e9d8a2e95909bd45ecb145908d8f900260) 0xef58a2c846c7f80f00370 [] (bq 32 0x1e13a7628b2137a93bd628b211b1f25274ec516426f340a4ebc59d3b145909bcc4293a7628b21379290c6c2f09d3b145909bd49deb145908d8f9293a7628b21379a95274ec51642a14374ec516b1a3a7628b21379885274ec516426f25218585deb145908d8f90596174ec516426f31015d85d3b145909bcc6a93a7628b59379880aac2ef58a2c846c7c829b0ba7628b211b18808cc2ef58a2c846c1f821b0bbd628b211b1f2078c2e9d8a2c84de6201db0bbd628b211b1f2064c2e9d8a2c84de6201830ba7628b21379a85274ec51642a14374ec5164271310a4ef58a2c84de1f817b0bbd628b211b1f2056c2ef5642363e41f812b0bbd628b211b1f2040c2ef58a2c84de8d80f00370))) 0xe9d8a2c84de6203280370 [] (ns (bq 32 0x3a7628b2135a1ba7628b2134a1ba76fec50d1d3b145909a10dd3b1459099d0dd3b906289950dd3b145909910dd3b1459098d0dd3b7f62868e9d952c849e86fd1bdb1446c86fd1c43143e462149d3b145909bca1293a7628b213792d5274ec516b1a3a7620b2137a1ba7628b213421ba75868c4f91295277ac511b1f21c6a4ef58a2c84de37949deb145907c855a93bd628b211b0a85277ac51641f21161f985deb145908d8f9293a75868d8f91290f8c2e9d8a2c84de6203db0ba7628b21379880f4c2e9d8a2c84de6203bb0bbd628b211b1f20e4c2e9d8a2c84de6203730ba7628b21379880dac2e9d8a2c84de6203300370) 0xe9d89ac84de6203f00370 [] (ns (bq 32 0xef5a392bbd6544afb459f18b3d71678e2cef459d58b3a9628b20d1deb145868d90ddeb145908c4f9293bd628b211b1ed5277ac51642363d6a4ef58a2c846c7a149deb145909bce4293a7720c5137a1ba7720c50f91b55274ec516425f4374edfd8a1a3a7654b211b1b45274ec516426f352a4e9d8a2c84de68149d3b145909bccfa93a7628b21379975274ec516b1a3a7628b213798d5274ee358a1a3a7628bdcd1d3b145ac68e9d8a2cb3478a2cebd8a2c84de6203f00370) 0xef5bbac846c7c83f00370 [] (bq 31 0x3bd628b212fa1bbd628b2127a1ba7628bd12321bbd628b2122a1ba7628b351e21ba7628bb51da1ba7628be0d1fe3a72577a2ce9d8a2f1347f8f0895fe3bd2577ac516423a4377ac5164239437f8f09bb1a3bd71c4aef5c612bbd7004aef5bf92bbd6ec4aef5b93143477ac517b1a3bd628bccd1fe3c2257f8ef495deb145e268ef58a2f03477ac51779a3bd628bb0d1deb145ac68ef58a2ca46c7c83f00370))))
noncomputable def U_1 : BT := (ns (ns (bq 32 0x1deb145e268ef58a2c84de86ef58a2c84b886ef58a2c84b486e9d8a2f84a686ef58a2c84a486ef58a2c849686e9d8a2ed4948d949deb145908d90aa93bd628b211b2085277ac5164236402a4ef58a2c846c7f949d3b1459a8d8fba93a7628bc4d1deb145908e90dd3b145e868ff1d392bbd1674ec51789a3fc7844aff1de92bbd628b211b1f65274ec51642363eaa4ef58a2c846c7d149d3b7668ac510dfe3c268a68ef5c412bbd68a4aef5a231459086ef58a2c850886e9d8a2f14e886ef58a2c84e67c83f00370) 0xef58a2c84e08d83f00370 [] (ns (bq 32 0xef58a2c846c7c850b0ba7628b213798812ac2e9d8a2c83e468149d3b145907f90dd7b145907c8c408b6174ec516423c4374ec5166a363e420585e13a7628b590df5bc2257de2cfb1de92bc874e4aef5c831459086e9d8a2f13477ac51642804374ec516427c4dea4f09d3b145909ad49e13a7628b210dd3b14590a6934293a7628bc4d1deb145909c10dd3b145e268ef58a2c84de8e949d3b7664cc510dfe3c264c68ef5bd92bbd64c4aef592b1459086e9dbfb1453486e9d8a2f152486ef58a2c852286e9d8a2f14e08d83f00370) 0xe9d8a2c84de6206e80370 [] (bq 32 0x3fc74e4aef459d3b145e268ef58a2c846c7c8ab30bbd628b211b1f22aac2ef58a2c846c7c8aa30bbd628b211b1f22a6c2ef58a2c846c7c8a930ba7628b211b1f22a0c2e9d8a2c846c7c8a7b0ba7628b214026f5274ec516423a4374ec51789a3fc7844aef58a12ba76104ae9d722c846c7c949d3ac346c7c8c41346174ec51642363e44cd85d3b145908d8f912e6175ec51642363e44a585d3b906289bd0dd3b906287c8c41236177ac51642363e447d85deb145908d8f911e6177ac51642363e4a4e9d8a2c84be86e9dbfb143474eca96423631043585deb145908d8f91066174ec516426f340a4ebd8a2c84de6206f00370))) 0xe9d8a2c84747c8ab00370 [] (ns (bq 32 0x3f274ee358a21ba771ac514721ba7628b594221baf628b2137a1bcf628b212fa1ba7628b58d1d3b1459668f158a2c847e86f3dbfb143479a2cebd8a2c846c7c949e7b145908d8f4293cf628b211b1dc5274ec517b9a3a7628b5937a1ba7628b21341ae5274ec516426f352a4e9d8a2c84de68149d3b145909bcce1886174ec51642464374ec517a2363e455d85d3b14590a0137a93a7628b213821ba7628b2137a3a5274ec51789a3bd628b2137a365274ec516423a4374ec51789a3bd628b211b1f65274ec51789a3fc74e4aef58a2c84747c8ab00370) 0xe9d8a2c846c7f0c400370 [] (ns (bq 32 0x1deb145908d8f91926174ec51642363e464585d3b145908d8f918e617a2e9d8a2c84374ec51642a74374ec516428e4dea4e9d8a2c84de87949d3b145908d90aa93a7628b211b1fe5274ec51642844374ec516423f3e4a4e9d8a2c84de6b8c6b0bd174ee358a21bd174ec516b21beb7a24afb1e792bd17624af3859d7ba72574ee1d8a2c84374ec516b2a74374ec516b28e4dea4f45d3b145909a149d7b145909bd1b293a7628b5937a1e5274ec51642684374edfd8a23643aa4e9d8a2d646c85d49d3b145ac8d90aa93a7628b58d1d3b1459668f158a2c846c7f8c400370) 0xe9d8a2f146c7c8c900370 [] (bq 28 0xef459d3b145e268e9d8a2ed3474ec51669a3bd6284ae9d89ac846c7c949d3b145909bce51ae6174ec51642744374ec5178a363e46b585d3b145908e90dd3b145f08d8f91ac6177ac51642363e46ad85d3b90628b2137a93a7628b2137a365274ec516423642ea4e9d8a2c850886e9d8a2c84de86e9d8a2d63474ec51642363e46a585d3b145ac8d8f91a86177ac51642363e469585deb145908d8f91a16174ec516426f46ca4e9d8a2c84de86ebc59d3b145908d8f91a06174ec51642804dea4e9d8a2c84747c8c900370))))
noncomputable def U_2 : BT := (ns (ns (bq 32 0xe9dc831460686fc1d392ba774c4ae9daab143474ec51752c84374ec51642804374ec51642794dea4e9d8a2c850096949d3b145909c10dd3b145909bd1d293a76f6c5181a1ba7628bc4d1deb145909bd1b293a7628b211d21ba7628bc4d1deb145908d8fb293a7710c5181a1ba768ac516421ba7718c50d1d3b47590a010dd3b145909d10dd3b145909190dd3b145908f10dd3b145908ed0dd3b145e268ff1d392bbd1674ec516423a4374edd98a1a3a76eec0cd1d3b145f068e9d8a2f446c7c8d700370) 0xf3d8a2c846c7c8de80370 [] (bq 32 0x3dd74edd8d1d3b7666cc510dee0b3d177a4af7459ee3a7628bc50ded8b3cf7844af7459ee0b3db167a22cf3dde92bc27604af2859e13af257a2ea895ed0b3ca74e4ae9dd212bbd66c4aef59ab14347f8f0895deb1461668ef58a30a3474ec51749a3bd628b696421bcf628b214c21bbd628b2144a1bbd628b21442365277ac5164236434a4ef58a2c846c864f900370)) 0xf71d3b145908e8f900370 [] (ns (bq 32 0x3bd6284ae9d722c83e435549deb142574eb911b1f2180a4e9d8a2c83e429949d3b1446c7c852a93bd5908d8f909f0fcc2e9d8a2c84de62031b0ba7628b21379880c2c2c51642363e4695498a2f646c7c83f0266174ec517b1a3bd6284ae9d722c846c7c80f30bd1628b211b1f202ec2c51642363e41f809804707e0f75d3b14590a4f75d3b14590a0149e8ba7628b213e26f6179ef0895ee0b3d177ac516426f46cc2f3de13145908d8ff30bd174ec5178a1bdc167a2ef58a2c846c7d985eeba768a68e9da2b36628b2149e8ba7628bc50dee0b3d177a4af75d3b145908e8f900370) 0xe9d8a2f63e43543f00470 [] (bq 16 0x74ec4895d3b112574ec0895d3ae52574eb91642363e4a4e9d8a2c84de63549d3b145ac68f198a2c84de86e9d8a2c84d086e9d8a2c84cc86e9d6426c46c62149d3ac346c7c8c0a93a75868d8f91295274ec517b1a3bd6284ae9d722c846c3783f00470)))
noncomputable def U_3 : BT := (ns (bq 32 0x79eb211b1f231027d85d3b145908d8f9293a7628b211b0de12ec2e9dc812ba7704c5181a6f5274ec517c9a3a7628bd8d1deb142574eb916426f4374ec517b25246ca4e9d8a2c846c81949d3b145e268ef58a2c846c7d949deb142574eb916426f4374ec51789a3bd628b211d21ba771ec50d1d3b145f268e9d8a2f7347f8e9c95d3b145ec68ef58a2f13474ec51781a3a77204ae9dc12e4347d6f0895fe3bc257f2e9c95deb38257b62cef58a2c846c7c83f00470) 0xe9d8a2363e46946000470 [] (bq 25 0x7a2d7c95e8b37257b62cf4059e78b3ce167602cebd8a2c846c7c949e8b145908d8f41886174ec51642363e459985e7b145908d8f91606174ec516423a4374ec51789a3bd628b211b1f22acc2e9d8a2c846c7c8aab0ba7628b211b1f2262c2f3d8a2c846c7c894b0bcf16760c51642363e43b585d3b145908d8f90ea6174ec516423634aa4e9d8a2c846c68149e78b3af628b211b1881bcc2e9d8a2c83e46946a80470))
noncomputable def U_4 : BT := (ns (bq 32 0x3d674e4aef5a83143479ec51819a3d174e4ae9da82e459086f3d8a2c853686e9d8a2c85148d949deb142574eb916423643c7c985d3b145908d8f91af6174ec51642804dea4e9d8a2c848a86e9d8a2c847486e9d8a2f33474ec51789a3cf1677ac51642363e46b985d3b145908d8f91a96174ec51642363e469985d3b145909bd0dd3b145909491b293a7628bd8d1fe3a72574ec51642363e469585d3b145908d8f91a06179ec51642363e464985d3b54628b2137a93cf628b2137a365279ec51642363fca4e9d8a2d651c86f458a2c84be86f45bfb1446c7c8c400470) 0xf45da3145908d8f900470 [] (ns (bq 32 0x7f8e9c99d3b145908d8f907e6274eb211b1f20fc09589d3b145908d8f90206274ec51642363e40780bb8ba7628b211b1f20fcc4e9d642363e41f8128167177ac51642363e41f80a38bbd628b211b1f20fc04dc5eeba7628b211b1f26274ec51642363e46b808b8ba7628b21379880fc041c5e13a7628b211b1f26274ec51642363e46200738ba7628b211b1f2310035c5d3b145908d8f907e014e2f45d3b145908d8f9313a7628b211b1f20fc02402403a7628b211b1f234ac2f3d8a2c846c7c8c430ba7628bd8d1deb142574eb91642363e41f802b83a7704c5181a3643cc2f45d392ba76a0c517b21bfc7a2f08d1eebcf2579ef0895ee0b3d177a4af45de3145908d8f900470) 0x74ec5166a363e41f80b80480 [] (bq 3 0x1d3b145909bd1b29ba7628b211b1f75374ec516423c3e41f80b80480)))
noncomputable def U_5 : BT := (ns (ns (bq 32 0xe9d8a2c846c7714dd3b145909bce41886274ec51642363e460589d3b145908d8f917a6274ec51642363e45c189d3b145908d8f91626274ec51642363e456589d3b145908d8f914c6274ec51642363e44f189d3b145909bd1b29ba7628b211b1fe5374ec51642363eca6e9d8a2c847488e9d8a2f1357f8e9c99de8bba7628b20d5d3ac855c8d8f91296274ec516426f31037989d3b145908d8f90af6274ec51641f231022d89deb145908d8f907e6274ec516423631010d89d3b145909bcc402f6274eb211b1f23100940f38ba7628b211b1f2310075c5d3b145908d8ff29ba7628b211f9f2310c4e9d8a2c84de6203f313a7628b213798803c06dc5e8ba7628b211b1f26274ec51642363e46b80b80480) 0x74ec51642363d06200f00480 [] (bq 32 0x1d3b145908d8fb29ba77104ce9da231459088e9d8a2c850888e9d8a2c84e688e9d8a2c84be88e9d8a2c849e88e9d8a2c848a88e9d8a2c847c88e9d8a2c847488e9dc6133a76fe4ce9db93143574ec517b1aba7628bccd5d3b145e26ae9d8a2d63574ec51659aba7628b28d5d3b772674ed1c99d3b2a267962ef145dde8bbb71774ec5099d3b082674eb91641aba7628b0d1b223a7628b21189f25374ec51642363da6200f00480)) 0x74ec51642363f66200f00480 [] (ns (bq 32 0x1fe0bbcf7844cf085ddeba72674ed718a1aba7628c24d5d3b145f6b2111d3b14590a6111d3b145909ed1b1f26274ec51642363e46f589d3b145908d8f91b46274ec51642363e46a189d3b145908d8f919e6274ec51642363e465989d3b145908d8f91906274ec51642363e463589f63a72674ee418a2c84474ec51642804dea6e9dbd933a764ac5164223a7628b2148a23a7628b2138a23a7628b2137a23a7628b212d223a7628b2129223a7628b2125a365374ec516423642aa6e9d8a2c846c8214dd3b145908d900a9ba7628b211b1fe5374ec51642363fa6200f00480) 0x784e9d8a2c846c7f80f00480 [] (ns (bq 32 0x1d3b145909bcc6a9ba7628b58d5d3b145909bcc429ba7628b21379290fcc4e9d8a2c84de6202a82f71784e9d8a2c846c7c989d3b145909bd1b29ba7628b211b1fe5374ec51642363e462189d3b145908d8f913c6274ec51642363e44a415b8ba76544ce9d8a2c846c7c8c402a7177ac51642363e41f814b8bfc7844cef58a2c846c7c83f026717a2e9d642363e4a6e9d642363e46b8c4313c274eb211b1f25374eb2137a364474eb211b1f2310a6e9d642363e44a43f0257174ec516426f3101f811b8ba7628b211b1f2310085c5e13a7628b211b1f26274ec516426f46ca6e9d8a2c846c7f94dd3b145908d8f91886274ec51642363e44a589d3ac846c7c8c4025040e2e9d8a2c846c7c8c401f71784e9d8a2c84de8d80f00480) 0x77ac51642363e41f81780480 [] (bq 7 0x1d3b145909bd0f29ba7628b211b2155374ec51642363fca6e9d8a2c850888e9d8a2c847e7c94dd3b145909bcd718862784e9d8a2c84de1f81780480))))
noncomputable def U_6 : BT := (ns (ns (bq 32 0x1d3b145908d8c429ba7628b211b1290fc10dc5d3b145908d8f9188082e2e9d8a2c846c7c8c40407174ec51642363e46201fb8ba7628b211b1f23100f9c5d3b145908d8f918807ae2f09d3b145908d8f9313a7628b2137a365374ec516423641aa6e9d8f133a7628b211b1f2310c4e9d8a2c846c7c89483c7174ec51642363e46201db8ba7628b211b1f23100e5c5d3b145908d8f9188070e2e9d8a2c84de8d94dd3b145908d8f918806ce2e9d8a2c84de6203f0347174ec51642363e462019b8bc274ec51642363e4c4e9d8a2c84de8d94dd3b145908d904a9ba7628b211b1f2310c4e9d8a2c846c7c8b1313a7628b211b1f22520c9c5d3b472674ec51642363e462018b8ba7628b211b1f23100c1c5d3b145908d8f91a8627a2e9d8a2c84474ec51642a74de6201780480) 0x784e9d8a2c846c1f82180480 [] (bq 32 0x74ec51642363e46202e38ba7628b211b1f2310169c5e13a7628b211b1f26274ec516426f46ca6e9d8a2c846c8594dd3b145908d8f91886274ec51642363e45c189d3b145908d8f91290b2e2e9dbb933a7628b211b1f2310161c5d3b145908d8f91880aee2e9d8a2c846c7c8c40567174ec51642363e463589d3b145ac8d8f91886277ac51642363e41f82ab8bc274ec51642363e4c4e9d8a2c84de8d94dd3b145908d8f91886274ec51642363e44a429b8ba7628b211b1f2310149c5d3b145909bcc407e0a2e2e9d8a2c846c7c83f04f7177ac51642363e41f82738ba7628b211b1f20fc131c5d3b145908d8f91ae096e2e9d8a2c846c7c8c404a7174ec51642363101f823b8ba7628b211b1880fc115c5d3b145908d8c407e088e2f45d3b145908d94dd3b145908d8d71886274ec51642363102182180480)) 0x74ec51642363e46202f00480 [] (ns (bq 32 0x1deb145908d8f907e0d4e2e9d8a2c84de8d94dd3b145908d8f91880d2e2e9d8a2c846c7c8c40687174ec51642363e462033b8ba7628b211b1f2310199c5d3b145908d8f91880cae2e9d8a2c846c7c8c406471784e9d8a2c846c7c989d3b145908d8f91a06274ec516426f46ca6e9d8a2c84de88ebc5dd3b145908d8f91886274ec51642363e44a589d3b145909bcc40de6274ec51641f231022d89d3b145909bcc407e0c6e2e9d8a2c846c7c8c406271784e9d8a2c846c7c989d3b145908d8f91a96274ee418a2c84dea6e9d8a2c84de8d94dd3b145908d90ba9ba7628b2142223a7628b2137a23a7628b58d5d3b145908d8f91886274ec51642363e44a589d3b145909bcc407e0c2e2e9d8a2c846c7c8c40607174ec51642363e46202f80480) 0x74ec51642363e46203600480 [] (ns (bq 32 0x74ec51642363e424589d3b145907c8c408e6274ec51641f231023589d3b145907c8c408c62784e9d8a2c83e4a6e9d8a2c84de88e9d8a2c83e46214dd3b145907c89488b6277ac51642363e41f83f38ba7628b211b1f23101f5c5fe3c226784e9d8a2c846c7c989d3b145909bd1b29ba7628b20d5d3b145868d911d3b145908c4f929ba7628b211b1ed310c4e9d8a2c846c7c8c0b13fc74e4ce9d8a2c846c7c89487c7174ec51642363e46203db8ba7628b211b1f23101e9c5d3b145908d8f91880eee2e9d8a2c84de6203f0767177ac51642363e41f839b8ba7628b211b1f2310c4e9d8a2c846c7c8948727174ec51642363e462038b8ba7628b211b1f23101c1c5d3b145908d8f91880dee2e9d8a2c846c7c8c406e7174ec51642363e46203680480) 0x74ec51642363e424c3f00480 [] (bq 7 0x74ec51642362522a189d3b145907c8c40a66274ec516426f31028d89deb145908d8f909f62784c51642363e427989d3b1446c7c8c409c6274ec51642363e42503f00480))))
noncomputable def U_7 : BT := (ns (ns (bq 32 0x3a76288d8f91881a6c4e9d8a2363e462069313a76288d8f91881a2c4e9d8a2c84de62065b13a75908d8f9188194c4e9d8a2c84de62064b13a7628b20f918818cc4e9d8a2c846c62061b13a7628b211b188184c4e9d8a2f13577ac5099d3ae45908d8f90c06274ec51642363e42fd89d3b145907c8c40bd6274ec51641f23102f189d3b145909bcc40bb6274ec51642363102e989d3ac846c7c8c40b76274ec51642363e42d589d3b145908d8f90b46274ec51642363e42c989d3b145908d8f90b16274ec51642363e42c189d3b145909bd1b29ba7628b211b1f215ec4e9d8a2c846c7c857313a7628b211b1f215ac4e9d8a2c83e462056313a7628b20f91885374ec51641f22522ad89d3b145908d8c40aa6274ec51642363102a43f00480) 0x77ac51642363e43543f00480 [] (bq 32 0x3bd628b211b1f224ec4e9d8a2c846c7c892b13bd628b211b1f2248c4e9d8a2c846c7c88bb13bd628b211b1f222cc4e9dc83144de88e9dc83143e46208a313a7628b20f9188226c4e9d8a2c84de62089313bd628b211b1f2220c4e9d8a2c846c62082b13a7628b211b188208c4ef58a2c846c7c94dd3b1459097d11d3b7f6286ae9d952c846c62080b13bd628b211b1f21f0c4ef58a2c846c7c87a313145908d8f918853628b211b1f22523cd89deb145908d8f90ed6274eb211b1f23103a189d3ac846c7c8948e76274ec516426f31039589d3b1446c7c8c429ba76288d8f91291c6c4e9d8a2363e462071313c274ec516426f5377ac51642363e4a6e9d8a2c84de6214dd3b145909bc948de6274ec511b1f231036c3f00480)) 0x77ac51642363e44a03f00480 [] (ns (bq 32 0xef45dd3b145e26ae9d8a2f03574ec51779aba7628bb0d5d3b145ac6ae9d8a2ca357f8f0899fe3bd267f8e9c99d3b772674ed7c99d3b472674ecdc99d3b2a2674ec7499de8bbbb177722eedc5dda8bba76284ce9d882c8357f8e9c99d3b145866ae9d642af46c88ff1d3933a7628b21189f2537f8e9c99d3b145908d8f6a9ba7628b211b1e85374ec516426f3904a43f00480) 0x7f8e9d78a363e44a43f00480 [] (ns (bq 32 0x77a2ee9d8a2c84de88e9d8a2c84b488e9d8a2c84a488e9d8a2c84968d94dd3b145908d90aa9ba7628b211b2085374ec5164236402a6e9d8a2c846c7f94dd3b145908e911d3b145e26aff1d3933bd1774ec51642363eca6e9d8a2c846c7d14dd3b882674ed118a2c84474ec51642844474ec51642734474ec516425f4474ec516424f4474ec51642454474ec51789abfc74e4cef45dd3b145908e911d3b145908e511d3b8c2674edfc99d3b726286ae9d8a2f63574ec5179a363e44a43f00480) 0x7f8e9d6426f46c4a43f00480 [] (bq 7 0xe9d8a2c84e088e9d8a2c84de8e94dd3b7b2674ec958a2c84474ec51642914474ec51642704474ec5178a6f46c4a43f00480))))
noncomputable def U_8 : BT := (ns (ns (bq 32 0x1d3b145909bd1b29ba7628b211b1f2298c4e9d8a2c846c7c8a5b13a7628b211b1f2292c4e9d8a2c846c7c8a4313a7628b211b18828ec4e9d8a2c846c7c8a2b13a7628b211b1f2288c4e9d8a2c846c7c8a1b13a7628b211b1f2284c4e9d8a2c846c7c8a0b13a7628b211b1f227ac4e9d8a2c84de8d94dd3b145908d8fb29ba7628b2123223a7628bd0d5fe3a72674ec51642363e44f189d3b145908d8f913b6274eca899d3b145908d8f913a6277ac51642363e44e589d3ac846c7c8c41376274ec51642363e44d989d3b145908d8f91356274ec51642363e44c989d3b145908d8f912d6274ec51642363e44b189d3b145908d8f912b6274ec51642363e44a989f63a72674ee418a2c84de4a43f00480) 0x74ec51642363e45343f00480 [] (bq 32 0x74ec51642363e45b189d3b145909bd1b29ba7628b211b1f22d6c4e9d8a2c83e4620b4b13a7628b21379882cac4e9d8a2c846c7c8b2313a7628b211b1f22c6c4e9d8a2c84de88e9d8a2c84a68d94dd3b145908e911d3b145f06aff1d3933a7628b211b1f22c4c4e9da3933a7628b211b1f22c2c4ef58a2c846c7c8b0313a7628b211b1f22bcc4e9d8a2c846c7c8aeb13a7628b211b1f22b8c4e9d8a2c846c7c8adb13a7628b211b1f22b4c4e9d8a2c84de88e9d8a2c84948d94dd3b145908ed11d3b145da6aff1d3933a7628b211b1f22b2c4e9d8a2c847488e9d8a2f13577ac51642363e455989d3b145908d8f91516274ec51642363e45383f00480)) 0x74ec51642363e45b43f00480 [] (ns (bq 32 0x3a7654b211b1c45374ec516426f31a62189d3b145908d8f91876274ec51642363e461989d3b145908d8f91856274ec51642363e461189d3b145908d8f91836274ec51642363e460989d3b145909bd1b29bbd1774ec51641aba7628b0d1b223a7628b21189f25374ec51642363da60589d3b145908d8f917b6274ec51642363e45e989d3b145908d8f91796277ac51642363e45e189d3b145908d8f91776274ec51642363e45d989d3b145908d8f91756274ec51642363e45cd89d3b145908d8f91726274ec51642924474ec516426f46ca6e9d8a2c84e888e9d8a2f1357f8e9c99d3b145908d8f91706274eddc99d3b145908d8f916f6274ec51642363e45b83f00480) 0x74edfd8a2363886203f00480 [] (ns (bq 32 0x1d3b145908d8f729ba76544ce9d8a2c83574ec5161a364474ec51642313daa6e9d8a2c846c7b14dd3b145908d8f529ba7628b211b1e95374ec51642684474edfd8a1aba7628b211b1e85374ec51642363cea6e9d8a2c846c7994dd3b145908d8efa9ba7628b211b1de5374ec51642363baa6e9d8a2c846c7714dd3b145908d8eda9ba7628b211b1da5374ec516424f3b2a6e9d8a2c83e47554dd3b145909bcea29ba7628b21379d35374ec51642363a4a6e9d642363e47354dd3b145909bce529ba7628b21379c95374ec516426f4474ec516425a4474ee318a1aba768eb20f91c85374ec516425f3886203f00480) 0x74ec51642363de6203f00480 [] (bq 7 0x1d3b145908c111d3b145908a111d3b1459089d11d3b1459089911d3b14590894f929ba7628b211b1f15374ec51642363e06203f00480))))
noncomputable def U_9 : BT := (ns (ns (bq 32 0x1ef8bbcb1778a2eef45ddd8bbb91776e2eed45dd78bba717728c5099d3b132674eb95641aba7628b1cd5d3b1458c6ae9d8a2c53574ec51621aba76ee4ce9d8a2c33574ec515e1aba7628aecd5fa3145746ae9d8a2b93574ec515a9aba7590ac0d5d3b7755c8d911d3b145908d511d3b145908d111d3b145908cd11d3b145908c911d3b472674ec51642313e46203f00480) 0x7d2c51642363e46203f00480 [] (bq 32 0xe9d8a2ed3574ec51761aba7628b5cd5d3b145ac6ae9d8a2d53574ec516a1aba7628b48d5d3b145a06ae9d8a2cf3574ec51669aba7628b2cd5d3b145946ae9d8a2c93574ee4499d3b832674eddc99d3b592674ed4499d3b4c2674ed1c99d3b3f2674ecf499d3b312674ecb499d3b2c2674eca899d3b212674ec7c99d3b1e2674ec6c99d3b182674ec5d642363e46203f00480)) 0x74ec51772363e46203f00480 [] (ns (bq 32 0x74ec51789abfc74e4cef45dd3b145908e911d3b145908e511d3b145908e111d3b145908dd11faba76ee6ae9dc63473574edfd951aba77304ce9dc7933a771a4ce9dc6133a77024ce9dbf933a76ec4ce9db93143574eddd819aba7628be4d5d3b145f06ae9d8a2f73574ec517b1aba7628bd4d5d3b145e86ae9d8a2f33574ec51791abfc74e4cef45dd3b145e26ae9d8a2f03574ec5177a363e46203f00480) 0x74ec516423b3e46203f00480 [] (ns (bq 32 0xe9d8a2c855288e9d8a2c854088e9d8a2c852888e9d8a2c850a88e9d8a2c850888e9d8a2c850688e9dc63143574ed1d642804474ec51642754474ec51642744474ec51642734474ec51642724474ec516b26f4474ec51642684474ec51642624474ec51642604474edfd8a1aba76544ce9d8a2c84be88e9d8a2c84b088e9d8a2c84a088e9d8a2c849e88e9d8a2c849c88e9d8a2c848c88e9d8a2f33574ec51642454474ec51642444474ec51642434474ec51642404474ec516423e4474ec516423d4474ec516423c3e46203f00480) 0x74ee218a2ae3e46203f00480 [] (bq 7 0x74ee2c99d3b8a2674ee2499d3b882674ed2899d3b452674ed118a2c83e46203f00480))))
noncomputable def U_10 : BT := (ns (ns (bq 32 0x1d3b145908d904a9ba7628b58d5d3b145908d90429ba7628b211b2075374ec516423640ca6e9d8a2c846c8114dd3b145908d901a9ba7628b211b2025374ee418a2c84474ec5164236402a6e9d8a2c846c8014dd3b145908d8ffa9ba7628b211b1fe5374ec51642363faa6e9d8a2c846c7ed4dd3b145908d8fd29ba7628b211b1f95374ec51642363f0a6e9d8a2c846c7dd4dd3b145908e911d3b145e26aff1d3933bd1774ec51642363eca6e9d8a2c846c7d14dd3b145908d8f9a9bec74ee30d5faba77106ae9db934462888e9dc431460688e9dc4377357d8e9da3ac83e46203f00480) 0x74ec51642364146203f00480 [] (bq 32 0xe9dc63143574ed1c99d3b1459096911d3b1459095d11d3b1459095911d3b1459095511d3b1459095111d3b1459094d11d3b145ec6ae9d8a2c84a488e9d8a2c84a288e9d8a2c849a88e9d8a2c849888e9d8a2c849688e9d8a2c849488e9d8a2c84928d94dd3b145909bd11d3b145909b918a9ba7628b2137a2c5374ec516426f446a6e9d8a2c84de8814dd3b1459097d11d3b7f6286ae9d952c846c8794dd3b145908d90ba9ba7628b211b2165374ec51642844474ec516423642aa6e9d8a2c846c8514dd3b145908d90929ba7628b211b20d5374ec51642364166203f00480)) 0x74ec516425b46c6203f00480 [] (ns (bq 32 0x3a7628b214aa23a7628b2149a23a7628b2149223a7628b2148a23a7628b2148223a7628b2138a23a7628b2138223a77304ce9dc6133a76fe4ce9db93143574ec517c9aba7628bd8d5d3b145e66ae9d8a2f13574ec516b1aba76ee4ce9da6133a768e4ce9d95133bd1774e2ee518a2c83574ec5161a6f4474ec516426e4474ec516426d4474ec516426c4474ec51642684474ec51642664474ec51642654474ec516425e4474ec516425d46c6203f00480) 0x74ec516429646c6203f00480 [] (ns (bq 32 0xe9dc1133a7656c5164223a7628b2137a4f5374ee418a2c8496a6e9d8a2c84de9154dd3b145909c111d3b145909bd1d29be274edfcd5faba76f66ae9db932562888e9dbdb1460688e9dbdb77357c4e9d951aba772e4ce9dca933a76fc4ce9dbe933a76f84ce9dbd933a76964ce9da4933a76504ce9d93933a764c4ce9d92b1459088e9dbdb1455c88e9d8a2c855088e9d8a2c854288e9d8a2c853e88e9d8a2c853c88e9dbfb143574eca96429b46c6203f00480) 0x74ec51642804b46203f00480 [] (bq 7 0xe9d8a2c84f288e9d8a2c84e69bd4dfaba7628b213429be274ec5164223a7628b214da23a7628b2137a5f537d8e9d8a2c84b46203f00480))))
noncomputable def U_11 : BT := (ns (ns (bq 32 0x74ec51642a1508a6e9d8a2c852c88e9d8a2c85229cd4dfaba7720c5111d3b90628c0d11d3b90628b8111fc0bbf0177d82efac5de30bbb174e4ce9dd3133a77264ce9dc8133a77104ce9dba933a76d24ce9daa933a768c4ce9da23143574ec51881aba7628c34d5d3b145d46ae9d8a2d83574ec516b2c84474ee418a2ae4474ec51642ab4474ec516428c4474ec51642844474ec51642804474ec516427e4de6203f00480) 0x74ed1192b145906203f00480 [] (bq 32 0xef58a2c846c7c8d7313a7628b211b1f2352c4e9d8a2c84de8d94dd3b145908d90aa9ba7628b2142223a7628b211b1f2350c4e9d8a2c846c7c8d0313a7628b211b1f233ec4e9d8a2c84de8d94dd3b145908d8f919e6274ec51642363e466989d3b145908d8f91996274ec51642363e465d89d3b145909bd11d3b1459092d1b29ba7720c5164223a7628b211b1f232cc4e9d8a2c846c7c8cab13a7628b211b1f2328c4e9d8a2c846c7c8c9b13a7628b211b1f2320c4e9d8a2c84de8d94dd3b145908d90429ba7628b2137a23a7628b58d5d3b145908d8f918d6274ec51642363e463189d3b145908d8f918a6274ec51642363e462589d3b977106ae9dc437b3574ed2da23145906203f00480)) 0x74ec5178a363e46b83f00480 [] (ns (bq 32 0x1e13a7628b211b1ec62784e9d8a2c84474ec516429a46c7a189d3b145908d8f91e26277ac51642363e478189deb145908d8f91d962784e9d8a2c84dea6ef58a2c846c7c8e4313bd628b211b1f2388c4ef58a2c846c7c8e1b13a7628b211b1f2380c4e9d8a2c84de8d94dd3b145908d8f91bd6274ec51642363e46f189d3b145908d8f91bb6274ec51642363e46e989d3b145908d8f91b86274ec51642363e46dd89d3b145908d8f91b66274ec516426f46ca6e9d8a2c846c7c8dab13a77044ce9d95b1459088e9d8a2c84de8d94dd3b1459093d11d3b145908d8f929ba7628b211b1d9368c4e9d8a2c846c7c8d9b13a7628b211b1f2364c4e9d8a2c846c7c8d8313a7628b214026f5374ec516423a3e46b83f00480) 0x784e9d8a2c846c7b43f00480 [] (ns (bq 32 0x1d3b145e26aef58a2c853688e9d8a2c853488e9dbfb143574eca899d3b14590a6111deb14590a3911d3b14590a1d11d3b14590a0511d3b145e26aef58a2c850088e9d8a2c84fe88e9d8a2c84f888e9dc63143574ed1c99d3b145909ed11d3b145909d911deb145909bd11d3b145e26aef58a2c847488ef58a2c846c8d94de13a7628b211a29bfc7844cf09d3b145908c54dd3b145908d915a9bbd628b211b2295377ac5164236448a6ef58a2c846c8794dd3b145e26aef58a2c846c7d94ddeb145908d8f91f2627f8f098a2c846c7b43f00480) 0x74ec516429c46c7c83f00480 [] (bq 7 0x1e13a7628b1d11fe3c226784e9d8a2c34477ac51642bd4477ac51642ba4477ac51642ae4474ec51642a246c7c83f00480))))
noncomputable def U_12 : BT := (ns (ns (bq 32 0xe9db5933a76c64ce9db0933bd6c04ce9dae133bd6a04ce9da7933bd6904ce9da1133bd6704ce9d9a133bd6564ce9d91933bd628c50d5fe3c2267f8e9c99de8bba7628c24d5deb1460e6ae9d8a3053577ac51819aba7628c00d5d3b145fe6ae9d8a2fd3574eddc99d3b145f66aef58a2f13574ec51759aba7628ba0d5d3b145cc6ae9d8a2e33577ac51702c846c7c83f00480) 0x74edb58a2c846c7c83f00480 [] (bq 32 0x7f82efe85dfa8bbef177d82ef945df10bbdc177a22ef085ddebbd26784ed099f70bbe4177b02ef205de18bbc2177822ef005ddf8bbbe1777a2eeb05dd53a72674ee8899d3b9e2674ee6899deb902677ae0899deb782674edc18a2c846c7c83f00480)) 0x79ef098a2c846c7c83f00480 [] (ns (bq 32 0x784e9d8a2c84c4a6f09d3b1459088e9d8a2c853097d4de13a7628b2127a9bc274ec5164245537842eef5d3b143574ec51819aba7628bc56423a53784e9dc79abc274ee30d5e13a77026af09d3b7f35784e9dbb1abc274edc8d5d3b726b8c5111d3b76628c2511e13a7628bd911e13a7628bcd11e10bbbd74ec5178a23c274ec516b223fc784de0d5e13a76ee6aff1e134835784e9da39abfc784cacd5e13a76546aff05dfa0bbeb177c2f098a2c846c7c83f00480) 0x784e9d8a2c84e67c83f00480 [] (ns (bq 32 0x784e9d8a2c8522a6ff1e1133c21777ae9c99d3b5c6286ae9d8a3093574ec517dac84474ec516429c4474ec51642984474ec516427b4dea6f09d3b145909754de13a7628b2111d3b145909ed2d29bc274ec516425253784e9d8a2c84968d989e13a7628b211b21562784e9d8a2c846c82189e13a7628b211b20162784e9d8a2c846c7f989e10bbbd74ec50d5d3b146066ae9d8a2f15908d8fb313c274ee24d5e13a77106af09d3b4535784e9c99d3b5c688c5111d3b45628c2511d3b88628bed6429bc274ec51642845374ee418a3035007c83f00480) 0x74ee098a3035368d83f00480 [] (bq 7 0xf09d3b7c35784e9dbd9abc274ec98d5e13a72674ed7192b144474ec998a3094474eded8a2fb5908d83f00480))))
noncomputable def U_13 : BT := (ns (ns (bq 32 0x1d3b145908d8f91ae6274ec51642363e42cc57b8bc274ec51642363e4c4e9d8a2c846c7c8deb13a7628b2137a365374ec51642363e462189d3b145908d8f9129142e2e9d8a2c846c7c8c40a07179ec51642363e46204fb8bd1628b211b1f2310279c5d3b145908d8f918813ae2e9d8a2c846c7c8c409a7174ec51642363e46204c38ba7628b211b1f231025dc5d3b145908d8f918812ce2e9d8a2c846c7c8c4095717a2e9d8a2c84474ec516421e3e4a6e9d8a2c83e46b8c408b7174ec51642363e462044b8ba7628b211b1f2310221c5d3b145908d8f918810ce2e9d8a2c846c7c8c40857174ec51642363e46204238ba7628b211b1f231020dc5d3b145908d8f9188102e2e9d8a2c846c7c8c40807174ec51642363e46203fb8bf0177d8f09d39abc274ee418a2c853784e9d8a2c85009bc3f00480) 0x7a2e9d8a2c846c7c85780480 [] (bq 32 0x74ecad8a2c84474ec516426f46ca6e9d8a2c849e88e9d8a2c846c7c94dd3b145908d8ec9886274ec51642363e44a486b8ba7628b211b1f2310431c5d3b145908d8f9188214e2e9d8a2c846c7c8c41097174ec51642363e46208438ba7628b211b1f231041dc5d3b145908d8f91886274ec51642363e44a48338ba7628b211b1f2310409c5d3b145908d8f91881fee2e9d8a2c846c7c8c40fd7174ec51642363e46207d38ba7628b211b1f23103c1c5d3b145908d8f91881d8e2e9d8a2c846c7c8c40e07174ec51642363e468189e8ba7628b2137a9ba7628b2137a1e5374ec51642363fca6ebd8a2c846c7c94dd3b145909bcd71881bce2e9d8a2c846c7c8c40dd7174ec51642363e46206bb8ba7628b211b1f235c331c5d3b145908d8f9188188e2e9d8a2c846c7c8d70b87174ec51642363e46205980480)) 0x74ee098a2c846c6208680480 [] (ns (bq 32 0x1d3b145908e911d3b145e26aff1d3933bd1774ec51642363e455989d3b145908d8f91556274ec51642363e455189d3b145908d8f91536274ec51642363e454989d3b145908d8f9134252e2e9d8a2c84de8d94dd3b145908d8f9188246e2e9d8a2c846c7c8c41227174ec51642363e46209038bc274ec51642363e4c4e9d8a2c846c7c8cb313a7628b2137a23a7628b2125a365374ee418a2c84474ec51642363e462189d3b145908d8f912923ee2f09d3b145908d8f9313a7628b2148a23a7628b2137a365374ec51642734474ec51642363e462189d3b145908d8f912923ce2e9d8a2c846c7c8c411d7174ec51642363e46208c38ba7628b211b1f2310445c5e13a7628b211b1f26274ec51642363e46d08680480) 0x74ec51642363ec5589480480 [] (ns (bq 32 0x74ec51641aba7590ab91b1f23104d1c5d3b145908d8f9188262e2e9d8a2c846c7c8c41307174ec51642363e462097b8bd174ec516426f46cc4f45d3b145908d8fb313d174ec516423a537a2e9d8a2f1447f8f45d39abdc177a2ef499ee8bbdc177a22ef3dd3933a766ac50d5d3b146146ae9d8a2da59088e9d8a2c85108d94dd3b145908d90c9f26274ec516426f46ca6e9d8a2c846c7d94dd3b145908e911d3b145e26aff1d3933bd1774ec51642363e46b989d3b145908d8f91a56274ec51642363e468589d3b145908d8f91926274ec516426f46c5589480480) 0x7f8e9d642363e46209a00480 [] (bq 7 0xe9d8a2c846c7c8ab93c71784e9c99d3b506286ae9d8a30359088e9d8a2c85008d8f9313a7628b2137a365374ec51642363fe6209a00480))))
noncomputable def U_14 : BT := (ns (ns (bq 32 0x3a7628b211b1f2358589c5e8ba7628b211b1f26274ec51642363e46b8acb8ba7628b211b1f2310561c5d3b145908d8f91882aee2f085ddeba72674ed418a1aba7628c0cd5d3b145e2b2111d3b14590a0111d3b145908e91b1f26274ec516426f46ca6e9d8a2c846c7d94dd3b145908e911d3b145e26aef45dd3b145908d8f91882ace2e9d8a2c846c7c8c415571784e9d8a2c846c7c989d3b145909bd1b29ba7628b2122a23a7628bccd5d3b145908d8f91882a8e2e9d8a2c846c7c8c41537174ec51642363e4620a938bd174ec51642363e4c4e9d8a2c846c7c8d7313a7628b211b1f22ac531c5d3b145908d8f9188280e2e9d8a2c846c7c8c413f717a2e9d8a2c846c7c89e00480) 0x74ec51642363e46b8b100480 [] (bq 32 0xe9d8a2c846c7c8d5313a7628b211b1f2352c4e9d8a2c84de8d94dd3b145908d8f91a76274ec51642363e469989d3b145909bd11d3b145909491b29ba7628bd8d5d3b145908d8f91a56274ec51642363e469189d3b145908d8f91a36274ec51642363e468989d3b145909bd1b29ba7628b211b1f2342c4e9d8a2c846c7c8d0313a7628b211b1f2338c4e9d8a2c846c7c8cdb13a7628b2137a365374ec51642363fca6e9d8a2c846c7c8c9313a7628b211b1f231e621c5e8ba7628b211b1f2304e2f45d3b145908d8f9313a7628b211b1f235cc4e9d8a2c846c7c8d5981717a2e9d8a2c846c7c989d3b145908d8f91ae6274ec51642363e46b4b838ba7628b211b1f231059dc5d3b145908d8f91882cce2e9d8a2c84de6b8c4165717a2e9d8a2c846c7c8b100480)) 0x74ec51642363e46acc400480 [] (ns (bq 32 0x3a7628b211b1fe5374ec51642363eca6e9dc4133a7688c5164223a7628b2142a23a7628b2142223a7628b2139a23a7628b212fa23a7628b2127a23a7628b2122a23a7628b211d223a77184ce9dbf933a76e4c50d5d3b145ee6ae9d8a2f63574ec51799aba7628bc4d5d3b145ac6ae9dbb933a768e4ce9d95133bd1774ec5099d3ae55906ae9d8a2c346c88e9d8a2c84627c94dd3b145908d8f6a9ba7628b211b1e85374ec516426f3906b989d3b145908d8f91ad6274ec51642363e46b0c400480) 0x74ec51642363fe6b8c400480 [] (ns (bq 32 0x3a76fec50d5d3b2a2674ec5164236432a6e9d8a2c846c838f9313d174ec51642363e0c4f45d3b145908d8f6b13d174ec51642363d2c4f45d3b145908d94dd3b145908d90e9e86274ec51642363e479189e7b145908d8f91d9627a2e9d8a2c84de72189d3b145908d8f91c16274ec51642363e46f989d3b145908d8f91b96274ec51642363e46c589d3b145908d8f91af627d8e9c99d3b90628b2111d3b14590a0137a9ba76f64ce9d92b1459088e9d8a2c853c88e9d8a2c852288e9d8a2c84de88e9d8a2c84b488e9d8a2c84a888e9d8a2c84a488e9d8a2c84968d94dd3b145908d90aa9ba7628b211b2085374ec51642364026b8c400480) 0x74ec516425f4327c8c400480 [] (bq 7 0x3d174ec51642305374ec516423645aa6fc9d3b1459088e9d8a2c851c8b14dd3b145ac8d90f29ba7628b211b21d5374ec51642364367c8c400480))))
noncomputable def U_15 : BT := (ns (ns (bq 32 0x74ed7499e7b502674ed0c99d3b392674ecd899d3b352674ec918a1aba7628c2cd5d3b146146ae9d8a2fe3574ec517e1aba7628b74d5d3b145b86ae9d8a2db3574eddc99d3b145b4b2111e8ba7628b1111e8ba7628b0d11d3b14590b0111d3b14590acd11d3b14590ab511d3b14590a9911d3b14590a9111d3b14590a8d11d3b145aca3911d3b14590a3511d3b14590a2d11d3b14590a2911d3b8c6286ae9da3933a7628b2144236537a2e9d8a2c84667c8c400480) 0x74ed798a2c846c7c8c400480 [] (bq 32 0x1f5bd1267ea2efb1e7933cf7844cf705de8bbd2679eecc99e8bb2267a2ec499f88bbe7177ba2ef705ded8bbd6177a82ef4c5de90bbd1177a02ef3c5de70bbb01775ee9c99d3ba32674ee7c99d3b9b2674ee1c99d3b712674ed9c99d3b652674ed918a2c846c7c8c400480)) 0x7e8f458a2c846c7c8c400480 [] (ns (bq 32 0x1e8ba7628b211b201627a22ef3dd3b143574ec51701aba7628b31642363fcc4f45d3b145908d8fb313d174ee28d5e8ba77106af45d3b443574ed119ab144474ee218a2da590a6e9dc83145c0a394de8ba76286ae9d8a2e0590a114de8ba7628b2139a9bd174ec516425f537a2e9d8a2c849ea6f45d3b145909154de8ba7628b211d29bd174ee34d5e8ba77186af45d3b7f357a2e9db91aba76e4cd58a223d174ec517b223d174ec5179a23d174ec5178a23d174ec516b223d174eddcd5fe3d16a06af45d3b47357a2e9d952c846c7c8c400480) 0x7a2e9d8a2c846c820c400480 [] (ns (bq 32 0x7a2e9d8a2c84474ec516428e46ca6e9d8a2c846c878f9313a7628b211b1f235c635c5f63d174e6af45d3b90628b214de8ba7628b214026f627a2e9dbe9abd174edecd5e8ba764e6af45d3933a766ac958a223a764ec5185223a76f6c516d2c8537a2e9d8a2c8522a6f745de88bbcf74e4ce9d9ab143574ec51851aba7628b6964223a7628b2153223a7628b214426f537a2e9d8a2c84bca6f45d3b1459088e9d8a2c85109694de8ba7628b212929bd174ec516424b46cc4f45d3b145909bd16313a7628b2137a36432c4f45d3b143574ec51702c846c854c400480) 0x74ec516428046c7c8c900480 [] (bq 7 0x3d174ec51642363e4c4e9d8a2c846c7c8d8b13a7628b211b1f235c659c5e10bbb374e4ce9da83143574ec5181ac846c7c8c900480))))
noncomputable def U_16 : BT := (ns (ns (bq 32 0x3a77264ce9dbc933a76dc4ce9dae133a76aa4ce9da83143574ec51849aba7628c20d5d3b146066ae9d8a2fb3574ec51789aba7628ba8d5d3b145ce6ae9d8a2e459088e9d8a30357488e9d8a2c853088e9d8a2c850088e9d8a2c84f688e9d8a2c84f288e9d8a2c84ee88e9d8a2c84748d94dd3b14590a01121f26274ec51642363e472989d3b145908d8f91bd6274ec51642363e46d0d738ba7720c51642363e46a5c5e8ba76286ae9d8a2e05908d8f9313a7628b211b1f235c6a1c5e13a7628b211b1f234ae2f09d3b145908d8f91a1717a2e9d8a2c846c7c8cf00480) 0x74ee998a2c846c7c8d700480 [] (bq 32 0x1e13a7628b214529bc274ec5164288537bae9d8a2c8500a6f45d3b145909f14de8ba7628b2111d3b14590a2d11d3b14590a213da3662784e9d8a2c846c86d89e13a7628b2111d3b14590a611b2193e4e2f45d3b145908d8f9313a7628b211b1f237c6f5c5e8ba7628b211b1f26274ec51642363e46e4da38bc274e4ce9da83143574ec5181ac84474ec51642804de8d989d3b902674ed218a2c8500a6e9d8a2c85009bd4dd3b902674ee0899d3b78628c0d11fe3a76a06aff1e1133fb177e02ef085dde8bbb317764e9d8a2c846c7c8d700480)) 0x74ec51642a45308d8f900480 [] (ns (bq 32 0x1d3b145908d8f9188022e2e9d642363e46203f00800b00f745de8bc274ec516426f46ce2ff1ee933fc7a2f08d5fd8bbf07ba4cf745de88bbcf7844cf705de8bbd74e6af45d3933a76cad70d5eeba76a06af09d3b3635784e9c99d3b5c66ac5111e13a7628c2d11e13a7628c2911ee8bbd174e4ce9d9b31461288f75d3b1460688f45d3b145fa88f45d3b143574ec517f2fb44784e9d8a2db44784e9d8a1aba7628bed6d2c8537a2e9d8a2c85308d8f900480) 0x74ec51642363e41f80900580 [] (bq 10 0xe9d8a2c846c7c8b0313a7628b211b1f2252c4e9d8a2c846c7c876b13a7628b211b1881bcc4e9d8a2c83e46206ab13a76288d8f9188180c4e9d642363e46204fb13145908d8f918804c079c5d3b145908d8f907e62628b211b1f20fc0980b80580)))
noncomputable def U_17 : BT := (ns (bq 32 0xe9d8a2c851c7c8c4313a7628b21379880fc0bdc5d3b145908d8f9188056e2e9d8a2c846c7c8d7313a7628b21379880fc0a5c5e88bb50628b211b1f253628b211b1f235c62189e131426628c0d642363e4a6c51642363e46b94d8a2c84de8d911fe0bb145908d8f918853628b211b1f22c0a6c51642363e44a54d8a2c846c7c87687e04ce2e9d642363e46203f312c846c7c8c407e04c095c5d3b145908d8f918862628b211b1f23100981038bc274ec50d5d3b14606b2111d3b14590a6d1b1f26274ec51642363e46b989d3b145908d8f91926274ec516426f46ca6e9d8a2c846c7f94dd3b145909bd11d3b145908fd11fe3a72679ec51642363e46200f00580) 0x74ec51642363e46201900580 [] (bq 9 0x74ec51642363e462189d3b145908d8c40de0c6e2e9d8a2c846c7c8c40617174ec51642363e46202cb8ba7628b211b1f231014dc5d3b145908d8c429ba7628b20c40d50fc10dc5d3b145908d8f91886274ec51642363e43b41e00580))
noncomputable def U_18 : BT := (ns (bq 32 0x1d3b145907c911d3ac83e4720c429ba7628b20f91605374ec51641f2252a6e9d8a2c83103786ab13a7628b211b223a7628b20f918819ec4e9d8a2c846c7c865b13c274ec50d5d3b146068d8f929ba76288d8f91ae5374ec5137a36447f8e9c99d3b1446c7c8c429ba76288d8f91605374ec511b1f2252a6e9d8a2363e43b460313a7628b211b1f25374ec511b1f21802bd89d3b145908d8f90a46274ec51642363e428d89e13a75908d8f929ba75908d8f91bd5374eb2137a364474eb211b1f2310a6e9d642363e44a44fb13a7628b211b1f25374ec51642361bc24189d3b145907c8c429ba7628b20c40de1161f9c5fe3a72674ec51642363e46203e00580) 0x7f8e9d641f23103543f00580 [] (bq 9 0x3a7628b211b1885374ec51642362c0a6e9d8a2c846c4a54dd3b145908d8768de62784e9d8a1aba7628c18d5d3b14606b20f929ba7628b20f91ae5374ec516426f3103543f00580))
noncomputable def U_19 : BT := (ns (bq 32 0x3fc74e4ce9d8a2c846c7c8b0313a7628b211b1f22b2c4e9d8a2c846c7c8ab313a7628b211b1f2298c4e9d8a2c846c7c89e313a7628b211b1f2268c4e9d8a2c84de8d94dd3b145908d8fb29ba7628b2137a23a7628b211d223a7628bc4d5fe3a72674ece099de8bba7628b20d5d3ac855c8d8f91296274ec51642363e44a189d3b145908d8f90f46274ec51642363e43c589d3b145908d8f90ef6274ec516426f46ca6ff1d3933a7628b211b1f21dac4e9d8a2c846c7c874b13a7628b211b1f21cec4e9d642363e462072313c274ec50d5d3b14606b2111d3b14590a6d1b29ba7628b211b1ae5374ec516426f3103783f00580) 0x74ec517b2363e45803f00580 [] (bq 9 0x3a7628b211b1f22e8c4e9d8a2c846c7c8b8313a7628b2137a365374ec51642363e45a989d3b145908d8f91686274ec51642363e459589d3b145908d8f91626274ec516426f4474ec516425246c5803f00580))
noncomputable def U_20 : BT := (ns (bq 32 0x3cc1778c2eef45dd38bb5b6284ce9d88133a761a4ce9d722c8357f8e9c99d3b145868d911fe3a72674ec51641aba75908d918a23a7628b21179f2537f8e9c99d3b145908d8f6a9ba7628b211b1e85374eb2137a364474eb21379aba75908d8f91cc5374eb211b1f2396a6e9d642363e47294dd3b145909bd11d3ac84de8d911d3ac846c80511d3b905906ae9d642363e47214dd3b145909bd11d3b2b5908d8e2188627f8e9c99d3b145908d8f91816274ec51642363e46003f00580) 0x79ec51642363e46203f00580 [] (bq 9 0xfac5dd43a72674eddc99d3b5f2674ed1c99d3b3c2674ecdc99d3b2a267c0c51642363e46203f00580))
noncomputable def U_21 : BT := (ns (bq 32 0x3a7628b2137a23a7628b212d223a7628b2129223a7628b2125a365374ec516423642aa6e9d8a2c846c8214dd3b145908d900a9ba7628b211b1fe5374ec51642363eca6e9dc4133a76884ce9d9db1459088e9d8a2c850888e9d8a2c84e688ff1d3933a7628b2137a23a7628b212fa23a7628b2127a23a7628b2123a23a7628b2122a23a7628b2120a23a7628b211fa23a7628b211d223a77184ce9dbf933a76e4c50d5d3b145ec6ae9d8a2f33574ec51789aba7628b58d5fe3d1267f8f09642363e46203f00580) 0x7f8e9d6426f46c6203f00580 [] (bq 9 0x3e274e4ce9dc8133a7704c5164223a7628b214da23a7628b214026f5374edec99d3b692674ec958a2c84474ec516429146c6203f00580))
noncomputable def U_22 : BT := (ns (bq 32 0x3fc74e4ce9d8a3033574ec517d9aba7628bd8d5d3b145e26ae9d8a2e73574ec5099d3b035c86ae9d8a2e259088e9d8a2c854a88ff1d3933a7628b214da23a7628b214c223a7628b213da23a7628b213c223a7628b213ba365374ec5164236454a6e9d8a2c846c7d8f9313c274eb211b1f2390c4e9d8a2c846c7c8e3313a7628b211b1f237ac4e9d8a2c846c7c8da313a7628b2137a36537f8e9c99d3b145908d8f91ae6274ec51642363e46a189d3b145908d8f91a56274ec51642363e467989d3b145908d8f91966274ec51642363e464989d3b145908d8f918d6274ec51642363e462c3f00580) 0x74ec51822c846c7c83f00580 [] (bq 9 0xf085dde8bbbc17768e9c99d3ba12674ed7099d3b2f6286ae9d8a3093574ec51832c846c7c83f00580))
noncomputable def U_23 : BT := (ns (bq 32 0x74ec51642363e46208fb8ba7628b211b1f2310479c5d3b145908d8f918821ae2f45d3933a76a0c51642363e4c4e9d8a2c846c7c8d70ed7174ec51642363e462074b8bd174e4ce9da83145908d94dd3b145908d90f29ba7628b211b1ae310379c5d3b145908d8f91881b2e2f45d3b1459088e9d8a2c843c7c94dd3b145907c8d71881aae2f45d3b1446c7c94dd3b1446c7c8d7188180e2e9d8a2c846c7c8c40a1717a2e9d642363e4a6e9d642363e46b8c4313a75908d8f918814227dc5d3b82628b214da9bc274ec50d5d3b14606b2137a3662784e9d8a1aba7628c0d6426f5374ee4099d3b82628c0d11fe3c274e6aff1e1133fb177cce9d8a2c846c7c83f00580) 0x74ec51642363e45589480580 [] (bq 9 0x74ed418a2c846c7c8acb8ba7628b211b1f2310559c5d3b145908d8f91882a8e2e9d8a2c846c7c8d71397174ec51642363e46209a38bd174e4ce9da83145908d94dd3b145908d90f1f26274ec51642363e46b89480580))
noncomputable def U_24 : BT := (ns (bq 32 0xf3c5dd98bbb274e4ce9db7133a76a84ce9da8133a766ac50d5d3b146146ae9d8a3083574ec516d2c84474ec51642a54474ec516428846ca6e9d8a2c84de88ff1d3933a7628b211b21e5374ec5164236432a6e9d8a2c846c8414dd3b145908d907a9ba7628b211b1fe3e4c4f458a2c846c7c8ecb13d174eb211b1f2390c4e9d8a2c846c7c8e3b13a7628b2137a365374ec516426f447f8e9c99d3b145908d8f91ae6274ec51642363e469589d3b145908d8f91a16274ec51642363e4648c438bd1628b211b1f23105e1c5e8ba72674ed418a2c846c7c8b000580) 0x7a2e9d8a2c846c7c8c400580 [] (bq 9 0x1e8ba72674ed418a2c84dea6ff1e8ba7357f8e9da81abfc177ea2efb1e8933e8177bae9d8a2c846c7c8c400580))
noncomputable def U_25 : BT := (ns (bq 32 0xe9d8a2c84de8d94dd3b145909bd11fe3a72674ec51642363e4a6e9d642363e4720c4313a7628b211b1f22c0c4e9d8a2c846c7c894b13a7628b211b1f21dac4e9d8a2c846c6206f313a7628b20f91881aac4e9d8a2363e462060313a75908d8f918813e1f9c58a2c846c7c8c407e04ce2e9d8a2c846c7c8c401e00d00f75e8933dd177a2f09d39abc274ed418a223d174e4ce9da8314606b214de8ba7628b214da3662784e9d8a1aba7628c0d6423643c7c9c5e88bbc274e4ce9da83143574ec51819aba7628b8164223a7628b2147223a7628b21402363e46b9c5e8ba72674ed418a2c84de8d8c400580) 0x74ec51642363e46b83f00680 [] (bq 2 0x74ec5181ac84474ec516429b46c7c83f00680))
noncomputable def U_26 : BT := (ns (bq 32 0x3a7628b211b1f23100a5c9d3b145908d8f918804ce4e9d8a2c846c7c8c401e03d02e9d8a2c846c7c8c407e7274ec51642363e46200f01c8174ec51642363e46203f393a7628b211b1f23100780dc0ba7628b211b1f23101f80d40ba7628b211b1f23101f9c9d3b145908d8f918803c06605d3b145908d8f91880fc06205d3b145908d8f91880fce4e9d8a2c846c7c83f02602f02e9d8a2c846c7c8c407e02b02e9d8a2c846c7c8c431ba7628b211b1f22521f9c9d3b145908d8f918803c05205e13a7628b211b1f26374ec51642363e46203f012817a2e9d8a2c846c7c8c4393a7628b211b1f23101f808c0ba7628b211b1f23101f80840ba7628b211b1f23101f80640ba7628b211b1f23101f805c0ba7628b211b1f23101f80440ba7628b211b1f23101f9c9d3b145908d8f918803c00002c83a7628b211b1f23101f803c03d174e4ce9da83145908d94dd3b145908d90f1f26274ec51642363e46b8c400680) 0x3a7628b211b1f23100bc0f00590 [] (ns (bq 32 0x3a7628b211b2365474ec5164236448a8e9d8a2c846c87951d3b145908d8ff2a3a7628b211b1f23e4c6e9d8a2c846c7c8ecb1ba7628b211b1f2390c6e9d8a2c846c7c8e231ba7628b211b1f2386c6e9d8a2c846c7c8d731ba7628b211b1f2324c6e9d8a2c846c7c8c41887274ec51642363e4620bc393a7628b211b1f2310581c9d3b145908d8f9188272e4e9d8a2c846c7c8c41297274ec51642363e46208b393a7628b211b1f2310441c9d3b145908d8f9188202e4e9d8a2c846c7c8c40ed7274ec51642363e46206f393a7628b211b1f2310355c9d3b145908d8f9188180e4e9d8a2c846c7c8c409f72784e9d8a2c846c7c98dd3b145909bd1b2a3a7628b211b1fe5474ec51642363e46218dd3b145908d8f91290fce4e9d8a2c846c7c8c406a7274ec51642363e46202ab93a7628b211b1f23101380f00590) 0x3a7628b211fa363e46200f00590 [] (bq 26 0xf8861e88c3cf1878430ecc61d3ba72774ee409dd3b822774ede09dd3b602774ed409dd3b482774ece09dd3b2b2774ec518a1b3a7628c1cd9d3b146066ce9d8a2e03674ec51661b3a7628b216422ba7628b215d22ba7628b215722ba7628b214da2ba7628b214722ba7628b214022ba7628b2137a363e46200f00590)))
noncomputable def U_27 : BT := (ns (ns (bq 32 0x1d3b145908d8f91886374ec51642363e44a43f393a7628b211b1f231015417c0ba7628b211b1f23101f81740ba7628b211b1f23101f816c0ba7628b211b1f23101f81640ba7656c51642363e4621c9d3b145908d8f91880fc0ae05e8ba7628b211b1f26374ec51642363e46b8c4393c274ec51642363e4c6e9d8a2c84de8d951d3b145908d8f91886374ec51642363e44a43f0298174ec51642363e46203f0288174ec51642363e46203f027817a2e9d8a2c846c7c98dd3b145908d8f91ae310e4f09d3b145908d8f931ba7628b2137a36547f8e9c9dd3b145908d8f91886374ec51642363e44a43f0268174ec51642363e46203f393a75908d8f91880fc09812c0ba7628b211b1f23101f81240ba7628b211b1f23101f811c0ba7628b211b1f23101f81140ba7628b211b1f23101f9c9d3b145908d8f918804c08205fe0c3f574ec51642363e46200f00590) 0x3a7628b591b1f23101f81780590 [] (bq 32 0x74ec51642363e46203f050817a2e9d8a2c846c7c98dd3b145908d8f91ae310e4f09d3b145908d8f931ba7628b2137a365474ec51642363e46218dd3b145908d8f91290fc13a05d3b145908d8f91880fc13605d3b145908d8f91880fc12e05d3b145908d8f91880fc12605d3b145908d8f91880fc12205d3b145908d8f91886374ec51642363103543f0438174ec51642363e46203f0428174ec51642363e462076b93a7628b211b1f23101f81e40ba7628b211b1f23101f81d40ba7628b211b1f23101f81bc0ba7628b2137a365474ec51642363e46203f0358174ec51642363e46203f0348174ed218a2c846c7c8c4393a7628b211b1f23101f81940bd174ec516422ba7628b21472365474ec516423643c7c98dd3b145908d8f91ae310e4f09d3b145908d8f931ba7628b211b1f231ac6e9d8a2c84de8d951d3b145908d9042a3a7628b21379f23101f81780590)) 0x3a7628b211b1f23101f82880590 [] (ns (bq 32 0xe9d8a2c846c7c8c407e0eb02f09d3b145908d8f931ba7628b211b1f23101f83a40ba7628b211b1f23101f835c0bd174ec51642363e4c6e9d8a2c846c7c8d718872784e9d8a2c846c7c98dd3b145908d8f919e6374ec516426f46ca8e9d8a2c846c7c8c431ba7628b211b1f22521f83540ba7628b211b1f2310379c9d3b145908d8f91880fc18e05d3b90628b211b1f2310e4e9d8a2c846c7c8c407e0c302e9d8a2c846c7c8c407e0bb02e9d8a2c846c7c8c407e0b702e9dbc3145908d8f91887274ec51642363e46203f059817a2e9d8a1b3a7628b81642363e4c6e9d8a2c846c7c8d718872784e9d8a2c846c7c98dd3b145908d8f91a86374ec516426f46ca8e9d8a2c846c85551d3b14590a1115d3b145908d8f91886374ec51642363e44a43f0558174ec51642363e46203f0548174ed818a2c846c7c8c4393a7628b211b1f23101f82980590) 0x3a7628b211b1f23101f83b00590 [] (bq 6 0x1d3b145908d8f91886374ec51642363e44a43f07e817f8e9d8a2c846c7c8c4393a7628b211b1f23101f83e40ba7628b211b1f23101f83cc0ba7628b211b1f23101f83c00590)))
noncomputable def U_28 : BT := (ns (ns (bq 32 0x74ec516426f46ca8e9d8a2c846c7c8c431ba7628b211b1f2252301c9d3b145908d8f918817ce4e9d8a2c846c7c8c40bb7274ec51642363e46205cb93a7628b211b1f23102e1c9d3b145908d8f918816ce4e9d8a2c846c7c8c431ba7628b211b1f21802bdc9d3b145908d8f918814ee4e9d8a2c846c7c8c40a47274ec51642363e462051b93a7628b211b1f2310289c9d3b145908d8f9188142e4f09d3b145908d8f931ba7628b211b1f237ac6e9d8a2c84de8d951d3b145908d8f91886374ec51642363e44a44fb93a7628b211b1f2310279c9d3b145908d8f9188136e4e9d8a2c846c7c8c40997274ec51642363e462049393a7628b211b1f2310241c9d3b145908d8f918811ee4e9d8a2c846c7c8c431ba7628b20f91881bc22dc9d3b145908d8f9188114e4e9d8a2c846c7c8c40877274ec51642363e462041393c274ec51642363e41f83f00590) 0x3a7628c0d642363e43003f00590 [] (bq 32 0x3a7628b211b1f2310395c9d3b145908d8f91881c8e4e9d8a2c846c7c8c40e17274ec51642363e46206fb93c274ec51642363e4c6e9d8a2c84de8d951d3b145909bd15d3b145908d8f91886374ec51642363e44a46f393a7628b211b1f2310371c9d3b145908d8f91881b4e4e9d8a2c846c7c8c40d97274ec51642363e46206c393a7628b211b1f2310359c9e13a7628b211b1f26374ec516426f46ca8e9d8a2c846c7c8c431ba7628b211b1f2252355c9d3b145908d8f91881a8e4e9d8a2c846c7c8c40d07274ec516426f46ca8e9d8a2c846c7c8c40cf7274ec51642363e462067393a7628b211b1f2310335c9d3b145908d8f9188198e4e9d8a2c846c7c8c40cb7274ec51642363e462064b93a7628b211b1f2310321c9d3b145908d8f918818ee4e9d8a2c846c7c8c40c57274ec51642363e462060b93c274ec51642363e43003f00590)) 0x3a7628b211b1f23103983f00590 [] (ns (bq 32 0x1e13a7628b211b1f26374ec51642363e46d18dd3b822774ecad8a2c84574ec516426f46ca8e9d8a2c849e8ae9d8a2c846c7c951d3b145908d8ec9886374ec51642363e44a480b93a7628b211b1f2310401c9d3b145908d8f91881fce4e9d8a2c846c7c8c40fc7274ec51642363e46207db93a7628b211b1f23103e5c9d3b145908d8f91886374ec51642363e44a47c393a7628b211b1f23103ddc9d3b145908d8f91881ece4e9d8a2c846c7c8c40f57274ec51642363e46218dd3b145908d8f91291e8e4e9d8a2c846c7c8c40f27274ec51642363e462078b93a7628b211b1f23103bdc9d3b145908d8f91881dce4f09d3b145908d8f931ba7628b2137a365474ec51642363e46218dd3b145908d8f91291dae4e9d8a2c846c7c8c40eb7274ec51642363e462074b93a7628b211b1f231039c3f00590) 0x3a7628b211b1f231040c3f00590 [] (bq 6 0xe9d8a2c846c7c8c431ba7628b211b1f2252441c9d3b145908d8f918821ee4e9d8a2c846c7c8c410e7274ec51642363e462086b93a7628b211b1f231042c3f00590)))
noncomputable def U_29 : BT := (ns (ns (bq 32 0xe9d8a2c846c7c8b031ba7628b211b1f22acc6e9d8a2c846c7c89cb1ba7628b211b1f22524a5c9d3b145908d8f91886374ec51642363e44a494393a7628b211b1f2310c6e9d8a2c846c7c8949277274ec51642363e462093393a7628b211b1f2310c6e9d8a2c846c7c8949247274ec51642363e462090b93a7628b211b1f231047dc9d3b145908d8f918823ce4e9d8a2c846c7c8c411c7274ec51642363e46208db93a7628b211b1f2310469c9d3b145908d8f9188232e4f09d3b145908d8f931ba7628b2148a2ba7628b2137a365474ec51642734574ec51642363e46218dd3b145908d8f912922ce4e9d8a2c846c7c8c41157274ec516426f46ca8e9d8a2c846c7c8c41147274ec51642363e462089393c274ec51642363e4c6e9d8a2c846c7c8cb31ba7628b2137a2ba7628b2125a363104403f00590) 0x3a7628b211b1f22f04a43f00590 [] (bq 32 0x74ece09dd3b2b2774ec518a1b3a7628c1cd9d3b146066ce9d8a2f13674ec51701b3a7628b216422ba7628b215d22ba7628b215722ba7628b214da2ba7628b214722ba7628b214022ba7628b2137a2ba7628b211d22ba7628b211b2365474ec5164236448a8e9d8a2c846c87951d3b145908d8fb2a3a7628b211b1f23e4c6e9d8a2c846c7c8ecb1ba7628b211b1f2390c6e9d8a2c846c7c8e231ba7628b211b1f2386c6e9d8a2c846c7c8d731ba7628b2137a365474ec51642363eca8e9d8a2c84748ae9d8a2f1367f8e9c9dde8c3a7628b211b1f23104a43f00590)) 0x3a7690c51642363e44a43f00590 [] (ns (bq 32 0x1d3b145908d8f91882bee4e9da83145908d8f931ba7628b211b1f2310565c9d3b145908d8f91882ace4e9d8a2c846c7c8c41547274ece18a2c846c7c98dd3b145908d8f9188298e4e9d8a2c846c7c8c414a7274ec51642363e4620a3393a7628b211b1f23104f9c9d3b2b628b211b1f26374ec51642363e46209e393c274ec51642363e4c6e9d8a2c84de8d951d3b1459091515d3b145e66ce9d8a2c846c7c8c41397274ec51642363e46209c393a7628b211b1f23104d1c9fe0c3f5187d830f8861e88c3c21877a30e9dd393ba77204ee9dc113ba76f04ee9db013ba76a0c51642363e44a43f00590) 0x3a7628b211b1f23105803f00590 [] (bq 6 0x3a7690c51642363e4c6e9d8a2c846c7c8c416272784e9d8a2c846c7c98dd3b145909bd15d3b145909491b2a3a7628bd91b1f23105803f00590)))
noncomputable def U_30 : BT := (ns (ns (bq 32 0xe9d8a2c846c7c8da31ba7628b2137a365474ec51642363e46b98dd3b145908d8f91a86374ec51642363e46958dd3b145908d8f91a16374ec51642363e46798dd3b145908d8f919d6374ec51642363e46618dd3b145908d8f91966374ec51642363e46498dd3b145908d8f918d6374ec51642363e462d8dd3b145909bd1b2a3a7628b211b1f2310621c9fe3a7628b211b1f26374ec51642363e4620c0b93a7628b211b1f2310601c9d3b145908d8f91882fee4e9d8a2c846c7c8c417e7274ec51642363e4620beb93a7628b211b1f23105f1c9e13a7628b211b1f26374ec516426f46ca8e9d8a2c846c7c8c41787274ec51642363e4620ba393a7628b211b1f23105c5c9d3b78628b211b1f26374ec51642363e4620b8393a7628b2137a365474ec51642363e4620b5393a7628b211b1f23105a03f00590) 0x3a7628b211b1f237a6203f00590 [] (bq 32 0x3a7628b211b1f23aec6e9d8a2c846c7c8eb31ba7628b211b1f23a8c6e9d8a2c846c7c8e9b1ba7628b211b1f23a2c6e9d8a2c846c7c8e831ba7628b211b1f239ec6e9d8a2c846c7c8e731ba7628b2137a365474ec51642363e47318dd3b145908d8f91cb6374ec51642363e47298dd3b145908d8f91c96374ec516426f46ca8e9d8a2c846c80551d3b902774ed218a2c84574ec516426f4574ec51642364574ec51642243e47218dd3b145908d8f91c76374ec51642363e47198dd3b145908d8f91c56374ee089dd3b2b628b2115d3b145909bd1b2a3a7628b211b1f25474ec51642363b27118dd3b145909bd1b2a3a7628b211b1f2386c6e9d8a2c846c7c8e131ba7628b211b1f237e6203f00590)) 0x3a7628b211b1f23b06203f00590 [] (ns (bq 32 0x1d3b145908d90faa3a7628b211b21e5474ec5164236438a8e9d8a2c846c86551d3b145908d90c2a3a7628b211b2155474ec5164236426a8e9d8a2c846c84551d3b145908d9082a3a7628b211b20f5474ec5164236418a8e9d8a2c846c82151d3b145908d902aa3a7628b211b2015474ec51642363fca8e9d8a2c846c7d951d3b145908d8f91f2637f8e9d8a2c846ca8e9d8a2c846c7c8f6b1bf574ec51642365474ec51642363e47a18dd3b145908d8f91e56374ec51642363e478d8dd3b145908d8f91e1637c4e9d8a2c84574ec516429b4574ec516426f46ca8e9d8a2c846c87951d3b1459097d15d3b7f6286ce9d9513ba7628b211b1f23b26203f00590) 0x3a7628b211b2203e46203f00590 [] (bq 6 0x3a7718c50d9d3b472774ec5164236448a8e9d8a2c846c88d51d3b145908d9112a3a7628b211b2213e46203f00590)))
noncomputable def U_31 : BT := (ns (ns (bq 32 0xe9d8a2c85048ae9d8a2c85008ae9d8a2c84fc8ae9d8a2c84fa8ae9d8a2c84f68ae9d8a2c84f48ae9d8a2c84f28ae9d8a2c84f08ae9d8a2c84ee8ae9d8a2c84e68ae9d8a2c84de8ae9d8a2c84be8ae9d8a2c84b48ae9d8a2c84b28ae9d8a2c84a48ae9d8a2c849e8ae9d8a2c84968ae9d8a2c84908ae9d8a2c848e8ae9d8a2c848a8ae9d8a2c84848ae9d8a2c84828ae9d8a2c847e8ae9d8a2c84748ae9d8a2c846c8d951fe3a7628b2115d3b145908d918aa3a7628b211b22f5474ec516423645ca8e9d8a2c846c8b151d3b145908d9152a3ec74ec51642243e46203f00590) 0x3a7628b21422363e46203f00590 [] (bq 32 0xfd5d3b143674ec51819b3a76ee4ee9d8a2c85748ae9d8a2c85708ae9d8a2c856e8ae9d8a2c856c8ae9d8a2c85688ae9d8a2c85648ae9d8a2c85628ae9d8a2c855e8ae9dc813ba77044ee9dbc3143674ec51641b3a7628ae95722ba7628b215622ba7628b2155a2ba7628b215522ba7628b2153a2ba7628b2152a2ba7628b214ea2ba7628b214da2ba7628b214ca2ba7628b214c22ba7628b214ba2ba7628b2148a2ba7628b2147a2ba7628b214722ba7628b214622ba7628b214422ba7628b21432363e46203f00590)) 0x3a7628b215f2363e46203f00590 [] (ns (bq 32 0x1d3b1460e6ce9d8a3063674ec51821b3a7628c0cd9d3b146026ce9d8a2fb3674ec517d1b3a7628bd8d9d3b145e66ce9d8a2f13674ec51751b3a7628b9cd9d3b145c86ce9d8a2e23674ec51709b3a7628b80d9d3b145be6ce9d8a2de3674ec516d1b3a7628b64d9d3b145b06ce9d8a2d63674ec51699b3a7628b44d9d3b1459c6ce9d8a2cc3674ec51642c8457f8e9d8a1b3a7628b2161a2ba7628b216122ba7628b2160a2ba7628b215fa363e46203f00590) 0x3a7628c21642363e46203f00590 [] (bq 6 0x74ec51879b3a7628c38d9d3b1461a6ce9d8a30c3674ec51851b3a7628c25642363e46203f00590)))
noncomputable def U_32 : BT := (ns (ns (bq 32 0xe9da693ba76904ee9da393ba768c4ee9da213ba76824ee9da013ba767c4ee9d9e13ba76764ee9d9d13ba76704ee9d9b93ba766a4ee9d9993ba76644ee9d9813ba765e4ee9d9713ba76564ee9d9513ba76524ee9d9293ba76444ee9d9013ba763a4ee9d8e13ba76344ee9d8c93ba762c4ee9d8a93ba7628c51642363e46203f00590) 0x3a769cc51642363e46203f00590 [] (bq 32 0xe9dc113ba76fe4ee9dbd93ba76f44ee9dbc93ba76f04ee9dbb93ba76ea4ee9dba13ba76e64ee9db913ba76de4ee9db713ba76d84ee9db513ba76d24ee9db413ba76cc4ee9db113ba76c04ee9daf93ba76b84ee9dad93ba76b44ee9dac13ba76ae4ee9dab13ba76aa4ee9daa13ba76a64ee9da913ba76a0c51642363e46203f00590)) 0x3a7708c51642363e46203f00590 [] (ns (bq 32 0x1e78c3cc1878c30f1061e10c3bd1877830ee861dc0c3b61876830ecc61d90c3b11875c30eb461d40c3a774e4ee9dd313ba774a4ee9dd093ba77404ee9dce93ba77384ee9dcc93ba77264ee9dc913ba77204ee9dc613ba77104ee9dc313ba770ac51642363e46203f00590) 0x3d174ec51642363e46203f00590 [] (bq 6 0x1f30c3e2187c230f8061ef0c3dd74ec51642363e46203f00590)))
noncomputable def U_33 : BT := (ns (ns (bq 32 0xfd5d3b90367eae9dc11b3f574ede18a22ba76e4c5183a2ba77204ee9dc113ba76f0c5181a2ba7720c517022bfc74ede0d9fe3a76a06cff1d3b48367f8e9d959b3fc7844f00862008c400187fe30ff861fe8c3fc187f630fe061fb8c3f6187ea30fd061f98c3f2187e030fb061f58c3ea74ec51642363e46203f00590) 0x3a7628b214026f3e46203f00590 [] (bq 32 0x74ed209dd3b382774ecac9dd3b146286ce9d8a3073674ec51819b3a7628b80d9d3b14590b2115d3b14590ae915d3b14590ab915d3b14590a9d15d3b14590a7515d3b14590a6d15d3b14590a3915d3b14590a0115d3b145909bd37aa3a7628b2137a595474ec516426f46c8d98dd3b145909bd15d3b145909691b2246374ee089dd3b2b628b2115d3b145909bd1b21e637d8e9dc81b3ec74ed218a22ba7688c5183ac85474ee218a2c8574a8e9dc8314590a3951d3b902774ed218a2c8500a8fb1d393ba7720c516426f3e46203f00590)) 0x3a769ac516426f46c6203f00590 [] (ns (bq 32 0x784e9d8a2c846c8798de13a7628b211b1f23e4e4f09d3b145908d8f91e172784e9d8a2c84574ec516429846c7c8ecb93c274ec51642363e4721c9e13a7628b211b1f2388e4f09d3b145908d8f91c372784e9c9dd3b506286ce9d8a3035908ae9d8a2c85008d8f91ae727c4e9dc11b3e274ecad8a22ba764ac5183ac85474eded8a2c8574a8e9dc113ba7656c516429b547f830fd461f98c3ec187c430f4461e10c3a774e4ee9dcc93ba77204ee9dc113ba76f04ee9db013ba76a0c516426f46c6203f00590) 0x3a7628b213da364487c83f00590 [] (bq 6 0x1e13a76286ce9d8a303590a0151e13a7628b2137aa3c274ec516423646cc6f09d3b145908d91531bc274ec51642364487c83f00590)))
noncomputable def U_34 : BT := (ns (ns (bq 32 0xff061fd8c3f5187e030fb061f30c3e2187ba30f4461e13c227784e9dd39b3c274ee40d9e13a77046cf09d3b7836784e9db01b3c274ed40d9e13a76906cf09d3b3836784e9d959b3c274ec518a22bc274ec5184a2bc274e4ee9dae31460e8af09d3b146068af09d3b145c08af09d3b14590b2151e13a7628b215f2a3c274ec50d9d3b145f6b215d2a3c274ec51642ae54784e9d8a1b3a7628c0d6429b46c7c83f00590) 0x400784e9d8a2c846c7c83f00590 [] (bq 32 0x74ec51642363e4694c41608174ec51642363e46b8c413e817a2e9d8a2c846c7c98dd3b145908d8f91ae310e4e9d8a2c846c7c8c415427302e9d8a2c846c7c8d718826902f45d3b145908d8f931ba7628b211b1f235c621c9d3b145908d8f91882ac4a605d3b145908d8f91ae31046e05e8ba7628b211b1f26374ec51642363e46b8c4393a7628b211b1f23104788b40bd174ec51642363e4c6e9d8a2c846c7c8d71887274ec51642363e46208f910817a2e9d8a2c846c7c98dd3b145908d8f91ae310e4e9d8a2c846c7c8c410d20302f45d3b145908d8f931ba7628b211b1f235c62076c0ba7628b211b1f235c62074c0bd174ec51642365474ec516423643c7c98dd3b145908d8f91ae31037a05e8ba7628b211b1f26374ec51642363e46b8c40d5817a2e9d8a2c846c7c98dd3b145908d8f91ae31030205e8ba7628b211b1f26374ec51642363e46b8c4393a7628b211b1f23102844f80590)) 0x3a7628b211b1f235c620b000590 [] (ns (bq 32 0x3a7628c50d9d3b1460e6ce9d8a3043674ec51819b3a7628b80d9d3b14590b2115d3b14590ae915d3b14590ab915d3b14590a9515d3b14590a6d15d3b14590a3d15d3b14590a3915d3b14590a0115d3b145909bd15d3b145908d91b2a3a7628b211b2245474ec516423643ca8e9d8a2c846c7c8f931ba7628b211b1f23b2c6e9d8a2c846c7c8e431ba7628b211b1f2388c6e9d8a2c846c7c8e1b1ba7628b211b1f235c6b9c9d3b145908d8f91ae33ae4f45d3b145908d8f931ba7628b211b1f235c620c440bd174ec51642363e4620bec0bd174ec51642363e4c6e9d8a2c846c7c8d731ba7628b211b1f2342620bc40ba7628b211b1f235c620b2c0bd174ec51642363e4620b000590) 0x3a7656c51642363e46b8c400590 [] (bq 6 0xe9dbc13ba76cc4ee9db013ba76a04ee9da413ba7670c51642363e46b8c400590)))
noncomputable def U_35 : BT := (ns (bq 32 0x1e8ba7628b21642a3d174ec51642bf547a2e9d8a1b3a7628b69642ba547a2e9d8a2c855ca8f45d3b14590a6d51e8ba76286ce9d8a2e0590a3951e8ba7628b21402a3d174ec516426f547a2e9d8a2c846c8d98de8ba7628b211b22c637a2e9d8a2c84574ec516428846c8918de8ba76286ce9d8a2e05908d90f31bd174ec51642363e47c9c9e8ba7628b211b1f23c6e4f45d3b145908d951d3b145908d90c9f23b2e4f45d3b145908d8f91c8727a2e9d8a2c846c7c8e2393d174ec51642363e470dc9fe0c3f5187d830f8861ee8c3d11878430e9dd393ba7720c51642363e46b8c400590) 0x3d174ec51702c846c7c8c400590 [] (ns (bq 32 0x3a7628b211b1f23101f82ac0ba7628b211b1f23101f82740ba7628b211b1f23101f817c0ba7628b211b1f23101f814c0ba7628b211b1f23101f81340ba7628b211b1f23101f80f006907fa30ff061fb0c3f5187e430fb061f40c3e2187ba30f45e893bdd187a2f089de8ba774e6cf45d3b90367a2e9dc11b3d174ede0d9e8ba76c06cf45d3b50367a2e9da41b3d174ece0d9e8ba76566cf45d3b146288af45d3b146148af45d393ba766ac5183a2bd174ec5181ac846c7c8c400590) 0x3a7628b211b1f23101f83500690 [] (bq 7 0xe9d8a2c846c7c8c41017274ec51642363e462076b93a7628b211b1f2310379c9d3b145908d8f91881aae4e9d8a2c846c7c8c40c07274ec51642363e46204fb93a7628b211b1f23101f83f00690)))
noncomputable def U_36 : BT := (bq 32 0xe9dbc13ba76c04ee9da813ba76904ee9d9c13ba76564ee9d8a3143674ec51839b3a7628c0cd9d3b145c06ce9d8a2c85908ae9d8a2c85748ae9d8a2c855c8ae9d8a2c85368ae9d8a2c851c8ae9d8a2c85008ae9d8a2c84de8ae9d8a2c846c8d951d3b145908d9122a3a7628b211b21e5474ec51642363e47c98dd3b145908d8f91d96374ec51642363e47218dd3b145908d8f91c46374ec51642363e470d8dd3b145908d8f91ae6374ec51642363e4620c4393a7628b211b1f23105e1c9d3b145908d8f91882c0e4e9d8a2c846c7c8c41397274ec51642363e462094b93a7628b211b1f23104583f00690)
noncomputable def U_37 : BT := (bq 8 0x3fc187ea30fb061f10c3d11878430e9dd393ba7720c51642363e46203f00690)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0xef58a2c84c27c83f00370 [] U_1) 0xff1d3af146c7c8d700370 [] (ns U_2 0xeed8a2c846c7c83f00470 [] U_3)) 0xfade8ac846c7c8c400470 [] (ns (ns U_4 0x74ec51642363e42040b80480 [] U_5) 0x74ec516428e4de6201780480 [] (ns U_6 0x74ec51642363102a03f00480 [] (ns U_7 0x74ec51642804de4a43f00480 [] U_8)))) 0x74ec5161a313e46203f00480 [] (ns (ns (ns U_9 0x74ee598a2c83e46203f00480 [] U_10) 0x74ec516427d4de6203f00480 [] (ns U_11 0x77ac51642c846c7c83f00480 [] (ns U_12 0x74ec5181ac85009bc3f00480 [] U_13))) 0x74ec51642363e46b89e00480 [] (ns (ns U_14 0x7a2e9d8a2c84627c8c400480 [] U_15) 0x74ec51642363e46b8cf00480 [] (ns U_16 0x74ec51642363e46200f00580 [] (ns U_17 0x7a2c51642363e46203500580 [] U_18))))) 0x7f8e9d642363103783f00580 [] (ns (ns (ns (ns U_19 0x74ec51642363e45fc3f00580 [] U_20) 0x7f8e9d642363e46203f00580 [] (ns U_21 0x7d8e9d8a2c84de6203f00580 [] U_22)) 0x7bae9d8a2c846c7c83f00580 [] (ns (ns U_23 0x74ec51642363e4694b000580 [] U_24) 0x74ee098a2c846c878c400580 [] (ns U_25 0x784e9d8a2c846c7c83f00680 [] (ns U_26 0x3ec74ec51642363e46200f00590 [] U_27)))) 0x3a7628b2137a363101f83f00590 [] (ns (ns (ns U_28 0x3a7720c51641f23104403f00590 [] U_29) 0x3a7628b211b1f23105943f00590 [] (ns U_30 0x3a7628b21402243e46203f00590 [] (ns U_31 0x3a7628c41642363e46203f00590 [] U_32))) 0x3e874ec51642363e46203f00590 [] (ns (ns U_33 0x3c274ec516428e46c7c83f00590 [] U_34) 0x3a7704c51642363e46b8c400590 [] (ns U_35 0x3a7628b211b1f23104403f00690 [] (ns U_36 0x3a7704c51642363e46203f00690 [] U_37))))))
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
theorem s_0 : P_ (up (sk 0xef58a2c84c27c83f00370)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0xff1d3af146c7c8d700370)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0xeed8a2c846c7c83f00470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0xfade8ac846c7c8c400470)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x74ec51642363e42040b80480)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x74ec516428e4de6201780480)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x74ec51642363102a03f00480)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0x74ec51642804de4a43f00480)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0x74ec5161a313e46203f00480)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0x74ee598a2c83e46203f00480)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0x74ec516427d4de6203f00480)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0x77ac51642c846c7c83f00480)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0x74ec5181ac85009bc3f00480)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0x74ec51642363e46b89e00480)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0x7a2e9d8a2c84627c8c400480)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0x74ec51642363e46b8cf00480)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0x74ec51642363e46200f00580)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0x7a2c51642363e46203500580)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0x7f8e9d642363103783f00580)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0x74ec51642363e45fc3f00580)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0x7f8e9d642363e46203f00580)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0x7d8e9d8a2c84de6203f00580)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0x7bae9d8a2c846c7c83f00580)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0x74ec51642363e4694b000580)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0x74ee098a2c846c878c400580)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0x784e9d8a2c846c7c83f00680)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0x3ec74ec51642363e46200f00590)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0x3a7628b2137a363101f83f00590)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0x3a7720c51641f23104403f00590)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0x3a7628b211b1f23105943f00590)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0x3a7628b21402243e46203f00590)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0x3a7628c41642363e46203f00590)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0x3e874ec51642363e46203f00590)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0x3c274ec516428e46c7c83f00590)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0x3a7704c51642363e46b8c400590)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0x3a7628b211b1f23104403f00690)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0x3a7704c51642363e46203f00690)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 c_3)) s_3 (allB_nd (allB_nd c_4 s_4 c_5) s_5 (allB_nd c_6 s_6 (allB_nd c_7 s_7 c_8)))) s_8 (allB_nd (allB_nd (allB_nd c_9 s_9 c_10) s_10 (allB_nd c_11 s_11 (allB_nd c_12 s_12 c_13))) s_13 (allB_nd (allB_nd c_14 s_14 c_15) s_15 (allB_nd c_16 s_16 (allB_nd c_17 s_17 c_18))))) s_18 (allB_nd (allB_nd (allB_nd (allB_nd c_19 s_19 c_20) s_20 (allB_nd c_21 s_21 c_22)) s_22 (allB_nd (allB_nd c_23 s_23 c_24) s_24 (allB_nd c_25 s_25 (allB_nd c_26 s_26 c_27)))) s_27 (allB_nd (allB_nd (allB_nd c_28 s_28 c_29) s_29 (allB_nd c_30 s_30 (allB_nd c_31 s_31 c_32))) s_32 (allB_nd (allB_nd c_33 s_33 c_34) s_34 (allB_nd c_35 s_35 (allB_nd c_36 s_36 c_37))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631933778493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [12, 15]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631933778493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_108560__k10_aux

theorem PEqualNP.Outside.V_meta_108560__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631933778493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631933778493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108560__k10_aux.upper, PEqualNP.Outside.V_meta_108560__k10_aux.lower⟩
