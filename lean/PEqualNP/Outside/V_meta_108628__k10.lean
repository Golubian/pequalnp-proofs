import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108628__k10_aux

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

noncomputable def L_ : List ℕ := [11,12,17,19,21,26,28,32,33,37,43,61,64,65,66,68,72,73,74,82,85,90,94,96,98,101,112,123]
noncomputable def M_ : ℕ := 268435455
noncomputable def Y_ : ℕ := 259501672
noncomputable def XS_ : List ℕ := [168963869,158090281,38832722,140971107,209193084,260050816,268431360]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000,0x20000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001000000000000020000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001000000000000020000000000000400000000000008000000),(0x10000000000000300000000000007000000000000070000000000001600000000000015000000000000130000000000009f00000000000186000000000001b5000000000001d30000000000011f00000000001087000000000013b6000000000055d5000000000059120000000000409d00000000007383000000000015bf0000000008d9c600000000094134000000000a70d1000000000c131b0000000080d48e00000000995ba500000000aa45f200000000cc795c0000000,0xfffffff),(0x1c,0x5e8),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b),(0x1c,0x1b)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,259501672),(1,259501672),(2,259501672),(4,259501672),(7,259501672),(8,259501672),(12,259501672),(14,259501672),(19,259501672),(23,259501672)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffffffcfffffe3fffffd2fffffa9fffff9dfffff80fffff7ffffff7dfffff5ffffff3dfffff1dfffff00ffffe7bffffe73ffffe00ffffc7fffffc7dffffc6bffffc63ffffc60ffffc01ffffc00ffffbd6ffffa7effffa52ffffa10ffffa00ffff87cffff868ffff860ffff850ffff842ffff840ffff828ffff81cffff800ffff783ffff5adffff429ffff428ffff421ffff409ffff400ffff39cffff18cffff0e2ffff0a0ffff080ffff07fffff060ffff028ffff020ffff008ffff000fff8f80fff0ffffff0f80ffe6fbdffe6f80ffe6000ffcf7bdffccffbffc4ffdffa2ffdffa2ffcff8fbfcff88ffeff88f80ff80ffcff80fe0ff80fa8ff80f80ff8087cff80000ff7af9dff78ff3ff78fe3ff78f80ff78e73ff78a52ff78000ff72fffff72fe3ff72f9dff72f80ff72f1dff72c63fef4febfeddfe2fec4fa9fec4f80fec4429fec4000fe80fa8fe70fe3fe70fe0fe70fc2fe70f80fe70c63fe70000fe58fe2fe50fe2fe40fa1fe40f80fe00fe2fe00fe0fe00fa0fe00f80fd2afdffd2afd2fd2af9dfd2af80fd08fd2fd08fc2fd08f80fd08a52fd08000fd00fd0fd00f80fc08fc2fc00fc2fc00fc0fc00f80fbffffffbff7bdfbff000fbf7fbdfaff7affaf7fadf9aff9df98ff9cf93bfd6f93bf80f922f9df922f89f922f80f922f1df922409f922000f900f9cf900f90f900f80f87ff83f83bf82f833f84f830fc2f820f81f820f80f819fc2f808f82f800ffff800fe2f800f89f800f88f800f80f800f00f800e00f800c00f800a00f800800f800780f800400f800000f7e6f7df7e687cf7e6429f7e6000f7cce7ff7cc87cf7cc429f788e7ef780f7cf780e7cf6c4f29f6c4e29f508e52f122f1df000f00f000e00efbbbfeef7bff7ef7b000e93bfdfe7f8e7fe7f887ce7f8000e7f2f7fe7f287ce7f2000e7aaf7fe7aaa7ee7aaa52e7aa87ce7a2f7de7a2f7ce7a2f5de7a2f1de7a2c7de7a2c61e7a2b7ce7a2a7ce7a287ce7a2000e7a0e7de788a7ee788a7ce788a52e78887ce788000e782b7ce780f7ce780e7ce780a7ce78087ce778e73e772f7fe722f7de708a72e670f63e670e63e52af5fe522f5de508e52e508a5ee508a52e122f5de122f1de000f00e000a00dfff5ffdfff000dff7dfddfdd8fedeff5efdefdce3def7defdef75addedd4ebdaf7fffdaf75addaf7000d800f80d800580d7f4c7fd7f4c6bd7f487cd7f4429d7c4c7dd7c4c7cd7c4c79d7c4c69d7c4c29d7c487cd7c4429d7c4000d78487cd780c7cd78087cd6f4c6bd6c4c69d6c4c29d6c4469d6c4429d670c63d500c50d000c00c7ff87fc7ff87cc7ff000c7f0c7fc7f0c7cc7f0c63c7f087cc7f0000c7c487dc7c0c7dc7c087cc7a0c7dc7a087cc78f87cc780fffc780ffcc780c7dc780c7cc780bfcc78087ec78087cc780878c780870c780868c780860c780850c78081cc780800c78007cc780028c780000c70087cc700870c68086cc680868c680828c68006cc680068c670c63c600860c500850c38087cc28087cc28002cc10081cc000c00c00087cc000800c000000beff7abbe7ffe3b97ff9fb97f783b97f000b7fce7bb7fce6bb7fcc6bb7fc429b7fc000b7f6f7fb7f6c6bb7f6429b7f6000b7eef7fb7eee7bb7eea52b7ee429b7ee000b7e6f3db7e6f29b7e6f1db7e6f00b7e6c29b7e6429b7e6000b7e4e39b7cce7bb7cce29b7ccc6bb7cca52b7cc429b7cc000b7c4e39b7c4429b7a2f3db7a2428b788e7ab780e78b778e7bb778e73b772f7fb772c6bb762f3db748e73b6fce6bb6f4f6bb6f4e6bb6e6729b6e4f29b6cc62bb6c4f29b6c4e6bb6c4e29b6c4429b670f63b670e63b52af5fb52ae52b522f1db508e5bb508e52b508a52b122f1db122409b122400b000f00b000e00a7fff7fa7ff000a7a2f3da788a7aa77af7fa77af5fa77af1da77ae7fa77ae7ba77ae73a77ac6ba77ac63a77aa7ea77aa52a77a000a778e7fa778e7ba778e73a778e63a778e53a778e52a778e21a778e11a778e00a778c63a778a72a778a52a778421a778000a772fffa772f7fa772f7da772f6ba772f63a772f5fa772f3da772f1da772d6fa772c7fa772c6ba772c63a77287ca772429a772000a770e73a770c63a76af7fa768e73a762f7fa762f7da762f3da762f1da748e7ba748e73a748a52a72af7fa728e73a722f7fa722f7da722f3da722f1da708e72a708a7ea708a72a708a52a678e63a672f6fa672f6ba672f63a670f6ba670f63a670e63a670c63a658e62a52afffa52af5fa52af5da52af1da52ae5fa52ae5ba52ae53a52aa5fa52aa5ea52aa5aa52aa52a52a85ca52a409a52a000a528e5fa528e5ba528e53a528a52a522f5fa522f5da522f1da508f52a508e5fa508e5ba508e53a508e52a508a5ea508a5aa508a52a372f3da172f1fa132f5fa12af5fa12af1fa12af1da122fffa122fdfa122fbda122f9fa122f9da122f7fa122f7da122f5fa122f3da122f1da122f1ca122f09a122f00a122e19a122e11a122c1da122c09a122c01a122b1ca122a1ca122a10a12281ca12271da12250da122409a12231ca12201da122008a122000a120e11a102f1ca102b1ca10271da100f1ca100f10a100e19a100a1ca022f0da02270da022709a020f01a000f09a000f00a000e00a00000097ff47f97ff42997ff00097c4c7997c4c3d97c442996ff42b96f4c6b96f4c6996f4c6396f4c2996f4c0996f486896f446b96f442b96f442996f400096f0c6b96e4c6b96e4c6996e4c2996e442996dd46b96dc46b96d446b96cc46b96c4fff96c4fa996c4c6b96c4c6996c4c2996c47ab96c44eb96c442996c442896c442196c440996c440096c402996c402896c400896c400096c042996840289680c689680429968042896800289670c6b9670c63964042996404219400409940040092f442992c44299084409908440890444099020c099000c009000429900040990004089000400900000087ffc7f87ff0008780878878083c8772c7f8770c7f8770c738770c63870087c870087086f0c6b86c042986808688680429868002886800008678c638672d6f8672c6f867256f8670fff8670fe38670def8670ce38670c6b8670c638670c618670c608670c018670c008670863867086286708608670842867046386704218670063867006286700008660c218650c62865086286504638640c638640c618640c218640429864042186400008620c618600c608600862860086086000208600000850085c8420c438400c428400409827252d8270c6382704218122d1d8122c1d812281d812251d812241d8120c1d8100c1d810081c81000008022f1d8022d0d802250d8020c098020c0180200008000c008000800800040980004018000400800000880000007fffbf67fff3ff7fff0007fdf3fe7fddaf27eff7e37d8fbde79ff79f79ff00079bfbde798ffff798f39c798f000797ffd7797f0007800f80780078078003806fffbff6fff0006d3bbd6697fbd7693bfff693bbd6693b0006922b94690b3946800b806508a566108a565fff0ff5fff0005edf1ee5eddfff5edd0e25edd0005ad55ad5ad50a0588d39c588d0e2588d08058875ad588718c5800f8058000804833bd6483318448190c24803184478087c478007c468087c468006c4680060418087c418001c410087c41008543fff7ff3fff0003d7ffd33d7f7833d7f000387ffff387f783387f000380f3803800780283bbd6283b38227ffa7f27ff00027cca7b277aa7f2778a732758a7226786632578e532538a52252aa5f250ab5e250aa5e2508fff2508e7b2508e732508af22508a7f2508a7e2508a522508a502508a422508a102508a002508850250884225082522508210250820225080002500a522500a502500a102408a42240824224082022400a422400a002138a522122f1d2122b1d2122b1c2122b142122a1d212271d212231d210a31c2108a522108a122108a10210821221082102102f1d2102b1c210231c2100a10210000020786032022f1d20227012008a522008a02200820220082002000a0020000001877581185d783185d08216c442916c402916c402816c4020148400810c4409108442910840081044429104440107fffff07ff07f07ff00007e603d078007c077207f06dd06206c40290670c63067086306708620670463067006306580620650c6306508620650062052a05f0508a5205080520500852050085005000000408a52040804204008420400840040000002f702d018f01c013b0560122f1d012201d010201c0100810007f00300704030030842002200d000210c0000fff0000f800000f1d0000c630000bd60000a52000087c0000800000078300005ad0000429000039c00000e2000007f0000009000000800000070000006000000500000040000000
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
noncomputable def U_0 : BT := (ns (ns (bq 32 0x9854542c810e80260d2ae59863e42d2ae59861742d2ae59861542d2ae5986107f1474ab96618e5f851d2ae5986297d9474ab966181dd951d8ee5a30cf63b96887bd8a51d2ae5ab0cf4ab96ab33dc45765b94934ab8e617f10b4ab96617e50b4ab96617e10b4ab96617d15f51d2ae5acdfc525474ac589362b96b333d2b21ab0cf71c86617f14551d2ae5985ac4d9474db96886b50b51d2ae59855f21d474ab96618690b63b968c33d8ee5a21e242d36e5a20cf4ab968333d2ae59fdd91e00160) 0xb957b42c8b1e00260 [] (bq 32 0xb96b3a14cf0f9862833d626187d8a42b96b3a20cf0f986295ed0b4a9860a33d2ab681ccf3aacd8a5150b4a985ac4e10b51cca617bd8a2e5474ab96617bcb751d2ae59e9ef2b947329858a514a651cc9ef62945241473bc86826290b21b96885ed0b4a985d84e10b29b966133b96617612842be456f6b968833d2a61880cee5a21aa3398620628cee5a218833b968860ccf0f15b9456dea2092889d97b33d2ab64e10b42b9688760d51e00260)) 0xd66d0a218a42c0260 [] (ns (bq 32 0xd36e5a20cf4ab968633d2ae5a14cf4ab967c33d2ae59e8cee5b1c93329863c7bd0b0f986297618a51d2ae5985f742d2ae5985f342d2ae5ad8cee5986377bd0b32985ef6295f51d2ae5985ef541474ab96b37894951d2b1624d8ae5af8cf35cc89332bea6133cca617e9ef42d2b1624d8ae5acde242b9661898cf4a986077610ae5985d867d0b32b1c934915cca617bccee5985eb33cd05721985e933986077618a5140260) 0xdeb349863f6280260 [] (bq 11 0xd2ae5985fc57c4b61b96617bd8a57d4ae59854542c8152b96617895f1e03a61d2ae59855f1e03761d2ae5985452043061d2ae5985ef57c1c61d2ae5985ef57c15009c332985ef6294551b96885ed0b1e00360d2ae5986397dc0260)))
noncomputable def U_1 : BT := (ns (ns (bq 32 0xd36e59860543d2ae59860443d36e5a21e243d36e5a21b543d36e5b70d363b968c34d8c5b5e16d605b4db968834d36e5a0cd34bb968034d2ae725d605b4db967f6290f4ab968334d2ae59fd7b43d36e5a217843b96746296543deafaad94542d4b4ab966157ce91e1874ab9661789451d9874ab96617895f1d5874ab96617895f1d1874ab96617f15f1b5874ab9661789451a9874ab9661789451a5874ab96617f14519d874ab96617895f171874ab96617895f161874ab96617bd5f155874ab96617f15f1500270) 0x37abea618b10b1e00270 [] (ns (bq 32 0xde85b4d16d2ae5985d943deafa985d843d2ae5985be43d2ae5985bd43d2b219c4d34ac826f6294552d2ae5985d94f54b4ab96617893a52d2ae59861b43d2ae59860543d2ae5985e243d2ae5985b543d2ae59858a43d2ae5985774d94b4db96616290f4ab96615ed3552d2ae5985d84a14b4ab96617652652d2ae59855f4814b4ab968c34d2ae5a21e24614b4ab96618a50f4ab966157d0f4ab96615150f4ab96614bd1352d2ae5985454494b4ab96615151152d2ae59860543d2ae5a0cd34ab967f6290c1e00270) 0x34ab966176d451e00270 [] (bq 32 0xd2ae5985fc43d2ae5985e25294b4ab96617f10f4ab96b334d2b1625d885b4ab96617894952d2ae5985e25194b4ac589762b96617f10f4ab96617d90f4ac589762b96b334d2b21ab4d34ac80976216d2b1625d2b0625db05b6316d885b5f16d3ae5984d34ab965e34d2ae5950d34ab965334d2ae5944d34ab96507890f4ac809762b96617850f4ab96617810f4ac5a61771451e00270))) 0x34ab96617894d1e00270 [] (ns (bq 32 0x34d16d2ae525d2ae4984d34ab965e34d2ae5958d34ab965334b96617c9e243d2ae5985e143d2ae5985dd43d2ae5985da43d2ae5985d943d2ae5985d743d2ae5985d643d2ae59859943d2b21ab4d34ac867f34d2b21990d36a16d572125d2b2025d2b1a9858a57d4b4ab96617890f4ab96617850f4ac82616295e52d2ae5985e25654b4ab96617895552d2ae5985fc43d2ae5985e25514b4ab96617895352d2ae5985e25414b4ab96617890f4ac6a616294e1e00270) 0x350b96617895f1e00270 [] (ns (bq 32 0x34ab96889850f4ab96618e50f4ab96618c50f4ab96618b10f4ab96618a5d952d2ae5aa26143d2ae59861b43d2ae5985fc43b96617f1f243d2ae5985e343d2ae5b10d34ab96b634d2ae5ac0d34ab96ad34d2ae5aacd34ab968a34d2ae5a0cd34ab967f34d2ae59bcd34ab966434d2b2b25d2b1e25d2b1625d2b0d25d2b0525d2af825da85b6516d8c5b6216d705b55b96617895f1e00270) 0x34ab9661841e21e00270 [] (bq 28 0x34ab96616b12842d874ab96b36d50f4ab96616b945411874ab96b37f1453c1874ab96617bd5f36d874ab95ef62945271874ab96615150b21d874ab96616295f52d2ae59858a5648661d2ae59858a57d4b4ab96616294e52d2b1a9858a5148561d2ae59858a5148461d2ae59855f43de85b4ab96615150b205874ab96615150b1fd874ab96a89f66152d2ae59863d7f14b4ab968b34d2ae5a14d34ab967d34d2ae59f0d34ab967a9850f4ab96618f50f4ab96618e50f4ab966189d0f4ab9661855e21e00270))))
noncomputable def U_2 : BT := (ns (ns (bq 32 0x34ab96617e10f4ab96617d10f4ab96d334d2ae5adcd34ac589762b96b334d2ae5ac8d34ab96ac34d945b4ab96ab34d970f25dc45b65b94974ab8c974ab36616d50f4ab96b36d10f4ab96b234d2ae5aacd365b96616cd0f4ab96616c90f7a16d2ae5985b143d2ae5985af43d2ae5ad8d37a16d2ae5985ae43d345b4ab96616b50f7abea616b10f4ab96b36ad0f4ab96b26510f4ac36b26294542c0270) 0x34ab96617e54542c0270 [] (ns (bq 32 0xd36e59862943d2ae59862843d2ae59861543d2ae59861243d2ae59861043d2ae5aacd34ac3c976516d2ae59860f6d54b4ab96618a10f4ab966183db352d2ae59862c6c54b4ab96618a5aa52d2ae5986126554b4ac9ad09850f4ac3c974ac36618a10f4ac3c974abaa618490f4ab9c974db966181d8a52d2ae5986075ed4b4ab96ab34d96e5985b543d2ae5985b143d2ae5985ae57d4b4ab96b36d54952d2ae5ab0d34ab96ab34dc45b65b94974ab8e617f14542c0270) 0x34ab96d1985b542c0270 [] (bq 32 0x34ab965434d2ae594cd34ab965134d2ae5941ef43d2ae5ac8d34ac3c974ac34976516d2ae5985ee43d2b21985ec43d2b21985e943d2ae5aacd365b96617a10f4ac809762b966179d0f4ac5a617990f4ac3c974aba8974ab96616fd0f4ab96616dd8a52d2b21985fc5a14561d2ae5985ef6293a61d2ae59861d43d2ae59860843d2ae5985ef6293661d2ae5a30d34ab96887bd8a461874ab96617bd4544d874ab96618a5b552d2ae5986076294b4ab96616b145431874ab966183dfc42c0270))) 0x34ab965e7bd8a5140270 [] (ns (bq 32 0xd945b4ab96616e5b552d2ae5985ee43d2ae5985b96cd4b4ab9661765b152d2ae5985d867d4b4ab96617619c52d2ae5985bf6554b4ac589762b96b334d2b21ab4d34ac86ac34dc72125d2b2025d2b1f25d2b1b25d2b1a25d2b1725d885b4ac58974ac38974ac20974ac1c974ac18974abb8974abac974aba0976c16d8c5b6216d7c5b4eb96617bd8a5140270) 0x34ab96ab6e5b55140270 [] (ns (bq 32 0xd2ae5985ef6294a61d2ae5985fc7bd4b4ab96617bde252d2ae5985ef7194b4ab9661789c152d2ae5985ef6d54b4ab96b334d2b1625d885b4ab96617bd8a525874ab96617bd8a519874ac589762b96617f1ef52d2ae5985fc7b94b4ac589762b96617bd0f4ab96617b9e252d2ae5985f843d2ae5985ef7654b4ac589762b96617bdc652d2b1625d8ae5985e27054b4ab96617f10f4ab9661789bf52d2ae5985fc6e54b4ab96a49850f4ab96618310f4ac589762b96617bd0f4ab96617b90f4ab96616fdb55140270) 0x34ac1e617bd8a5280270 [] (bq 28 0xd2ae5978d34ab965334b96617c9ef43d2ae5985ee43d2ae5985e743d2ae5985bf43d2b219859d6294b4ab96617bd8352d2ae5985ef5f94b4ab96617bd7b52d2ae5985fc5d94b4ab96617f16857d874ab96617bd0f4ab966179d8a579874ab96617bd8a569874ab96617bd8a565874ab96617bd8a555874ab96617bdb552d2ae5985ef6295461d2ae5985ef6295361d2ae5985ef6295061d2ae5985ef6294f61d2ae5985ef6294e61d2ae5985ef6294d61d2ae5985fc7bd4b4ab96617bde252d2ae5985ef6d54b4ab96617bda45280270))))
noncomputable def U_3 : BT := (ns (ns (bq 32 0xd2b219860743d2ae5985f743d2ae5985f143d2ae5985f043d2ae5b1cd34ab96b634d2ae5ac0d34ab96ad34d2ae5ab0d34ab96ab34d2ae5a28d34ab968334d2ae59fcd34ab966f34d2ae5990d34acc8974ac78974ac58974ac34974ac1c974ac14974abe0977116da85b6516d8c5b6216d705b5516d345b4ab94974ab92617bd8a57c0270) 0x34ab96618718a57c0270 [] (bq 32 0xd2ae59860543d2ae5985fc43d2ae5985fa43b96617f1f27bd4b4ab969f9850f4ab966181d0f4ab96617cd0f4ab96617c10f4ab96617bd0f4ab9661799e252d2ae5985ef7714b4ab96617bdce52d2ae5985e27314b4ab9661789cb52d2ae5985ef7194b4ab9661789c252d2ae5985e27054b4ab96617bd0f4ab96617510f4ab96616e5b552d2ae5985ef6cd4b4ab9661789ac52d2ae5985e269d4b4ab9661789a652d2ae5985ef6914b4ab96617bda352d2ae5985ef6894b4ab96617899f52d2ae5985e26754b4ab96617899c52d2ae5985ef64d4b4ab96a99858a57c0270)) 0x34ab969d985ef57c0270 [] (ns (bq 32 0x2e57bd8a5149052b96617895f43b96617614543b96b65150b1e01461b96886290b1e01061b96b36294542c0e00dc34ab96618550f4ab966183db96d5874ab96a99f66152d2ae5986397dd4b4ab968b34d2ae5a14d34ab967d34d2ae59f0d34ab967a9850f4ab96618f50f4ab96618e50f4ab966189d0f4ab96618590f4ab96618550f4ab9661841ef52d2ae59863e43d2ae5986287b94b4ab966183de852d2ae59861743d2ae5986126fd8a61dc85b67d2ae534d2ae5b20d34ab96b39850f4ab96618fd0f4ab96618a5fc57c0270) 0x2e5985ac5150b0500370 [] (bq 23 0x985ef7918a5154b4a985ac5150b52d2a617bd8a2e54b4a985ef514ae52d2a61629452994b4a9858a5148652d2a615150b2054b4a985e257d0f4a985dc34d2a617614543d2ab65150b1e03b61b96617bd8a5154a617bd8a5143b0e9874a9854542c780e5874ab96617bd450d9874a986296290b52d2a618c4d34aa218a42c780d5874a986296290b081874ab96617bd45529854542c780e81c61b96617bd8a57d4ae5afab35150b0500370)))
noncomputable def U_4 : BT := (ns (bq 32 0x2e58ac973816c358a25b957b514d34a6293842d0ee5629453109052b96616290b2314b59b958a42c8b1e18721b96616294552b96616294542c7661c3e616294542c7461b96616294542d4ae56294542c901bd874ab96617bd4552d2ae5985ef2e46161d2ae5985ef5145561b96615150b1e05161d2ae5af94542c4961d2ae55150b1e04861d2ae57bd8a5154b4ab96b35150b11d874ab96617bd8a52d2ae59858a2983f61d2a618fcd34a986297bd8a52d2a617bd8a57d4b4abea6134d2a618c5ef43d2abe25d2a8825de85b4a985ef629450ec0370) 0x2e58958a42c901e00370 [] (bq 25 0x34ab96b834d2ae5ad8d34ab969e34b96618acd33816c3661628d2e59857b42cb952d2ae59850b2dd4b4ab9661788b652b96617614543d66e5a20d34ab967a42cae52d2ae5985452a94b4ab9661514a952d2ae59855f2a14ae59858a42ca352b958a5150b2754ae56294542c9352d2ae57895f43d2ae5770d34ab95d834d2ae56f0d2e57618a5150ee5629454410ee5a098a42c901e00370))
noncomputable def U_5 : BT := (ns (bq 32 0xb9661620d2e59858334b96615f0d2e5ae896e5a20970f16b945ade9857b5150f4ab96be5090f4ab96be4fd0f4a9858a4e90f4ab96be34d2abe984d34a9862134d2a61788d34a985b534d605b4a9858a34d2a61259858a5dd3843bd6e5984d2e5985774a10f4aad9454990f4a9fd8a4590b52d66e5a218a4054ae59854542cdd52b96617614543b96885dd0b3554b59b9688628c552d2a616290b2ed4b4ab96617710f4ab9661760b91e00370) 0x26180d8a5150b1e00370 [] (bq 25 0xd2a7f25d5661814d34a9860334ce05b0d985b534c36616ccd2e5985aa34b96b925be2b625c36b025d2a7725d2a6d25d1c5b3c16ce85b3916ce05b3216c385b0d16c245af298496e592c96e591c96e59058a5150b1e00370))
noncomputable def U_6 : BT := (ns (bq 32 0x36216d4ae5af8d34ab96bd34d2ae5af0d34ab96b834d2ae5adcd34acfc974acec974ac3c974abe0977a16d2ae5ad8d34ab96ae34d2ae5a88d34ab969e34d2abe9fcd311c34973816c36fa25d2aeb25d145b4416be45af6b9496e5b6496e5b0c96e5ae66134b96618dcd2e59863234b96618b8d2e5b6c970f9862b5150b1e00370) 0x34ac5abe5150b1e00370 [] (bq 25 0x2e5a225834b96b625b968825be2618b0d2e59862834b966189cd2e5ac0970d16b9661894d2e59862234d2a6187cd34a9861e6290f5916d2ae5a20d2e5a226134b96618a4d2e5a218a5ed0ee59858a5850f4ab96b634b96618dd5f43d2ae59855043d2ae5b6cd34ab96c434d2ae5afcd34ac8abe5150b1e00370))
noncomputable def U_7 : BT := (ns (bq 32 0x359beae5a210efab96829850f4abf2618c50f4abe2618b10f26b96618ad0f4ab96b634b96618c8d2e59862b8a50efab96618950f59b968834b9682984d2e5986256d50ee5986256cd0f59c3c974abf0977c16db85b5916d585b4db949759b7a8834d2b0f25d2ae5a18d36d16d2ae5a14d33bb968234d2ae59f0d34ab967a34d66889d8d2e5b5896e5a1496e5a12616290b1e00370) 0x34ab9661515131e00370 [] (bq 25 0x2e5ac0970d985e834b9661794d2e5985df34b9661764d2e5af896e5ad896e5a20973b16c3c5af816b9661760d2e5985d36290f21b966134b96617657b5154ae5985d85153d52d2afab966143d2ae59858a4d94b4a9fc97559858a5153552d2a617895f4a94b4a985e257d0f4a985d834985d8629454994ae59858a5151d1e00370))
noncomputable def U_8 : BT := (ns (bq 32 0xd2ae5985f543d2b1625d885b6016d4ae5985e243de85b4ab966177d0f4ab96617750f4ab966f34d2b1e25de85b4ab96617710f4ab96617650f4ab96b634d2b3b25d2b0f25d2af825de85b6716d285afab96617610f4ab96616f10ee5985d86d50ee5985e86cd0f4ab96616650f4ac7a6f34ce32125ccc5b21c34972d16ca6e5984d33bc8657629451e00370) 0x34ab96617e9451e00370 [] (bq 25 0xb96618a5d86294b4acbae59850f4ab96617f10f4acec974ac3c977a16d2ae5985e243d2ae5985dc43d2ae5985d843d2ae5984d2e5985e27550f7ac84974ac7a616295f52d2ae5985dc43d2b1e9858a55d4b4ab96617894a52d2ae5985e25254b4acef21af90f4ac86e5ad90f4acb4974acb0974aca8974aca49729beae59850f21b96618ad451e00370))
noncomputable def U_9 : BT := (ns (bq 32 0xd2ae57bd8a5149761d2ae58fcd34ab96297bd8a52d2ae57bd8a57d4b4abeae57bd0f7a16d2ae57bcd34ab95e634b95ef790d34ab95bf6294552d2b0f8a58a43d2ae56b0d34a81d8a5150b52d2ae57bd8a2e54b4ab95ef514ae241874ab95ef6294522d874a985b55150b229874a9858a5150b221874ab966162945219874ab96616294552d2ae5985452b88561d2ae59854542c8161d2ae5986237894b4ab96618a5dc52d2ae59863943d2ae59862c43d2ae5986297614b59c86e5a210f4ac86e59f10f21b96829850f21b96618950f59b96887bd8a1e00370) 0x34ab95ef514ae26c0370 [] (bq 25 0xd2ae5986297bd4b4ab96617bd5f52d2ae5af8d34ab968834de85b5916d2ae5985ef43d2ae5985e65154b4ac3e618a50b52d2ae5985ef2e4ae61d2ae59854542cac61d2ae59858a514a761d2ae59863f43d2ae5986296294b4ab96616295f52d2ae5a20d35916d2ae5984d2e5985e46294552d2ae5985452b8a661d2ae5985ef6294b4ac3e616290b289874ab96617bd45285874ab96617bd8a281874ab95ef6294526c0370))
noncomputable def U_10 : BT := (ns (bq 32 0xb96b39857b43b9661898d34a9860734b966167cd26181d8a5dd4552d2ab3984d34a9861f34d2a617bd8a4e14b4a985ac5152652d2a6181d8a4590b61d2ae5acd8a5150461d2ae5af9ef43d2ae5acde2514f061d2ae5a21ef628d561d2b0f986296294b4ab96616b14531586e5a426162945311874ab96617bd8a2f1874abeae59850f4ab96618c5ef52d2ae5af8d34ab968834de85b5916d2ae5985ef43d2ae5985e643b96617bde46294b4ab96beacd0f4ab96616b10f4a986076290b2e586e5985ef629452e1874ab96617bd8a2d80370) 0x2f8985ac6294542c0370 [] (bq 25 0x37acec974ac58976216d6ee5accd37a16d2ae5ac8d34ab428834d2ab39fcd34ab54974ab40973c16ce05b0dacc9738ac4970da426134b96b3974d34a9861f34d2a8825d2a7f25db45b5916d545b4a9860734cca617bcd2e5985e96294542c0370))
noncomputable def U_11 : BT := (ns (bq 32 0xd2ae5ad8d2e5986328a50f4aafa6134d2a618c4d34a9860b81d0f4a986078150f4a986368050f4ab96be7f50f4ab96617dd0f4ab96617cd0f4ab96b67bd0f4a986077890f4ab96b37190f4ab96be7050f4ab96ab34d96e525d2a8d984d34a9860734d2a61805b543d645b4ab96616c50f4ab96616c10f4ab96616b90f4ab96b634d2b3b25d2b1225d2b0f25d2af825de85b4ab96616b10f4ab96be6990f4ab96b368d4542c0370) 0x34ab96618d14542c0370 [] (bq 25 0x37a16db45b5916d2b0f25d2afc984d34ac3e4d8a50ee5ace618950f4a9862981d0f59b96887bd0ee59862c6b18a52c3e618a58a5dd4b4ab96beacd0f4ab96616b10f4a986076295f52d2ae5acd8a5254b4ab96c1ad90f4ad02e534d2ae5b70d37a16db45b4ab96be34d2ae5adab343d2ae5b04d34ab96c09850f4ab96618d54542c0370))
noncomputable def U_12 : BT := (ns (bq 32 0xb96b3985d843d2ae5985bf43b9661761ac6294b4ab96617bd8552d2ae5985ef5fd4b4ab96617bd7e52d2ae5af9ef5d94561d2ae5985ef6294261d2ae5985ef6293f61d2ae5985ef6293861d2a6181d8a5153561d2ae5985ef6292f61d2a617bd8a57d4b4a985ef629454a9874abeae5985ef52d2ae5985ef6292861d2a617bd8a57d2661d2ae5a21ef6291661d2ae5a42615151361d2b0fbe8d34ac3ebe9850f4ac3e618c62952d66e59862943d2ae59860f6d54b4ab96618d50f4ab96618b10f4ab96618a5ac52d66e5ace8843b96d6accd2e5acc96e5ac6829850f4ac3e618fd8a42c0370) 0x2e5985ef7918a5140370 [] (bq 25 0xd2ae5934d34ab964234b96618f0d2e59863b34d2a61808d34a9860134b96617c9ef43de85b4ab96617b90f4ab96617b50f7a16d2ae5985ec43d2ae5985ea43de85b4ab966134b96617bde943d2ae5985e743d2ae59bcd34ac78977a16d2ae5985e643b96617bde543d9ee5984d2e5b1c9732985ef7918a5140370))
noncomputable def U_13 : BT := (ns (bq 32 0x34ac34974ac1c974ac14974abe0977c16de85b7416dc45b6b16da85b6516d885b5c16d685b5916d5c5b5616d545b5316d345b4a16cc85b2fb94974ab90974ab8c974ab8896e5b18974a9da6134d2ae597cd34ab965d34d2ae5970d34ab96557bd8a5140370) 0x37ac3e617bd8a5140370 [] (bq 25 0xd2ae5af8d34ab96b634d2ae5ad0d34ab96b034d2ae5ab4d34ab96ac34d2ae5aacd37a16d2ae5a20d34ab968334d2ae59fcd34aa227634d2ae59bcd34ab966c34d2ae59a8d34ab966534d2ae5990d37acec974ace0977acd0974acc8974ac88977ac84974ac78974ac5a617bd8a5140370))
noncomputable def U_14 : BT := (ns (bq 32 0xd2afab966143d2ae5986317994afab966134b96617e9ef7914b4ab96b334d2ae5a426143d2ae59862943d2ae5985ef43d2ae5985e67714b4ab96b334d2ae5a426143d2ae59862943d2ae5985f743d2ae5985ef7614b4ab96617bdce52d2ae5985b96d54b4ab96617bdb352d2b21b966143d2ae5985d86b14b4ab96617bda252d2ae5a42616654b4acef21acd0f4acc4974acc2e534d2ae5aa66143d2ae59861c43d2ae5985f743d2ae5985f343d2ae5985f143d2ae5985f043d2ae5b70d34ab96c77bd8a5140370) 0x34ab96617e9ef5140370 [] (bq 25 0x34ab96617998a55d874ab96617bd8a549874ab96617bd8a529874ab96617bd8a525874ab96617bd8a521874ac86e5afab352dd74a25d2afab96be43d2afab968843d2b4625d2b2725de85b5916d2afa25d2af7b94d34ab96bb34d2ae5a74d34ab969534d2ae5a4a6143de85b4ab96618c50f4ab96618bd0f4ab96618150f4a986318090f4ab96617f9ef5140370))
noncomputable def U_15 : BT := (ns (bq 32 0xd645b4ab96618a50f4ab96618950f4ab966188d0f4ab96618450f4ab966183d0f4a9863f34d2a618a6017bd4b4ab96618fd0f4ab96618a5e652b96618f1ef7918a61d2ae5985ef6296361d2afab94d34ab96be9850f4ab96618e90f4ab96618c50f4ab96617f1ef52d2ae5accd34ab96909850f4ab96618fd0f4ab96618a50f4ab96617bde252d2ae5985ef6d54b4ab96be34d2ae5a20d34acec974ac3c977a16d2ae5985ef43d2ae5985e643b96617bde46294b4ab96617bd7757c0370) 0x37ab96618a5ef6280370 [] (bq 24 0xb9661629453107861d2a617bd8a5143b61b96617bd8a51414011c34abeae59863f52d2b26b96618c54b4abeae5986297bd874acd2e59863f52d2b21c3cd34acd2e59862952d674a25d2b26b968843d2ae5b2cd359b968834d2ae5a08d34ab967b9850f4ab96be34d2ae5a20d37a16d2ae59863f43d2ae59863c43d2ae59862c43d2ae59862a43d2ae5af8d34ab96888a5ef6280370))
noncomputable def U_16 : BT := (ns (bq 32 0xd2ae5986297bd8a61d2ae5985ef6295f61d2afab966143d2ae5986317bd4b4ab96be34d2ae5a20d37a16d645b4ab96617bd0f4ab96617990ee5985ef7918a515874ac3e618a58a52d2ae5afab343d2ae5985ac43d2a6181d8a5150b61d2ae5985ef628b961d2ae5985ef514ae61d2ae59858a514a661d2ae57bd8a5149061d2ae5985e257d4b4ab96617710f4ab96617610ee5985d86294552b9661629454414b59b968834b9682984d2e5986256290f4ab96b634b96618acd33816c3661628d2e59857b5150b1e00470) 0x34ab96618fdef6280470 [] (bq 25 0x34ab96617895f1e02171d2ae59854542c78075c74ab96617bd4542d8b4ab96615150b2058b4ab966157d137a17d2ae59854542c7862b96615150b1e03a62d2ae5985451e030071c74ab96615150b1e01b71d2ae5985ef6294562d2ae5985e25147805dc74ab96615150b1e01671d2ae5985ef5150b62d2ae59854542c78055c74ab96617bd8a57d8b4ab96616b14542d8b4ab96617895f53d2ae5985d851478051c74ab96617bd8a5158b4ab9661789451e01171d2ae5985b55150b03dc74ab96617bd8a5158b4ab9661789451e00800e034ab96617bd8a5140570))
noncomputable def U_17 : BT := (ns (ns (bq 32 0x34ab9661629451e02e71d2ae59858a514780b5c74ab96617bd8a5158b4ab9661629452158b4ab96616295f53d2ae59858a5394f4ab9661789134ab96616d5134ac689b4ab9661629451e02c71d2ae59854542c780adc74ab96616294542c2a71d2ae5985ef6295f62d2ae5acdb55150b62d2ae5985e257c7809dc74ab96616294542c2571d2ae5985ef6294562d2ae5985e251478091c74ab96617bd8a57d8b4ab96617bd8a5298b4ab96617f1ef53d2ae5985ef7894f4ab96617bdb553d2ae5985ef6914f4ac1c9b4ab96617bd8a5158b4ab96617895f53d2ae5985e25294f4ab96617f1134ab9661789451e02371d2ae5985ef6294562d2ae5985e2514780880380) 0xd2ae59858a514780bc0380 [] (bq 32 0x34ab966142c781543f71d2ae59858a42c780f9c74ab96617bd8a57d8b4ab96615150b2058b4ab96617895f53deb219858a5154f7abea615150b1e03b71b96617bd8a5150b62c86e59858a5154ee59858a59512e59858a57d12fab966135b9661788d6e5985b535b967426b96616294542c780e9c74ab96615150b1e03771d2ae5985ef6294562d2ae5985e2514780d9c74ab9661629451e03471d2ae59858a514780cdc74ab9661629451e03271d2ae59858a514780c5c74ab96617bd8a5158b4ab9661629452198b4ab96616295f53d2ae59858a5654f4ab9661789134ab96616d5134ab9661629451e18ae59858a514780e83071d2ae5985ef629450bc0380)) 0xd2ae59858a42c580fc0380 [] (ns (bq 32 0x34ab96616295f53d2ae5985e244d2ae5985b544d2ae59859544d2b0f26d2aea26d2ae59858a5150b135c74ab96616294542c4c71d2ae5985ef6295f62d2ae5985b96d54f4ab96617a18a5158b4ab966183db553d2ae5985b557d4f4ab96617f1134ab96ab35d2b0f26d945f4ab96616d5134ab96616cd4542d8b4ab96617895f1e04b71d2ae59858a42c78119c74ab96616290b1e04571d2ae59858a42c78111c74ab96616290b1e04271d2ae59858a42c78105c74ab96616290b1e04071d2ae5985ef6290b62d2ae5985e244d2ae5985b544d2ae5a00d74b17d2ae59858a42c780fc0380) 0xd2ae5986126290b1340380 [] (ns (bq 32 0xd2ae5985b544d2ae59859644d2ae59858a5150b171c74ab96616294542c5b71d2ae59858a5150b169c74ab96616294542c5971d2ae59858a57d4f4ab9661789134ab96616d5134ab9661651134ab96b235d2ae59858a5150b161c74ab96615150b1e05771d2ae59854542c78159c74ab96617bd4542d8b4ab966157d134ab96ae35d2ae59854542c7862d2ae59854542c58155c74ab96617bd8a57d8b4ab96617a18a5158b4ab96616d55f53d2ae5985fc44d2ae5aacd74ab96616d5134ab96616cd4542d8b4ab96617895f1e05471d2ae59858a5150b149c74ab96615150b1e05171d2ae59858a5150b13dc74ab96616294542c4e71d2ae5985bf629451340380) 0xd2ae5985e25150b1700380 [] (bq 7 0xd2ae59854542c7818dc74ab96615150b1e06271d2ae59854542c78181c74ab96615150b1e05f71d2ae59854542c78179c74ab96615150b1e05d71d2ae59858a57d0b1700380))))
noncomputable def U_18 : BT := (ns (ns (bq 32 0x34ab96616d5134ab96616cd134ab96b235d2b0f26d2b0d26d945f4ab96616294542c7471d2ae5acd8a5150b1cdc74ab96617bd8a5158b4ab9661789451e07271d2ae59858a5150b1c5c74ab96616294542c7071d2ae59858a5150b1bdc74ab96617bd8a57d8b4ab96616e58a5158b4ab966183d8a53d2ae5aacd765b96616294542d8b4ab96617895f1e06e71d2ae5985fc44d2ae5985b55150b62d2ae5985e257c781b5c74ab96616d54542c6c71d2ae5985b55150b1adc74ab96616294542c6a71d2ae59858a5150b1a5c74ab96616294542c6871d2ae5985ef6294562d2ae5985b55150b62d2ae5985e25147819dc74ab96616d54542c6671d2ae59858a5150b1940380) 0xd2ae5985e25150b1d00380 [] (bq 32 0x34ab96617895f53d2ae5985fc44d2ae5985e2514ae62d2ae5985e257ca862d2a616294542ca562d2ae5985e2514a162d2ae56294542c9f62d2ae56294542c9e62d2ae56294542c9d62d2ae5985e25149b62d2ae56294542c9a62d2ae56294542c9862b96616294542c9562b96616294542c9262d2ae5985e257c9062b96616294542c8962d2ae59854542c8162d2ae59854542c8062d2ae5985e257c781e1c74ab96616294542c7771d2ae59858a5150b1d9c74ab96616295f53d2ae5985e244d2ae5985b544d2ae5985b344d2ae5ac8d74ab949b4ab92616294553d2ae59858a5090b1d5c74ab96617b98a5158b4ab96618a18a53d2ae59858a57d0b1d00380)) 0xb96616294542cb11e00380 [] (ns (bq 32 0xd2ae59854542ce462d2ae59854542ce362d2ae59854542ce262d2ae5985e257d4f4ab96617614537d8b4ab96615150b3758b4ab96615150b3718b4ab96615151353d2ae59862944d2ae59855f44d2ae59854544d2ae59852f42cdb62d2ae5985e257cda62d2ae5985e257cd962d2ae5985e244d2b219858a57cd762d2ae5985e257d4f4ab96617614553d2ae59858a4d54f4ab9661815134ab968335d2ae59fd8a42cd562b96616294542cce62d2ae5985e2514cb62b96616294542cc862d2ae5985e257cc562b96616294542cc262d2a616294542cc162d2a616294542cc062b96616294542cbd62d2ae5985e257cb962d2ae5985e257cb61e00380) 0xd2ae59854542ce51e00380 [] (ns (bq 32 0x34ab96617894540d8b4ab9661629454098b4ab96616295f4058b4ab9661629454018b4ab9661629453fd8b4ab96617895f53d2b169858a514fe62d2ae59858a514fc62d2ae59858a514fb62d2ae59858a514fa62d2ae5985e2514f962d2ae5985e2514f862d2ae5985e257cf662d2ae5985e257cf562d2ae5985e2514f362d2ae5985e2514f262d2ae5985e2514f162d2ae5985e257d4f4ab96617894953d2ae5985fc44d2ae5accd74ac589b6217d2ae5985e244d2ae5985dc514f062d2ae5985fc44d2ae5985e2514ec62d2ae5985e2514eb62d2ae59854542ce962d2ae59858a514e862d2ae59858a57ce762d2ae59854542ce61e00380) 0xd2ae59857e515041e00380 [] (bq 7 0x34ab9661785134ab96616d5134ab96b335d2ae59bcd74ac809b6217d2ae59858a515041e00380))))
noncomputable def U_19 : BT := (ns (ns (bq 32 0xd2ae59858a4b14f4ab96616292b53d2ae59858a4a54f4ab9661815134ab9661789134ab96616d5134ab9661629134ab96615dd2853d2ae59858a49d4f4ab9c9b4db9661629134ab96615ed2653b96616294548d4f4ab96615152053d2ae5a30d74ab96886291853d2ae59860544d2ae5a21e244d2ae5a21b544d2ae5b70d74d17d2ae5a20d74ab968335d2ae59fd8a4594f4ab96615151342d8b4ab9661629454298b4ab9661629454258b4ac86616294541d8b4ab9661629454198b4ab9661629454158b4ab96616295f53d2ae59858a579041e00380) 0xd2ae59858a4b50b1e00380 [] (bq 32 0xd2ae5af8d74ab968835d2ae5a0cd74d17d2ae59858a44d2ae59857e4fd4f4ab96616293e53d36e59858a44d2ae59857b4f54f4ab96616293c53d2ae59858a4ed4f4ab96616293a53d2ae59858a4e54f4ab9661789134ab96616d5134ab96be35d2ae5a20d74ab967f35d2b2126d605f4ab96616293853d2ae59858a4dd4f4ab96616293653d2ae5985e244d2ae59858a4d14f4ab96616d5134ab96616293253d2ae59858a4c14f4ab9661789134ab96616d5134ab96616292f53d2ae59858a4b90b1e00380)) 0xd2ae5985b54fd0b1e00380 [] (ns (bq 32 0xd2afa9858744d2ae59858644d2ae59858444d2ae59858344d2ae59858144d2ae59858044d2ae5ad8d77a17d2ae59857e44d2ae59857d44d2ae59857c44de85f4ab96615ed134ab96615e9134ab96615e5134d17d2ae59857844deafa9857744d2ae59857544d2ae59857444d2ae59857344d2ae59856e44d2ae59856d44d2ae59856c44b9661629645154f4ab96616294453d2ae5985e244d2ae5985b544d2ae526d2ae49858a5094f4ab96616294053d2ae5985e24fd0b1e00380) 0xd2ae5985885150b1e00380 [] (ns (bq 32 0x35117d405f4e17d345f4c17d2c5f4a17c0ae526d2ae426d2ae326d2adf26d2ace26d2acd26b96ca26b969926d2a8e26b9673984d74ab966035d2ae5978d74ab965935d2ae5958d74ab965435d2ae594cd74ab965135d2ae5940d74ab964c35d2ae592cd74ab964735b9661900d6e5985ff35b96617c98a44d2ae5985895150b1e00380) 0xd56e59858a5150b1e00380 [] (bq 7 0xd945f6317d885f5f17d785f5c17d62e59858a5150b1e00380))))
noncomputable def U_20 : BT := (ns (ns (bq 32 0xd2b1f26d2b1e26d2b1a26d2b1826d2b1726d885f4ac589b4ac549b4ac509b4ac409b65c3c9b4ac389b4ac349b4ac249b4ac209b4ac1c9b4ac189b4ac149b4abec9b4abe09b7abd49b4abc89b4abc09b4abbc9b4abb89b4abb09b4abac9b4aba89b4aba09b4ab989b7117db2e59858a5150b1e00380) 0xd2b209858a5150b1e00380 [] (bq 32 0x34ab96ae35d2b2126d2ae5ab4d74ab96ac35d945f4ab96ab35d2ae5aa8d74ab968a35d36e5a20d74ab968735d2ae5a0cd74ab968035d2b2126d545f4ab967f35d2ae59f8d74ab967435d2ae59c4d74ac789b4ab966f35d2ae59acd74ab966935d2ae59a0d74ab966635d2b2126da85f4ab966435d2ae598cd74acc89b4acac9b6a17d57219858a5150b1e00380)) 0xd2ae5ac18a5150b1e00380 [] (ns (bq 32 0x34ab9661661134ab966165d134ab9661659134ab9661655134ab9661651134ab966164d134ab9661649134ab9661645134ab9661641134ab966163d134ab9661639134ab9661635134ab9661631134ab966162d134ab96db35d2ae5b5cd74ab96d435d2ae5b4cd74ab96c735d2ae5b10d74ab96bf35d36e5af8d74ab96bd35d2ae5ae0d74ab96b735d2af826de85f4ab96b635d2b1626d8ae5accd74ab96b235d2b0dac18a5150b1e00380) 0xd2ae5985995150b1e00380 [] (ns (bq 32 0x34ab967f35d2ae59bcd74ab966435d2b1e26d2b1626d2b1026d2b0d26d2b0526d2af826da85f6517d885f5c17d545f5117d345f4ab949b4ab926135b96617c9b544d2ae5985b444d2ae5ac0d74ac349b4ab96616cd134ab96616c5134ab96616b9134ab96616ad134ab96616a9134ab9661691134ab96b335d2ae5985a344d2b0526d2ae5985a25150b1e00380) 0xd2ae5a0db55150b1e00380 [] (bq 7 0xd2ae5985c444d2ae5985b644d2ae5afcd74ab96b635d2ae5ac0d74ab96ad35d2ae5aadb55150b1e00380))))
noncomputable def U_21 : BT := (ns (ns (bq 32 0xda85f6517d885f5c17d545f5017d345f4ab949b4ab926135d2ae5958d6e5985f2789134ab9661785134ab9661779134ab9661775134ab966f35d2b1e26d2ae5985dc44d2ae5985da44d2ae5985d944d2ae5985d744d2ae5985d644d2ae5985d244d2ae5985d044d2ae5985cf44d2ae5985ce44d2ae5985cd44d2ae5985c944d2ae5985c744d2ae5accd74ac589b6217d2ae5985c65150b1e00380) 0xd2af8985e25150b1e00380 [] (bq 32 0xd2ae5a9cd74ab96a335d2ae5a88d74ab969e35d705f4ab969d985134ab966186d134ab9661865134ab966182d134ab9661825134ab967f35d545f4ab9661815134ab96617f1134ab96617ed134ab96617e912e5985fc7c9134ab966178d134ab96c435d2ae5ad8d74ab96b035d2ae5ab4d74ab96ab35d2ae5a0cd74ab967f35d2ae59bcd74ab966435d2b2b26d2b1e26d2b1626d2b0d26d2b05985e25150b1e00380)) 0xd2ae5aa2615150b1e00380 [] (ns (bq 32 0xd2ae59858a54d4f4ab9661789134ab96616d5134ab96616295253d2ae59858a5454f4ab96616295053d2ae59858a5394f4ab96616294d53d2ae59858a52d4f4ab9661789134ab96616d5134ab9661691134ac1c9b4ab96616294a53d2ae5985e244d2ae5985c644d2ae5985b544d2ae5accd74ac589b6217d2ae59858a5254f4ab9661789134ab96616d5134ab966435da85f4ab96616294853d2ae59858a51d4f4ab96616294653d2afab96b644d934a26d2b3bb969d44d2ae5b3e615150b1e00380) 0xd2ae59858a5510b1e00380 [] (ns (bq 32 0x34ac349b4ac1c9b4ac149b4abe09b6a17d945f6317d885f5c17d545f4d17d2ae526d2ae4984d74ab965e35d2ae594d8a44d2ae59858344d2ae59857e44d2ae59857b57d4f4ab96616295e53d2ae59858a5714f4ab96616295b53d2ae59858a5694f4ab96616295953d2ae59858a5614f4ab9661789134ab9661771134ab96616d5134ab966f35d2b1e26d2ae59858a55d4f4ab96616295553d2ae5985b55510b1e00380) 0xd2b169858a57d0b1e00380 [] (bq 7 0xd2ae5aacd74ab968a35d2ae5a0cd74ab967f35d2ae59bcd74ab966435d2b1e9858a57d0b1e00380))))
noncomputable def U_22 : BT := (ns (ns (bq 32 0xd2ae59861344d2ae59861244d2b0f26d2ae59861144d2ae59861044d2ae5aacd74ac3c9b6517d2ae59860f44d2ae59860e6294f4ab9688985134ab96618c5134ab96618b1134ab96618a57b53d2ae59858a5954f4ab96616296153d2ae59858a5814f4ab969d985134ab9661815134ab96617f1134ab9661789134ab9661771134ab9661739134ab9661719134ab96616d5134ab96616cd134ab9661691134ab966168d134ab9661689134ab966164d134ab96b635d2ae5ac18a57d0b1e00380) 0xd2ae5986146290b1e00380 [] (bq 32 0x34ab968435d2ae5a08d74ab967d35d2ae59f0d75c17d2ae59ecd74ab967a35d2ae59e4d74ac9a76985134ab9688961134ab9688949134ab96618f5134ab96618f1134ab96618e5134ab96618e1134ab96618cd134db96618c5134ab96618c1134ab96618b5134ab96b635d2af826de85f4ab96618b1134db96618a5134ab96618a1134ab966189d134ab96b035d2b0d26d2ae59862544d2ae59862244d2ae59861644d2ae5986156290b1e00380)) 0xd2ae5a16616290b1e00380 [] (ns (bq 32 0xd2ae59ee6144d2ae59863844d2ae59862c44d2ae59862544d2ae59861144d2ae59860f7894f4ab968235d2ae59ee6144d2ae59863344d2ae59862c44d2ae59862544d2ae59861144d2ae59860f6d54f4ab9661895b353d935926d374a26d2b22b968844d674a26d2b26b968344d934a26d2b3bb968244d674a26d2b26b967f44d934a26d2b3bb967b44d2ae5b68d74ab96d635d2ae5b48d74ab96d135d2ae5a2cd74ab968935d36e5a22616290b1e00380) 0xd2ae5a0a617890b1e00380 [] (ns (bq 32 0xd2b219858a57d2662d2ae59858a57d1f62d2ae59858a57d1e62d2ae59858a5151d62d2ae5985e257d1c62d2ae5985e25151a62d2ae5985e257d4f4ab9661789454618b4ab96617895f53d2ae59858a4d51662d2ae59858a5151462d2ae5a426144d2ae59858a5151362d2ae59858a57d1062d2ae59858a5150f62d2ae59858a5150e62d2ae59858a5150d62d2ae5a226144d2ae59863144d2ae5986296294f4ab9661789134ab96616295f53d2ae5985e244d2ae5985b544d2ae59858a44d2ae5985775154f4ab96616293d53d2ae59858a4990c62d2ae5a767b9854f4abeae59862c53d674a26d2b26b96618150b1e00380) 0xd2ae5985e257d261e00380 [] (bq 7 0xd2ae5985b544d2ae59fcd75517d2ae59858a5153562d2ae5985e244d2b219858a57d2a62d2ae59858a4d9281e00380))))
noncomputable def U_23 : BT := (ns (ns (bq 32 0xd2ae5985d944d2ae5ad8d74abe09b7a17d2ae5985d844d2ae5985d344d2ae5985bf44d2ae5985bc44d2ae5985bb44d2ae5ab4d74ac3c9b4ab96616e9134ab96ab35d2b0f26d945f4ab96616e5134ab96616e18a53d2ae5985d95ed4f4ac86617896953d2ae5985fc44d2ae5985e257d4f4ab96617895d53d2ae5985e25294f4ab9661789495158b4ab96617895f4f58b4abeae59858a53d2ae59858a5153662d674a26d2b26b96616294f4ab96616295f53d2ae59861b44d2ae598605515351e00380) 0xd2ae5985df629451e00380 [] (bq 32 0xd2ae5985e27614f4ab9661789ba53d2ae5985e26e54f4ab966193d134ab96617d5134ab96617a1134ab9661761134ab96616e9134ab96616e5b553d2ae5985e86cd4f4acef219c9134ac86e59bd134ab96a535d2ae5a90d74ab96789851364d289b4aceee535d705f4ab966193d134ab9661835134ab9661831134ab96617d5134ac589b4ac1c9b62b96617bd134ab96617b9134ab96b035d2b0d26d2ae5985e844d2b1626d2b0726d8ae5985e2629451e00380)) 0xd2afab9661761451e00380 [] (ns (bq 32 0xd2ae5a766193d4f6dd289b4ac86e5985fc53d2ae5985fc7a14f7ad289b4acef2135deb6d26db76426df85f6e17db45f6217d805f52d289b4aca09b4ac9c9b4ac849b4ac749b4ac589b4ac1ee535d2ae5a58d74ab969535d2ae5a50d74ab969235d2ae59c26144d2ae59865d44d2ae59864f44d2ae59864e44d2ae59864344d2ae5985e87894f4ac86e5985dc53d674ab9661765451e00380) 0xd2ae5aa26193d451e00380 [] (ns (bq 32 0xd2ae5985e27554f4ac86e5985134ab96617f1134ab96617bd134ab9661789b553deb4a26d2b3bc84d74ac870f35d2b3426d2b2e26d2b2126d2b1db94d74ab96cb985134ab966193d134ab96617f1134ab96617bd134ab96617a1134ab9661789134ab9661761134ab9661751134ab96616e9134ab96616e58a53d2ae5985e25dd4f4ab9661789134ac86616296953d2ae5985e257d5f62d2b21b96616295762d2ae5985e257d5662d2ae5985ef44d2ae5985e26294a62d2ae5985ef44d2ae5985e2629491e00380) 0xd2ae5985e27895f1e00380 [] (bq 7 0xd2ae59864644d2ae59863f44d2ae59863a44d2ae59863144d2ae59862944d2ae5985fc44d2ae5985ef7895f1e00380))))
noncomputable def U_24 : BT := (ns (ns (bq 32 0xd2ae5986257a14f4ab96618e5134ab96618b1d853d2ae59861544d2ae59860f6e58a62d2ae5985fc7bd4f7a17de45f7517db85f6d17d9c5f6417d645f4ad289b4acec9b4acb89b4aca09b4ac989b4ac849b4ac3c9b4abe89b4ab96e535d2ae5b74d74ab96c535d2ae5af8d74ab96b335d2ae5a40d74ab968c35d2ae5a20d74ab967235d2ae5986617895f1e00380) 0xd2ae59863d7a18a1e00380 [] (bq 32 0xd2ae5985b55150b331c74ab96617bd8a514cb71d2ae5985ef6295f315c74ab96617bd8a57cb971d2ae5985ef6295f2d9c74ab96616294542cb471d2ae59858a5150b2cdc74ab96617bd8a514b071d2ae5985ef6295f62d2ae5985fc7bd4f4ab96617bde253d2ae5985ef6d54f4ab96617bd8a514ae71d2ae5985ef6295f299c74ab96617bd8a514a171d2ae5985ef6294526dc74ab96617bd8a57d8b4ab96616fd8a5149071d2ae5985b55150b229c74ab96616294542c8671d2ae59858a5150b62d2ae59858a514ae215c74ab96616294542c8371d2ae59858a5150b209c74ab96616294542c8171d2ae59858a5150b1f5c74ab96616294542c7c71d2ae59858a5150b1edc74ab96616294542c7a71d2ae59858a5150b1e5c74ab967d35d2ae59ee6193d8a1e00380)) 0xd2ae5985ac5150b3540380 [] (ns (bq 32 0xd2ae5985ef629453e1c74ab96617bd8a57cf571d2ae5985ef629453cdc74ab96617bd8a514f271d2ae5985ef629453c5c74ab96617bd8a57d8b4ab96617bd8a5258b4ab96617f1ef53d2ae5985ef7894f4ab96617bdc653d2ae5985e27054f4ab96617bdb553d2ae5accd74ac589b6217d2ae5985ef44d2ae5985e66294562d2ae5acdb55150b3c1c74ab96b36d54542ced71d2ae5985ef6d54f4ab96617bd8a514ec71d2ae5985ef629453adc74ab96618a5b542cea71d2ae5985ef6295f62d2ae5985ac5150b37dc74ab96617bd4542cdb71d2ae5985ef6295f369c74ab96617bd8a57cd971d2ae5985ef6295f35dc74ab96617bd8a57d8b4ab96618a5b553d2ae5986076290b3540380) 0xd2ae5985ef629453e40380 [] (ns (bq 32 0xd2ae5990d74ac849b6a17d2ae59859d44d2ae59859c44d2ae59859b44d2ae59859a6294f4ab96616d57f53d2ae5985ef44d2ae5985ae5f94f4ab96617bd134ab96616c57b53d2ae59859f44d2ae59859c5dd4f4ab96617f1134ab96616d57653d2ae5985b55c14f4ab96616d56f53d2ae5985fc44d2ae5985b55a14562d2ae5985ef6294262d2ae5985ef6293f62d2ae5985ef6293862d2ae5985ef6292f62d2ae59860844d2ae5985ef6292862d2ae5986296d54f4ab966181d8a4590b71d2ae5985ef44d2ae5985e762945411c74ab96617bd8a5150371d2ae5985ef6295f3f80380) 0xd2ae59859e6294542c0380 [] (bq 7 0xd2ae5985ac44d2ae5985a844d2ae5985a744d2ae5985a644d2ae5985a544d2ae5985a044d2ae59859f6294542c0380))))
noncomputable def U_25 : BT := (ns (ns (bq 32 0x34ab949b4ab909b4ab8e6135b96617c9ef44d2ae5985ee44d2ae5985ed44d2ae5985ec44d2ae5985ea44d2ae5985e944d2ae5985e744d2ae59bcd74ac789b4ab9661799134ab9661745134ab9661731134ab966172d134ab9661729134ab9661721134ab966170d134ab9661709134ac589b6217d2ae5985c144d2ae5985c044d2ae5985bf44d2ae5aacd765b96616d5134ab96616c5134ab96616c1134ab96616b9134ab96b635d2af8985ac6294542c0380) 0xd36e5985ef6294542c0380 [] (bq 32 0x34ab967f35d2b2126d545f4ab966181d134ab9661819134ab96617dd134ab96617cd134ab96617c5134ab96617c1134ab96c735d2ae5ad8d74ab96b035d2ae5ab4d74ab96ac35d2ae5aacd74ab968335d2ae59fcd74ab966f35d2ae5990d74acc89b4ac789b4ac589b4ac349b4ac1c9b4ac149b4abe09b7117da85f6517d885f5c17d56e5985ef6294542c0380)) 0xd2ae5986086294542c0380 [] (ns (bq 32 0x34ab96618a5134ab96617bdb353d674ab96616c54f64d2ae5985ae53d2afab966144d2ae5985e244d2ae5985b56b14f4ab9661789134ab96616d5a653d2ae5985ef6914f4ab96617bda353d2ae5985ef6894f4ab9661789134ab96616d59f53d2ae5985e244d2ae5985b56754f4ab9661789134ab96616d59c53d2ae5985ef64d4f64d289b4aceee5a7d134ab96d035d2b0daccd74ab96a935d2ae5a98d74ab96a135d2ae5a80d75c17d2ae5a7e6144d2b0d9862944d2ae59861c44d2ae5986186294542c0380) 0xd2ae5ace616cd4542c0380 [] (ns (bq 32 0xdeb6726d9f5926dcc5f7217da05f6717d985f65d289b4ac32e535d2ae5b84d74ab96d835d2ae5b20d74ab96b335d2ae5ac4d74ab96ab35d2ae5a7cd74ab969b985134ab96618fd134ab96618a5134ab9661899134ab966188d134ab966183d134ab966181d134ab9661805134ab96617f5134ab96617bd134ab9661799134ab9661751134ab966172d134ab9661705134ab96616e5b553d9f4ab96616cd4542c0380) 0xd2ae5ace886d54542c0380 [] (bq 7 0x34ab9661789c253d2ae5985e244d2ae5985c944d2ae5985c67054f64d289b4aceee535d2ae5afab36d54542c0380))))
noncomputable def U_26 : BT := (ns (ns (bq 32 0x34ab96617bd134ab96617058a5258b4ab96617bd134ab96616758a5218b4ab96a3a7d134ab969fa766153d2ae59860b81d4f4ab966181e0553dc85f67d2ae535d2ae5b20d74ab96b3985134ab96618fd134ab96618a5fc53d2ae5a766144d2ae59860544d2ae5985fc44d2ae5985fa44b96617f1f27bd4f4ab96617ede653d2ae5a7e6144d2ae59860744d2ae5985f344d2ae5985ef44d2ae5985e67894f4ab96617bd134ab9661799dc53d2ae5985ef7394f4ab9661789cc53d2ae5985e244d2ae5985d244d2ae5985ce72d4542c0380) 0xd2ae5985ef6294a42c0380 [] (bq 32 0x34ab968235d2ae59ee6144d2ae59863c44d2ae59862c44d2ae59862544d2ae59861144d2ae59860f7bd4f4ab966183db553d2ae59862c6b18a62d2ae5985fc7bd4f4ab96617bde253d9f4ab94d74ab96b3985134ab96618fd134ab96618a5134ab96617bdb553d2ae5a7e6144d2ae59860744d2ae5985ef44d2ae5985e644d2ae5985cb44d2ae5985c144d2ae5985ac44d2ae5985a744d2ae5985a644d2ae59859f44d2ae59859d44d2ae59859c6295f62d2ae5985ef44d2ae5985e66295762d2ae5985ef44d2ae5985a66295242c0380)) 0xd2b26b966181d8a42c0380 [] (ns (bq 32 0xd2ae5985ef6e54f4ab96616e5b553d2ae5985d86b18a62d2b21985ef6296962d2b21985ef6296862d2ae5985fc7bd4f4ab96617bde253d2ae5985ef6d54f4ab96617bd8a57d8b4ab96617bd8a5758b4ab96617bd8a5298b4ab96617bd8a5254571d2ae5985ef6295f4f5c74ab9661871134ab966181d134ab96617bd8a5153571d2ae5985ef6295f4a9c74ab96617bd8a57d2671d2ae5985ef6295f46dc74ab96617bd8a5151a71d2ae5985ef6295f62d2ae5985ef62945461c74ab96617bd8a57d1671d2ae5985f044d2ae5985ef44d2ae59859f62945431c759d289b4ac9ae535d2ae5a42618a5b562d2ae5a7e7b9854f4ac9b0f9862953d674ab966181d8a42c0380) 0xd2ae5985ef6e98a5140380 [] (ns (bq 32 0xd2b21c3cd77adb49b6dd909b7e17db85f6d17d885f6017d4b4a26d2b2826d2b2726d2b2126d2b1d26d2b1626d2b07b94d74ab969635d2ae5a54d74ab969435d2ae5a48d74ab9670985134ab9661975134ab966193d134ab9661939134ab966190def53deb4ab96617b94f67d2ae535d2ae5ace6144d2ae59862944d2ae5985ef7a14f4ac86e5985e653d2ae5985f744d2ae5985ef7618a5140380) 0xd2b3bc86617bd8a5140380 [] (bq 7 0xdb74a26d2b21b96617bde262db74a26d2b21b96617bdb562d2ae5aa4d74ab969f9864f53deb4ac86617bd8a5140380))))
noncomputable def U_27 : BT := (ns (bq 32 0x34ac849b4ac3c9b4abe89b4ab96e535d2ae5b74d74ab96c835d2ae5af8d74ab96b335d2ae5a40d74ab968c35d2ae5a20d74ab967235d2ae59866144d2ae59865744d2ae59864644d2ae59863f44d2ae59863a44d2ae59863144d2ae59862944d2ae5985fc44d2ae5985ef7bd4f4ab96617bde453d2ae5985ef7894f4ab96617bdb553d2ae5985ef6298a62d2ae5985ef6297762d2ae5985ef6297662d2ae5985ef6296962d2ae5985ef6296862d2ae5985ef6295f57dc74ab96617bd8a57d5671db74ab96617f1ef5140380) 0xd2b26b96617bd8a57c0380 [] (ns (bq 32 0x34a9858a5150b1e01971d2ae5985ef6294562b96b3984d6e5985ef6294542d8b21b96616294553b96616295f44beae526b96be984d6e5985e235b96616d4d6e59859335b9661628d6e5985775150b53b96616290b2e54ee56294542c901e01471b96616294542c78049c6e59858a5150b1e01071b96616294542c78039c6e59858a5150b1e00971b96616294542c7801c0480de85f7517dc85f6e17db45f6717d905f5917d2b4a26d2b3b26d2b3426d2b28b96617bd8a57c0380) 0xd2a615150b1e03b0700480 [] (bq 7 0x2e59858a5150b1e02671d2ae5985ef6294562d2ae5985e25147808dc74ab96617bd8a5142171d2a616294542c78081c74ab9661629451e01f71d2ae59854542c780700480)))
noncomputable def U_28 : BT := (ns (bq 32 0xd2ae5985ef6294562d2ab3984d74a9862935d2a617bd8a5150b62d2b21984d74a985ef35d2a617898a5154f4a98629629134a9858a57d134abe89b4aafa6135d2a618c4d74a985e235d2a616d4d74aaf89b4aa209b7a17d2a61628d74a985775150b53d2a61629453f94f4a9858a514c553d2a616290b2e54f4a9854542cae1e03b71b96616294542c78629858a5150b1e03b0e9c74ab96615150b1e03671d2a616294542c780d5c74ab9661629451e18b4a9858a514780ec3071d2ae59858a5154f4ab9661514ae1e02c71d2ae5985ef6294509c0480) 0xd2ae59858a314780fc0480 [] (bq 9 0xd2ae55150b24078141c74ab96616294542d8b4ab958a5150b2404d71d2ae5985ef6294562d2ae5985b55150b12dc74ab96616294542c4971d2ae5984d74ab958a5150b1e04771d2ae59858a42c780fc0480))
noncomputable def U_29 : BT := (ns (bq 32 0x34a9858a5150b2287871d2ae59858a5150b1d5c77a17d2ae59858a5150b62b96616294542c781d1c6e59858a5150b1e07271d2ae5985ef6294562b96b326b96909858a5150b62c86e5984d6e5985e86294553b96618958a44beae5984d6e5985b535b96616ccd6e5ac09b0d17b96616294542d4ee59858a42cb953b958a5150b240781b9c74ab96615150b53d2ae59850b2e478185c74ab96616294542d8b4ab96616290b2e45c71d2ae59858a5150b62d2ae59858a514c5161c74ab96615150b53d2ae59854531478155c74ab96617bd8a5158b4ab96616d54542d8b4ab9661789451e05471b96616294542c7814c0480) 0xd2ae56294542c8b1e00480 [] (bq 9 0x34ab949ae562977515134a629454990b53d2ae5629453f94f4ab958a514c553d2ae56290b2e54f4ab954542cae2418b4a9858a5150b53d298a5150b2408d1e00480))
noncomputable def U_30 : BT := (ns (bq 32 0x34ab9661514fe53d2ae5985453154f4ab966142cb92b98b4ab96615150b2b58b4ab96615150b2ad8b4ab96616294553d2ae59854542ca862d2ae59858a514a662d2ae59858a42ca262d2ae59854542ca162d2ae56294542d4f4ab954542cae26d8b4ab958a5150b53d2ae56290b2e49762b96616294542c9162d2b21b94d74ab95ef35d2ae57898a5154f4ab9629629134ab958a57d134abeae535d2ae5af8d74ab963135d2ae5788d74ab95b535d2b3b26d2b0f26de85f6d17d6c5f5917d2ae56294542c901e00480) 0xb96615dd4542cae1e00480 [] (bq 9 0x34ab96617894553d2ae59862944d2ae59855f44d2ae5af8d74ab968835d2b0f26de85f5917d2ae59854542cae1e00480))
noncomputable def U_31 : BT := (ns (bq 32 0x34ab96615dd453158b4ab96616294553b96616294542cc462d2a616294542cbe62d2ae59858a42cbc62d2b21b966144d2ae5985ef44d2ae5985e26294f4abeae535d2ae5afa6144d2ae59863144d2ae5985e244d2ae5985b544d2ae5af8d74ab968835d2b3b26d2b0f26d2afc26de85f6d17d645f4ab966135b966195d8a44d2ae5984d6e59858a5dd134a9858a4990b53d2ae59858a3f8b962b96616294542d4ee59858a42cb92e18b4ab96616290b2d98b4ab966135b96616294542caf1e00480) 0xd2ae59858a514c51e00480 [] (bq 9 0x34ab96618a58a53d2ae59858a57d4f4ab9661789134ab96616d5134ab96be35d2ae5a20d74ac3c9b6d17d66e59858a514c51e00480))
noncomputable def U_32 : BT := (ns (bq 32 0xd2ae5af94544d2a61629264594ee59858a5151042d8b4ab9661629454218b7a17d2ae59858a5150762d2ae59858a5150462d2ae59858a5150362d645f4ab9661629454058b4ab96618a58a53d2ae59858a57d4f4ab96616295753d2afab966144d2ae59863144d2ae5985dc44d2ae59bcd74ac789b7a17d2ae59858a514fe62d2ae5985e25154f4ab96be5150b3c18b4ab96616294539d8b4ab96617894537d8ae59858a5150b3798b4ab96615150b36d8b4ab96be5150b3658b4ab9688629134ab96be35b96615dd4542cd562d2ae59854542ccc62d2ae59858a514ca1e00480) 0xd2ae5a218a4590b1e00480 [] (bq 9 0x34a985b535d2a8826d2a7f26db45f5917d545f4a9858a35d2a61269858a5dd454990b1e00480))
noncomputable def U_33 : BT := (ns (bq 32 0x34ac3c9b4abe09b7a17d9c5f4a17beae5984d6e5985b535b96be26b96b626b968826cec5f0f17be05ee59858a5dd12e59858a5314553d2ae59858a5094f4ab96616293f53b96615dd454f54f4acec9b4ab9661629134a9858a5153853d2a61629454c54f4ab96616292f53d2a616295f44d2a61629454a94f4abeae5985134ab96616292853d2a618a58a44d2a616295f44d2abe984d74a9863135d2a61815454990b1e00480) 0xd2b3b985775150b1e00480 [] (bq 9 0xdb45f4ab966135b96616298244d2ae59857f44d2ae59857e44d645f4ab966135b96616297b44d2ae5ad9775150b1e00480))
noncomputable def U_34 : BT := (ns (bq 32 0xd2a7626d2a7526b967026b966e984d76d17d2ae526b9661974d74ab965c35b9661968d6e59865835ceee526ce05ee59865735d2ae5938d74ac3c9b4ab964d35d2ae5910d74ab964235b96618b0d6e59862b35b9661894d6e59862435d2a6181cd74a9860235d2a61804d6e5985e835b9661790d6e5985d835b9661754d6e5985a9629137a17d2ae5985875150b1e00480) 0xd2a7f9858a5150b1e00480 [] (bq 9 0x34ab889b5917d2ade26b96b526b96af26b969126d2a8d26b968226b96819858a5150b1e00480))
noncomputable def U_35 : BT := (ns (bq 32 0x34abe09b4abd09b4abcc9b7e17df05f7a17dd05f6e17db45f6b17da85f6517d885f6017d705f5b17d685f5917d5c5f5617d545f5217d345f4a17ce05f3617c345f0b17be05ef517ba6e526d2ae49858a5150b1e00480) 0xd2afc9858a5150b1e00480 [] (bq 9 0x34ac589b7a17db45f5917d2b0f26d2b0d26d2b0a26d2b0726d2b059858a5150b1e00480))
noncomputable def U_36 : BT := (ns (bq 32 0xd2ae5b70d77a17db45f5917d2ae5af8d74ab96b635b96bead4d74ab96b035d2ae5ab4d74ab96ab35d2b0f26de85f6d17d645f4ab968835d2ae5a0cd74ab967f35d2a889d8d74acee7235d2ae59bcd74ab966c35d2ae59a8d74ab966535d2ae5990d74acf49b7a17db45f5917d2b3b26d2b3826d2b2226deb219858a5150b1e00480) 0xd2ae5985935150b1e00480 [] (bq 9 0xd2ae5984d6e5986576d5134ab96616cd134ab96616b1134ab966135b96616d5a944d2ae5985a444d2ae5985a344d2ae5985a25150b1e00480))
noncomputable def U_37 : BT := (ns (bq 32 0xd2ae5a54d74ab969298512fab966195d134ab96618e9134ab96618d9134ac3c9b7a17d2ae59863144d2ae59862f44d2ae59862c44d2ae5984d6e5986318ad134ab9661815134a98631809134ab96617f9134ab96617f1134acec9b4ac3c9b7a17d2ae5985e244d2ae5985dc44d2ae5985d844d2ae5984d6e5985e2755134ab9661739134ab9661719134ab96be35d2ae5a20d74acec9b4ac3c9b7a17db6e5985b55150b1e00480) 0xd2ae5a5e615150b1e00480 [] (bq 9 0xd2b0f26de85f6d17d2ae5af8d74ab96bb35d2ae5ad8d74ab949ae5afab535d2ae5a76615150b1e00480))
noncomputable def U_38 : BT := (ns (bq 32 0x34ab966135b96616297757d4f4ab96616295753d2ae59858a5494f4ab96616294a53d2ae59858a5254f4ab96616294853dd45f64d289b4acec9b4abeae5af9134ab96beacd134abeae5a21134ac4f0f35d2b3b26d2b0fbe8d74ad189b4ad009b4acb89b4ac9c9b4ac4c9b7a17db45f5917d2afa26d2af826d2af726d285efabd6e535d2ae5b70d74ab96c535d2ae5b0a615150b1e00480) 0xd2ae59858a57d0b1e00480 [] (bq 9 0xd2ae59863a44d2ae59863144d2ae5985e244d2ae5985b544d2ae5af8d74ab968835d2b3b26d2b0f26deae59858a57d0b1e00480))
noncomputable def U_39 : BT := (ns (bq 32 0x34ab96618d9134ab96618c62953d2ae5986297894f4ab96618a5b553d674a26d2b26b968844d2ae5b2cd759b968835d2ae5a08d74ab967b98512e5a0a6195d134ab96618fd134ab96618b1134ab96be35d2ae5a20d74acec9b4ac3c9b7a17db45f5917d2ae59862944d2ae59862544d2ae59862344d2ae59861144d2ae59860f44d2a618a6016294f4ab96618b1134ab96618a512e59862c35b96618a58a5dd4f4ab96616296353d2afab966157d0b1e00480) 0xd2ae5afa618a50b1e00480 [] (bq 9 0x34ab96617895f5158b4ab9661629454d58b4a9858a515354998b4ab96616294547d8b4ab9661629454798b4ab9661629454418b4ab9661629454318b4ac9ae59863153d2afab96618a50b1e00480))
noncomputable def U_40 : BT := (ns (bq 32 0x34ac849b4ac789b4ac749b4ac709b4abf89b4abf6e59851321b966195d134ab966193d134ac86e5939134ab96617f1134ab96be35d2ae5a20d77a17d645f4ab96617bd134ab96617a1134ab9661799134ab966135b96617bde444de85f6d17d645f4ab9661789134ab9661771134ab9661761134ab9661755134ab9661751134ab96616e9134ab96616e58a53d2b21b966144d2ae5985d844c86e59858a5dd451e00480) 0xd6721b9661629451e00480 [] (bq 9 0xd2b21b96be44d2b21b968844d2b3bc84d74ac870f35d2b3426d2b2e26df85f7a17db721b9661629451e00480))
noncomputable def U_41 : BT := (ns (bq 32 0x34ab96618a5134ab96617bd8a42cb971d2ae5985ef6294562d2ae5a426144d2ae5985ef5150b2b9c74ab96617bd8a5158b4ab96616294542ca671d2ae59858a5150b289c74ab96617bd8a5158b4ab96b335d2ae5a40d74ab962935d2ae57bd8a5150b241c74ac86e59862953d2ae59863f44d2ae5986297bd4f4ab96618a5e26298b4ac86e5985134ab96617bd134ab96617898a57d8b4acbb2135d2b2e26d2b21beae544d2b21b96be9854f4ac86e59863153d2afab966144d2ae5986317bd4f7517db74a26d2b2126d2afab966144d2ae598631789451e00480) 0xd2ae5a42616290b2e40480 [] (bq 9 0xd2ae5985ef6294537dc74ab96909854542cdb71d2ae5985ef62945365c74ab96617bd8a514d771d2ae5985ef62945355c74ab9690985134ab96617bd8a514c571d2ae5985ef6294562d2ae5ace616290b2e40480))
noncomputable def U_42 : BT := (ns (bq 32 0xde85f5917d2ae5985ef44d2ae5985e644b96617bde444d2ae5985cb44d2ae5985c144d2ae5985ac44d2ae5985a644d2ae59859f44d2ae59859d44d2ae59859c6294f4ab96b335d2ae5a426144d2ae59862944d2ae5985ef44d2ae5985ac44b96b3984d6e5985ac629775158b4ab96909858a4bd8b4aace6135d2a618a4d74a9860735d2a617bd8a5152642dc74ab96b335d2ae5a426144d2ae59862944d2ae5985ef44d2ae5985e6629453f9c74ab96617bd8a514f571d2ae5985ef6294562d2ae5acd8a5150b3c00480) 0xd2b0f985ef6294542c0480 [] (bq 9 0xd2ae59862944d2ae59862644b96618a62444d2ae59860744d2a618a60144d2ae5985fd44d2ae5af8d74ab968835d2b3b985ef6294542c0480))
noncomputable def U_43 : BT := (ns (bq 32 0x364d289b4aceee535d2ae5afab344d2ae5afa9044d2ae5b60d74ab96b335d2ae5a428844d2b0cb94d74ab96d835d2ae5b20d74acf49b4acec9b4ac3c9b7a17db45f5917d2ae5accd74ab96b135b96b3abcd74ab969f35d2ae5a60d74ab969435d2ae5a4cd74ac3c9b4ab969035d2a90a366144b96b326b96b19865744d2ae59863f44d2ae5af8d74ab968835d2b0f986296294542c0480) 0xd2ae5985ef6d54542c0480 [] (bq 9 0x34ab96617f1ef53d2ae5accd74ab9690985134ab96618a5134ab96617bde253d9f4ab94d74ab96b335d2ae5a426144d2ae5986296d54542c0480))
noncomputable def U_44 : BT := (ns (bq 32 0xd2ae5985ef6d54f4ab96617bd8a6298b4ab96617bd8a5dd8b4ab96617bd8a5d98b4ab96617bd8a5a58b4ab96617bd8a5a18b4ab96617bd8a57d8b4ab96617bd8a5154571d2ae5985ef629454f5c74ab96617bd8a5152671d2ae5985ef6294546dc74ab96617bd8a5151671d2b2626d2b0fb94d74ab96909862953d2ae59863f44d2ae5986297bd8a62d2ae5accd74ab9690985134ab96618fd134ab96618a5134ab96617bd8a57d8b4abeae535d2ae5b08d74ab96beace6153d2ae5ace618c54f4abeae535d2ae5afa6144d2ae59863644d2ae5986318a54f4abeae535d2ae5afa617bd4542c0480) 0xd2ae5985ef7898a5140480 [] (bq 9 0x34ab96618fd134ab96618c5134ab96618a5134ab96617f1134ab96617bdef53d2ae5985ef7914f4ab96b335d2ae5a426144d2ae5986297898a5140480))
noncomputable def U_45 : BT := (ns (bq 32 0xd2ae59858a42cb962d2ae59854542cae62d2ae56294542c901e1c6e59858a5150b1e06e71d2a616294542c780edc6e59858a5150b1e014016034ac86e5ace6153d2b21b96618a54f7a17dd45f7217db45f6717d905f5917d2b4a26d2b3b26d2b3426d2b2626d2b2126d2b0f26d2afa26d2ae5b94d74ab96dd35d2ae5b20d74ab96be35d2ae5accd74ab969035d2ae5a20d74ab967235d2ae59866144d2ae5986577bd8a5140480) 0xd2ae59858a514c51e00580 [] (bq 4 0xd2ae5984d6e59858a5dd4553d2a61629454990b62d2ae59858a514fe1e00580))
noncomputable def U_46 : BT := (ns (bq 32 0x34ab96616294542c7803a074ab96616294542c78036074ab96616294542c78032074ab96616294542c7802e074ab96616294542c7802a074ab96616294542c78026074ab96616294542c78022074ab96616294542c7801e074ab96616294542c780000490d2ae59858a5150b1e00680d2ae5accd74ab9690985134ab96618a5134ab96617bd8a5150b71d2b21b966144d2ae5985ef44d2ae5985e26294562d2ae5986296294f4ab96616295f53d2afab94d74ab96be985134ab96618c5134ab9661789134ab96616d5134ab96be35d2ae5a20d74acec9b4ac3c9b7a17db45f5917d2ae59858a5150b1e00580) 0x34ab96616294542c7803c0490 [] (bq 15 0x34ab96616294542c7806a074ab96616294542c78066074ab96616294542c78062074ab96616294542c7805e074ab96617bd8a5150b72d2ae59858a57d534ab9661789174ab96616d5174ab966164d174ab9661629174ab96615dd4542c78052074ab96616294542c7804e074ab96616294542c7804a074ab96616294542c78046074ab96616294542c780400490))
noncomputable def U_47 : BT := (ns (ns (bq 32 0x34ab96616294542c780a2074ab96617bd8a5150b72d2ae59858a57d534ab9661789174ab96616d5174ab966168d174ab96b336d2ae59858a5150b1e02781d2ae59858a5150b1e02681d2ae59858a5150b1e02481d2ae5985ef6294542dcb4ab96617bd174ab96617898a5158f4ab96616295f54d2ae59858a529534ab9661789174ab96616d5174ab9661691174ac1c9f4ab96616294542c7808e074ab96616294542c7808a074ab96617bd8a5150b72d2ae59858a57d534ab9661789174ab96616d5174ab9661689174ac149f4ab96616294542c78086074ab96616294542c78082074ab96616294542c7807e074ab96616294542c7807a074ab96616294542c780700490) 0x34ab96616294542c780a40490 [] (bq 32 0x34ab9661789174ab96616d5174ab96ab36d2b0f27d94634ab96616294542c7872d2ae59858a5150b1b84b81d2ae59858a5150b1e04a81d2ae59858a5150b1e04981d2ae59858a5150b1e04781d2ae59858a5150b1e04381d2ae59858a5150b63d2ae59858a42cc51e03f81d2ae59858a5150b1e03d81d2ae59858a5150b1e03c81d2ae5985ef6294542dcb4ac86e59858a5158f4ab96616295f54d2afab966145d2ae5985e245d2ae5985b545de8634ab96616294542c780ee074ab96616294542c7872b96616294542c780ec3a81d2ae59858a5150b1e03881d2ae59858a5150b1e03681d2ae59858a5150b1e03581d2ae59858a5150b1e1cb4ab9661629451e03b0c2074ab96616294542d8f4ab9661629452b8780b00490)) 0x34ab96616295f42c7812c0490 [] (ns (bq 32 0xd2ae5ac0db4ac349f4ab96616294542c781ba074ab9661789174ab96616294542c781b6074ab96616294542c781b2074ab96616294542c781ae074ab96616294542c7819e074ab96616294542c7819a074ab96616294542c78186074ab96616294542cb972d2ae59858a5150b1e05c81d2ae59858a5150b315cb4ab96616294542c78162074ab96616294542d8f4ab96615150b31478156074ab96617bd174ab96616d58a5150b72d2ae59858a57d534ab9661789174ab96616d5174ab96ab36d2ae59858a5150b1e1cb4ab96616294542c6e152074ab96616294542c7814e074ab96616294542c78142074ab96616294542c9072d2ae59858a5150b1e04d81d2ae5985ef45d2ae5985b56294542dcb4ab96616e58a5158f4ab966183d8a42c7812c0490) 0x34ab96616cd4542c781b80490 [] (bq 6 0xd2ae5985ef6294542dcb4ab96617a18a5158f4ab96618958a54d2ae59858a57d534ab9661789174ab96616d54542c781b80490)))
noncomputable def U_48 : BT := (ns (ns (bq 32 0xd2ae59858a5150b291cb4ab96616294542ca272d2ae59858a5150b285cb4ab96616294542c9b72d2ae59858a5150b265cb4ab96616294542c9772d2ae59858a5150b259cb4ab96616294542c9472d2ae59858a5150b245cb4ab96616295f54d2ae5985e245d2ae5985b545d2b0f27d2ae59858a5150b241cb4ab96616294542c8f72d2ae59858a5150b239cb4ab96616294542c8d72d2ae59858a5150b22dcb4ab96616294542c8a72d2ae59858a5150b1f9cb4ab96616295f54d2ae5985e245d2ae5985b545d2ae59858a5150b1e07881dd74ab96616294542dcb4ab96616294542c781d6077ad2ae59858a5150b72d2ae59858a5150b1e07481d2ae59858a5150b1e07381d2ae59858a5150b1e07281d9f4ab94db4ab96b39858a5150b1b80490) 0x34ab96616294542ca61e00490 [] (bq 32 0xd2ae59858a5150b319cb4ab96616295f54d2ae5985e245d2ae5985b545d2ae59858a5150b315cb4ab96616294542cc472d2ae59858a5150b30dcb4ab96616294542cbf72d2ae59858a5150b2f9cb4ab96616294542cbc72d2ae59858a5150b2e9cb4ab96616295f54d2ae5985e245d2ae5985b545d2ae59858a5150b2e5cb4ab96616294542cb872d2ae59858a57d534ab96616294542cb672d2ae59858a5150b2d5cb4ab96616294542cb272d2ae59858a5150b2bdcb4ab96617bd174ab96617898a5158f4ab96616295f54d2ae5985e245d2ae5985b545d2ae59858a5150b2b9cb4ab96616294542cad72d2ae5985b545d2ae59858a5150b2adcb4ab9661789174ab96616294542ca81e00490)) 0x34ab96616294542cc71e00490 [] (ns (bq 32 0x34ab96616294542cd872d2ae59858a57d534ab96616294854d2ae5985e245d2ae5985b545d2ae5990db4ac849f6a18d2ae59858a5150b35dcb4ab96616294542cd672d2ae59858a5150c63d2ae5a226145d2ae59863145d2ae598629629534ab96616295f54d2ae5985e245d2ae5985b545d2ae59858a45d2ae598577515534ab96616293d54d2ae59858a4990b355cb4ab96616294542cd472d2ae59858a5150b34dcb4ab96616294542cd272d2ae59858a5150b345cb4ab96616294542cd072d2ae59858a5150b33dcb4ab96616294542ccd72d2ae59858a5150b331cb4ab96616294542ccb72d2ae59858a5150b329cb4ab96616294542cc91e00490) 0x34ab96616294542cd91e00490 [] (bq 6 0x34ab96616295f54d2ae59858a5150b369cb4ab96616295f54d2ae59858a549534ab9661789174ab96616d54542cd91e00490)))
noncomputable def U_49 : BT := (ns (ns (bq 32 0x34ab96616294542cf172d2ae5985ef45d2ae5985e26294563d2ae59858a57d534ab96616294954d2ae5985e245d2ae5985c645d2ae5985b545d2ae5accdb4ac589f6218d2ae59858a5150b63d2ae59858a514fe3c1cb4ab96616294542cef72d2ae59858a5150b3b9cb4ab96616d5174ab96616294542ced72d2ae5985b545d2ae59858a5150b3b1cb4ab96616294542ceb72d2ae5985b545d2ae59858a5150b3a9cb4ab96616294542ce772d2ae59858a5150b385cb4ab96616294542ce072d2ae59858a57d534ab9661789174ab96616d5174ab9661629174ab96615dd4542cdf72d2ae59858a5150b379cb4ab96909854542cdb1e00490) 0x34ab96616294542cf21e00490 [] (bq 32 0xd2ae59858a57d534ab9661789174ab96616d5174ab96616294542d0b72d2ae59858a5150b421cb4ab96616294542d0772d934ab96616294563d2ae59858a5150b411cb4ab96616294542d0372d2ae59858a5150b405cb4ac86e59858a5158f4ab96616295f54d2ae59858a55d534ab9661789174ab9661771174ab96616d5174ab966f36d2b1e27d2ae59858a5150b3f9cb4ab96616294542cfd72d2ae59858a5150b3e5cb4ab96616294542cf872d2ae59858a5150b3ddcb4ab9661789174ab96616294542cf672d2ae59858a57d534ab9661789174ab9661739174ab96616d5174ab96616294542cf572d2ae59858a5150b3d1cb4ab96616294542cf31e00490)) 0x34ab9661629454310b1e00490 [] (ns (bq 32 0x34ab967f36d2b2127d54634ab9661629454998f4ab9661629454958f4ab9661629454918f4ab9661629454898f4ab9661629454858f4ab96616294547d8f4ab9661629454798f4ab9661789174ab9661629454718f4ab96616294546d8f4ab9661629454698f4ab9661629454658f4ab96616295f54d2ae59858a5151863d2ae59858a5151763d2ae5a226145d2ae59863145d2ae598629629534ab96616295f54d2ae5985e245d2ae5985b545d2ae5af8db4ab968836d34634ab96616294554d2ae59858a4f5534ab9661629264598f4ab9661629454558f4ab9661629454410b1e00490) 0x34ab96616d5454990b1e00490 [] (bq 6 0x34ab9661629454a18f59d289f4ac9ae59858a54d2ae59858a57d534ab9661815174ab9661789454990b1e00490)))
noncomputable def U_50 : BT := (ns (ns (bq 32 0xd2ae59858a55d534ab96616295654d2ae59858a549534ab96616294c54d2ae59858a529534ab96616294954d2ae59858a521534ab9661789174ab96616d5174ab9661629455158f4ab96616294550d8f75d2ae59858a54d2ae59858a5154263d2ae59858a5154163d934ab9661629534ab9661629454fd8f59d289f4ac9ae59858a54d2ae59858a57d534ab9661789174ab96616d5174ab968336d2ae59858a5153d63d2b3bb9661629534ab9661629454e18f4ab9661629454d58f4ab9661629454cd8f4ab9661629454c58f4ab96909858a54d2ae59858a5152f63d2ae59858a57d534ab9661629454a90b1e00490) 0x34ab96616295d5150b1e00490 [] (bq 32 0x359d2ae5985174ab96616297b54d2afab966145d2ae5985e245d2ae5985b545d2ae5ad8db4abe09f7a18d2ae59858a5dd534ab96616297654d2ae59858a5c9534ab96616297154d2ae59858a5c1534ab96616296f54d2ae59858a5ad534ab96616296a54d2ae5985e245d2ae5985b545d2ae5ab4db4ac849f4ac3c9f4abe89f4ab949f4ab76616296954d2ae59858a5a1534ab96616296754d2ae59858a599534ab96616296354d2ae59858a589534ab9661789174ab96616d5174ab96616295f5150b1e00490)) 0x34ab96616297e5150b1e00490 [] (ns (bq 32 0x34ab96617a1174ab9661799174ab9661791174ab9661789174ab9661771174ab9661761174ab9661755174ab9661751174ab9661739174ab966172d174ab9661719174ab9661705174ab96616e9174ab96616e5174ab96616d5174ab96616cd174ab96616b1174ab96616a5174ab9661699174ab9661691174ab966168d174ab9661689174ab9661685174ab966167d174ab9661675174ab9661671174ab966164d174ab96616298a54d2ae59858a61d534ab96616298254d2ae59858a5fd5364d2ae59857e5150b1e00490) 0x34ab96617bd8a5150b1e00490 [] (bq 6 0x34ab9661809174ab9661805174ab9661801174ab96617f9174ab96617f5174ab96617f18a5150b1e00490)))
noncomputable def U_51 : BT := (ns (ns (bq 32 0xd2b3bb94db4ab966195d174ab9661949174ab966193d174ab9661939174ab9661935174ab9661929174ab9661925174ab96619211764d289f4aceee536d70634ab9661919174ab9661915174ab9661911174ab966190d174ab9661909174ab96618fd174ab96618e9174ab96618d9174ab96618c5174ab96618bd174ab96618b1174ab96618ad174ab96618a5174ab9661899174ab9661895174ab9661891174ab966188d174ab9661845174ab966183d174ab966181d8a5150b1e00490) 0x364d2ae595d8a5150b1e00490 [] (bq 32 0x34ab969436d2ae5a4cdb4ab969236d2ae5a44db4ab969036d2ae5a3cdb4ab968d36d2ae5a30db4ab968836d2ae5a0cdb4ab968236d2ae5a04db4ab967f36d2ae59ecdb4ab967636d2ae59d4db4ab967236d2ae59c0db4ab966f36d2ae59b8db4ab966c36d2ae59a8db4ab966736d2ae5994db4ab966436d2ae5988db4ab9661985174ab9661975174ab9661971174ab966196d174ab9661969174ab96619618a5150b1e00490)) 0x34ab96959858a5150b1e00490 [] (ns (bq 32 0x34ab96e236d2ae5b84db4ab96e036d2ae5b78db7ad289f4ab96dd36d2ae5b70db4ab96d836d2ae5b30db4ab96cb36d2ae5b24db4ab96c836d2ae5b14db4ab96c236d2ae5af8db4ab96bb36d2ae5ad8db4ab96b536d2ae5accdb4ab96b136d2ae5ac0db4ab96af36d2ae5ab4db4ab96ab36d2ae5a7cdb4ab969d36d2ae5a70db4ab969b36d2ae5a68db4ab969836d2ae5a5cdb4ab96969858a5150b1e00490) 0x34ab96e49858a5150b1e00490 [] (bq 6 0xd2af127d2aed27d2ae927d2ae727d2ae5b94db75d2ae49858a5150b1e00490)))
noncomputable def U_52 : BT := (ns (ns (bq 32 0x34ac989f4ac949f4ac909f4ac8c9f4ac889f4ac849f4ac789f4ac749f4ac709f4ac649f4ac589f4ac4c9f4ac3c9f4ac349f4ac309f4ac2c9f4ac289f4ac1c9f4ac149f4ac109f4ac0c9f4ac049f4ac009f4abfc9f4abf89f4abf49f4abf09f4abe89f4abe09f4abdc9f4abd49f4abd2e59858a5150b1e00490) 0x34ac9ee59858a5150b1e00490 [] (bq 32 0x36418d88636118d80635d18d70635b18d68635918d5c635618d54635418d48634f18d34634ad289f4ad209f4ad189f4ad0c9f4ad089f4ad049f4ad009f4acf89f4acf49f4acec9f4ace09f4acdc9f4acd89f4acd09f4acb89f4aca2e59858a5150b1e00490)) 0x365d2ae59858a5150b1e00490 [] (ns (bq 32 0xdeb6d27deb6727de8636dd909f7a18d9c6364d649f8018dfc637e18df4637c18dec637a18de4637818ddc637618dd4637418dcc637218dc0636f18db8636d18dac636a18da4636818d9c6366d2ae59858a5150b1e00490) 0x37ad2afa9858a5150b1e00490 [] (bq 6 0xd2b3bb967245deb4a27d2b3bc84db7ad289f4ac989f4ac870f9858a5150b1e00490)))
noncomputable def U_53 : BT := (ns (ns (bq 32 0x34ac989f4ac849f4ac4c9f4ac3c9f4abe89f4ab96e536d2ae5b74db4ab96c236d2ae5af8db4ab96b336d2ae5a40db4ab968836d2ae59c8db4ab9661985174ab966195d174ab9661919174ab96618d9174ab96618c5174ab96618a5174ab96617f1174ab96617bd174ab9661789174ab96616d5b554d2ae5985b56a55364d289f4aceee5af91764d289f4aceee536d2ae5afab345d934a27d2b3bb94db4ab96b3a218a5150b1e00490) 0x34aceee5985b55150b1e00490 [] (bq 32 0xd2b3b27d2b2e27d2b2627d2b2127d2b0f27d2afa27d2ae5b94db4ab96dd36d2ae5b14db4ab96be36d2ae5accdb4ab969036d2ae5a20db4ab967236d2ae59866145d2ae59865745d2ae59864645d2ae59863a45d2ae59863145d2ae59862945d2ae5985fc45d2ae5985ef45d2ae5985e2789534ab9661789d554de8637718dd4636d18d9c636418d64634ad2ae5985b55150b1e00490)) 0x34ad2ae5985e25150b1e00490 [] (ns (bq 32 0xd2ae5af8db4ab96b336d2ae5a40db4ab968c36d2ae5a20db4ab967236d2ae59866145d2ae59865745d2ae59864645d2ae59863f45d2ae59863a45d2ae59863145d2ae59862945d2ae5985ef45d2ae5985e245d2ae5985b545d2ae59858a629534ab96616297754d2ae59858a5a5534ab96616295f57d8f4ab96616295f5598f4abeae5afa6154d2ae5a7661919534abeae59863154d2ae5985fc7bd537a18de4637518db4636718d906359d2ae5985e25150b1e00490) 0x34ab96dd9858a57d0b1e00490 [] (bq 6 0x34aca09f4ac989f4ac849f4ac3c9f4abe89f4ab96e59858a57d0b1e00490)))
noncomputable def U_54 : BT := (ns (ns (bq 32 0xd2ae5985ef6294542c9081d2b21b9672985534ab966193e4654db74a27d2b21b96617bd536dd289f4ac86e5985e26298f4ab96617618a5dd8f4ab96616e98a5a58f4ac86e5985174ab96617bd174ab96617898a57d4572d2ae59858a51535499cb59d289f4ac9ae5a226154d2ae5a0a6195d534ab967b9864654d674a27d2b26b96618c55359d289f4ac9ae536d2ae5a42618a58a63d2ae59862c6297763d2ae5986116296963de8637518db8636d18d9c636418d64634ad2ae59858a57d0b1e00490) 0x34ab96b39858a5150b2400490 [] (bq 32 0xd2ae5985ac6297763d2ae5985ef6297663d2ae5985ef6296963d2ae5985ef6296863d2ae5985ef6295f63d2ae5985ef62945515cb4ab96617bd8a5153d72d2ae59860745d2ae5985ef62945499cb4ab96617bd8a5151b72d2ae5985ef62945459cb4ab96617bd8a5150b42e074ab96617bd174ab96617998a5150b3fa074ab96617bd174ab966172d8a5150b3d6074ab96617bd174ab96617058a5150b3c2074ab96617bd174ab96616718a5150b37e074ab96617bd174ab96616998a5150b366074ab96617bd174ab96616758a5150b35e074ab96617bd174ab966167d8a5150b356074ab96617bd8a5150b316074ab96b3985174ab96618a5174ab96617bd8a5150b2e6074ab96617bd8a5150b2ba074ab96617bd8a5150b2980490)) 0x34ab96617bd8a5dd4542c0490 [] (ns (bq 32 0xd90635918d2b4a27d2b3b27d2b3427d2b2627d2b2127d2b0f27d2afa27d2ae5b94db4ab96dd36d2ae5b20db4ab96be36d2ae5accdb4ab969036d2ae5a20db4ab967236d2ae59866145d2ae59865745d2ae59864645d2ae59863f45d2ae59863145d2ae59862945d2ae5985fc45d2ae5985ef7bd534ab96617bde454d2ae5985ef7895367d2ae536d2ae5ace6145d2ae59862945d2ae5985ef6d5534ab96617bd8a6294542c0490) 0x367d2ae5985ef6294542c0490 [] (bq 6 0xd2ae5a7e61919534ac3ee59862954de8637518dc8636dd2ae5985ef6294542c0490)))
noncomputable def U_55 : BT := (bq 32 0x34ab96617bd174ab9661789174ab96616d5174ab96616298a54d2ae59858a5dd534ab96616296954d2ae59858a57d534ab9661629455158f4ab9661629454f58f4ab9661629454998f4ab9661629454598f4ab96616294542d0b72d2ae59858a5150b3f9cb4ab96616294542cf572d2ae59858a5150b3c1cb4ab96616294542cdf72d2ae59858a5150b365cb4ab96616294542cd772d2ae59858a5150b355cb4ab96616294542cc572d2ae59858a5150b2e5cb4ab96616294542cae72d2ae59858a5150b241cb4ab96616294542c781e2074ab96616294542c781ba074ab96616294542c78152074ab96616294542c7812e074ab96616294542c780ee074ab96616294542c7809e074ab96616294542c7808e074ab96616294542c78086074ab96616294542c780500590)
noncomputable def U_56 : BT := (bq 23 0xde8637518db4636718d90635918d2b4a27d2b3b27d2b2627d2b2127d2b0f27d2afa27d2ae5b94db4ab96dd36d2ae5af8db4ab96b336d2ae5a40db4ab968836d2ae59c8db4ab9661985174ab966195d174ab9661919174ab96618c58a5150b1e00590)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0x34ab96617895f1340270 [] (ns U_1 0x34ab96616b93f42c0270 [] U_2)) 0x34ab8e617bd8a57c0270 [] (ns (ns U_3 0x34a985e6629450ec0370 [] U_4) 0x2e5985d8628b91e00370 [] (ns U_5 0x2e59862b5150b1e00370 [] U_6))) 0x2e5a0a616290b1e00370 [] (ns (ns U_7 0x332985ef629451e00370 [] (ns U_8 0x2e5986257a18a1e00370 [] U_9)) 0x34ab96618fdef2b80370 [] (ns (ns U_10 0x34ab96be67d4542c0370 [] U_11) 0x34ac3e888a58a42c0370 [] (ns U_12 0x34ab964e7bd8a5140370 [] U_13)))) 0x37ab96be7bd8a5140370 [] (ns (ns (ns U_14 0x34ab96617bd8a55c0370 [] (ns U_15 0x34a9858a4e10b1e00470 [] U_16)) 0xd2ae5985ef6295f0840380 [] (ns (ns U_17 0xd2ae59854542c781900380 [] U_18) 0xd2ae5985e2515041e00380 [] (ns U_19 0xdaae59858a5150b1e00380 [] U_20))) 0xd2ae5985c55150b1e00380 [] (ns (ns U_21 0xd2ae5ab58a57d0b1e00380 [] (ns U_22 0xd2ae5985e2515351e00380 [] U_23)) 0xd2ae5986577895f1e00380 [] (ns (ns U_24 0xdeae5985ac6294542c0380 [] U_25) 0xd2ae5985ef7194542c0380 [] (ns U_26 0xd2b21b96617f1ef5140380 [] U_27))))) 0xd2ae5acd8a5150b09c0480 [] (ns (ns (ns (ns U_28 0xd2ae59854542c781400480 [] (ns U_29 0xb96576294542c901e00480 [] U_30)) 0xd2ae5985ef514ae1e00480 [] (ns (ns U_31 0xd2ae59858a514c61e00480 [] U_32) 0xd2a61789454990b1e00480 [] (ns U_33 0xb9661629875150b1e00480 [] U_34))) 0xdb6e29858a5150b1e00480 [] (ns (ns U_35 0xd2b1e9858a5150b1e00480 [] (ns U_36 0xd66e5985b55150b1e00480 [] U_37)) 0xd2b3bafa615150b1e00480 [] (ns (ns U_38 0xd2ae5afa6157d0b1e00480 [] U_39) 0xb96617618a5dd451e00480 [] (ns U_40 0xd2b21b96616d5451e00480 [] U_41)))) 0xd2ae5a42616294539c0480 [] (ns (ns (ns U_42 0xdeae5986296294542c0480 [] (ns U_43 0xd2ae5986317bd4542c0480 [] U_44)) 0xd2ae5986467bd8a5140480 [] (ns (ns U_45 0xb966195d8a5150b1e00580 [] U_46) 0x34ab96615150b1e03b0700490 [] (ns U_47 0x34ab96618a58a5150b1b80490 [] U_48))) 0x34ab96616294542cdb1e00490 [] (ns (ns (ns U_49 0x34abeae59858a4a10b1e00490 [] U_50) 0x34ab96618158a5150b1e00490 [] (ns U_51 0x34abcee59858a5150b1e00490 [] U_52)) 0x364d2ae59c98a5150b1e00490 [] (ns (ns U_53 0x34aceee59858a57d0b1e00490 [] U_54) 0x34ac3ee5ace616294542c0490 [] (ns U_55 0x34ab96618a58a5150b1e00590 [] U_56))))))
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
theorem c_55 : U_55.allB P_ = true := by decide +kernel
theorem c_56 : U_56.allB P_ = true := by decide +kernel
theorem s_0 : P_ (up (sk 0x34ab96617895f1340270)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x34ab96616b93f42c0270)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x34ab8e617bd8a57c0270)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x34a985e6629450ec0370)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x2e5985d8628b91e00370)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x2e59862b5150b1e00370)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x2e5a0a616290b1e00370)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0x332985ef629451e00370)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0x2e5986257a18a1e00370)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0x34ab96618fdef2b80370)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0x34ab96be67d4542c0370)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0x34ac3e888a58a42c0370)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0x34ab964e7bd8a5140370)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0x37ab96be7bd8a5140370)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0x34ab96617bd8a55c0370)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0x34a9858a4e10b1e00470)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0xd2ae5985ef6295f0840380)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0xd2ae59854542c781900380)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0xd2ae5985e2515041e00380)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xdaae59858a5150b1e00380)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xd2ae5985c55150b1e00380)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0xd2ae5ab58a57d0b1e00380)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0xd2ae5985e2515351e00380)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0xd2ae5986577895f1e00380)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0xdeae5985ac6294542c0380)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0xd2ae5985ef7194542c0380)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0xd2b21b96617f1ef5140380)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0xd2ae5acd8a5150b09c0480)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0xd2ae59854542c781400480)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0xb96576294542c901e00480)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0xd2ae5985ef514ae1e00480)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0xd2ae59858a514c61e00480)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0xd2a61789454990b1e00480)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0xb9661629875150b1e00480)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0xdb6e29858a5150b1e00480)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0xd2b1e9858a5150b1e00480)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0xd66e5985b55150b1e00480)) [] = true := by decide +kernel
theorem s_37 : P_ (up (sk 0xd2b3bafa615150b1e00480)) [] = true := by decide +kernel
theorem s_38 : P_ (up (sk 0xd2ae5afa6157d0b1e00480)) [] = true := by decide +kernel
theorem s_39 : P_ (up (sk 0xb96617618a5dd451e00480)) [] = true := by decide +kernel
theorem s_40 : P_ (up (sk 0xd2b21b96616d5451e00480)) [] = true := by decide +kernel
theorem s_41 : P_ (up (sk 0xd2ae5a42616294539c0480)) [] = true := by decide +kernel
theorem s_42 : P_ (up (sk 0xdeae5986296294542c0480)) [] = true := by decide +kernel
theorem s_43 : P_ (up (sk 0xd2ae5986317bd4542c0480)) [] = true := by decide +kernel
theorem s_44 : P_ (up (sk 0xd2ae5986467bd8a5140480)) [] = true := by decide +kernel
theorem s_45 : P_ (up (sk 0xb966195d8a5150b1e00580)) [] = true := by decide +kernel
theorem s_46 : P_ (up (sk 0x34ab96615150b1e03b0700490)) [] = true := by decide +kernel
theorem s_47 : P_ (up (sk 0x34ab96618a58a5150b1b80490)) [] = true := by decide +kernel
theorem s_48 : P_ (up (sk 0x34ab96616294542cdb1e00490)) [] = true := by decide +kernel
theorem s_49 : P_ (up (sk 0x34abeae59858a4a10b1e00490)) [] = true := by decide +kernel
theorem s_50 : P_ (up (sk 0x34ab96618158a5150b1e00490)) [] = true := by decide +kernel
theorem s_51 : P_ (up (sk 0x34abcee59858a5150b1e00490)) [] = true := by decide +kernel
theorem s_52 : P_ (up (sk 0x364d2ae59c98a5150b1e00490)) [] = true := by decide +kernel
theorem s_53 : P_ (up (sk 0x34aceee59858a57d0b1e00490)) [] = true := by decide +kernel
theorem s_54 : P_ (up (sk 0x34ac3ee5ace616294542c0490)) [] = true := by decide +kernel
theorem s_55 : P_ (up (sk 0x34ab96618a58a5150b1e00590)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 (allB_nd c_1 s_1 c_2)) s_2 (allB_nd (allB_nd c_3 s_3 c_4) s_4 (allB_nd c_5 s_5 c_6))) s_6 (allB_nd (allB_nd c_7 s_7 (allB_nd c_8 s_8 c_9)) s_9 (allB_nd (allB_nd c_10 s_10 c_11) s_11 (allB_nd c_12 s_12 c_13)))) s_13 (allB_nd (allB_nd (allB_nd c_14 s_14 (allB_nd c_15 s_15 c_16)) s_16 (allB_nd (allB_nd c_17 s_17 c_18) s_18 (allB_nd c_19 s_19 c_20))) s_20 (allB_nd (allB_nd c_21 s_21 (allB_nd c_22 s_22 c_23)) s_23 (allB_nd (allB_nd c_24 s_24 c_25) s_25 (allB_nd c_26 s_26 c_27))))) s_27 (allB_nd (allB_nd (allB_nd (allB_nd c_28 s_28 (allB_nd c_29 s_29 c_30)) s_30 (allB_nd (allB_nd c_31 s_31 c_32) s_32 (allB_nd c_33 s_33 c_34))) s_34 (allB_nd (allB_nd c_35 s_35 (allB_nd c_36 s_36 c_37)) s_37 (allB_nd (allB_nd c_38 s_38 c_39) s_39 (allB_nd c_40 s_40 c_41)))) s_41 (allB_nd (allB_nd (allB_nd c_42 s_42 (allB_nd c_43 s_43 c_44)) s_44 (allB_nd (allB_nd c_45 s_45 c_46) s_46 (allB_nd c_47 s_47 c_48))) s_48 (allB_nd (allB_nd (allB_nd c_49 s_49 c_50) s_50 (allB_nd c_51 s_51 c_52)) s_52 (allB_nd (allB_nd c_53 s_53 c_54) s_54 (allB_nd c_55 s_55 c_56))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778473012379516928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778473012379516928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_108628__k10_aux

theorem PEqualNP.Outside.V_meta_108628__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778473012379516928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841704256227778473012379516928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108628__k10_aux.upper, PEqualNP.Outside.V_meta_108628__k10_aux.lower⟩
