import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103840__k10_aux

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

noncomputable def L_ : List ℕ := [28,29,43,44,49,51,55,56,62,70,71,78,80,81,84,86,90,92,93,95,96,97,99,100,101,102,104,106,113,115,119,120]
noncomputable def M_ : ℕ := 4294967295
noncomputable def Y_ : ℕ := 4283277576
noncomputable def XS_ : List ℕ := [1902912630,1783205732,1133432651,2349795727,4027576819,4293919228,4294966784]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000,0x2000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000),(0x100000000000000030000000000000007000000000000000700000000000000170000000000000037000000000000007700000000000000f700000000000000f600000000000002f500000000000006f20000000000000efc0000000000001ee10000000000001edb0000000000005eae0000000000005e450000000000005f930000000000025c3e0000000000025b6500000000000255d200000000001248bc000000000032726000000000003207d80000000000b2eca90000000000b33a4a0000000000b0978c0000000000b7cc000000000000b97b180000000000a4152900000000009ec94a0000000000eb718c00000000,0xffffffff),(0x20,0x7c0),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,4283277576),(1,4283277576),(2,4283277576),(4,4283277576),(5,4283277576),(6,4283277576),(7,4283277576),(9,4283277576),(10,4283277576),(11,4283277576),(12,4283277576),(14,4283277576),(17,4283277576),(20,4283277576),(21,4283277576),(23,4283277576)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffffffffefffffffcfffffffbfffffff7fffffff3fffffff0ffffffefffffffcfffffff8fffffff8cffffff89ffffff83ffffff7fffffff76ffffff6fffffff64ffffff60ffffff4bffffff48ffffff43ffffff40ffffff0bffffff09ffffff08ffffff04ffffff00fffffeb4fffffe9bfffffe76fffffe74fffffe72fffffe70fffffe64fffffe42fffffe0cfffffe08fffffe06fffffe03fffffe01fffffe00fffff9fffffff800fffff5fffffff400fffff1fffffff1fcfffff1f3fffff000ffffcfffffff8fffffff2dffffff2c00ffff09ffffff09fcffff098fffff0800ffff01fffffeeffffffeee00fffecffffffecffcfffecf4bfffece00fffec1fffffe09fffffdaffefffdae00fffc25fefffc25fcfffc2476fffc2400fffc21fefffc21fcfffc2000fffc05fefffc01fefffc01fcfff98ffcfff98f64fff98e00fff981fcfff909fcfff901fcfff88ffcfff881fcfff805fcfff801fcfff671fffff67000fff3fff9fff3dbfdfff1f6f4fff131fcfff111fcfff101fcfff0f7fcfff0f1fcfff071fcfff031fcfff021fcfff00ffcfff001fffff001fcfff001f8fff001f0fff001ecfff001ccfff0018cfff00188fff0017cfff0016cfff00164fff00148fff00108fff00098fff00074fff0000cfff00000ffefefffffefee00ffe001fcff8fffffff8fff8fff8fff4bff8ffe00ff8ff1ffff8001fcff80018cff6fafffff6fae00ff6daffeff6dae00ff6c25feff6001fcfe9ffbfbfe9ff1fbfe79bff4fe7131f4fe7001f4fe4ffffffe4fff8ffe4ff1fffe498ffcfe4001fcfd7d34f6fd7c24f6fd6ffdfffd6f2dfffd6f2d8ffd6f2c76fd6f2c00fd6f09fffd6d2dfefd6d24f6fd6c25fefd6c258cfd6c2476fd6c2400fd6001fcfc7ff1f7fc7ff000fc1ff1f3fc0ff9fffc0ff9f3fc0ff98ffc0ff800fc0ff1fffc0ff1f7fc0ff1f3fc0ff18ffc0ff18efc0ff18cfc0ff000fc0f29fffc0f298ffc0f09fffc0f098ffc0001fcfc00018cfbcffffffbcfff4bfbcffe00fbcff1fffbc001fcfb6ffff7fb6daff6fb6c25f6fa4ffff7fa4ffff3fa4fff64fa4ffe00fa4ff1f7fa4ff1f3fa4ff164fa4ff000fa4daff6fa49bff4fa498ff4fa498ff0fa498f64fa498e00fa4001f4f84ff1f7f80ff9f7f80ff1f7f7f6f6fbf5fe74fff5bff1fbf49ff1fbf40ff1fbf3fff7f3f3effffff38ffffbf38ffff3f38fff7bf38fff6bf38fff4bf38ffe00f38ff1fbf38ff1f3f38ff17af38ff168f38ff14bf38ff148f38ff000f38ecffbf38ecf4bf38ece00f38001f8f3800148f3800000f20ffff3f20ff1f3f18ff1fbf16ff5f7f16ff5f3f16ff476f16ff400f16ff1f7f16f25f7f16da5f6f16c25f6f16c25f0f16c2476f16c2400f16001f4f10ff5f3f10ff400f10ff1f3f04ff5f7f04ff1f7f00ffff3f00ff9fbf00ff1fff00ff1fbf00ff1f7f00ff1f3f00ff1f2f00ff1f0f00ff1e3f00ff1c3f00ff183f00ff181f00ff180f00ff173f00ff172f00ff163f00ff160f00ff143f00ff140f00ff103f00ff100f00ff0b0f00ff093f00ff072f00ff070f00ff060f00ff042f00ff006f00ff003f00ff002f00ff000f00fe1f3f00fa1f3f00f21f3f00f01f3f00ec1f3f00da1f2f00c21f2f009b1f0f00981f0f003f1f1f001f0f0f00001f0f0000000efcfcfefefcfcf4befc001ecefc00148eedbdfedee599fe4ee4f8fefee4f8f8fee4f8f64ee4f8e00ee4f09efee4f098fee4d8feeee4d8f8eee4c05eeee498fecee498fe4ee498f8cee498f64ee498e00ee49818cee4001ecee40018cec4f0defec4f0d8fec0f89efec0f898fea4f8fe7ea498fe4e00f81e3d7beffdbcf9fdfcbcf9fdf4bcf8fcfcfcf8fcf8fcf8fcf4bcf8fce00cf8f09cfcf8f0948cf8ecfcfcf8ecf4bcf8c05cecf8001cccf80018ccf800148ce0f8fcfce0f8f8fce0001cccd0f0dcfcd0f0d8fcc0fc9cfcc0fc98fc38fcfcbc38fcf4bc00fc1c3bff13ebcbff000bcbef3fbbdbef001bcbdf770bfbc7ffeb7bc7f39bfbc7131ffbc7130b4bc713000bc7000b4bc0f39bfb00ff0b3b003f1b1b00130b0ac4f09af9ff67e9f9ff0009c9fb7fb9b9dbf799f9c0f799f95bffe9b95b671ff95b6709b95b6700095b0009894b2709994303090900ff0939007f193900670938fff0f8f8ff3df8d8ff0018c8ef3db8d8e9fff8b8e9fdb8f8e93dbff8e93db898e93da008e9001888e4f0f8f8e0f8b8f8e038b898c1110808c0fff8f8c0ff98f8c0fdb8f8c0fd98f8c0fcf8f8c0f8f8f8c0f798f8c0f398f8c0f2d8f8c0f0f8f8c0f09ff8c0f09bf8c0f099f8c0f098f8c0f098e8c0f098c8c0f098b8c0f09898c0f09838c0f090f8c0f090b8c0f09088c0f09048c0f08068c0f08008c0f018f8c0f018c8c0e098f8c0e098c8c0e090b8c0e018f8c0d098e8c0c018e8c0c018c8c0b098d8c09098c8c09018c8c08098c8c08018c8c07098b8c06018f8c03d9898c03098f8c03098d8c0309898c01018f8c01018c8c0100848c00098c8c00018f8c00018c8c0001888c0001088c000000880f098784b2508984925089840f018b840e098b8406018f8406008b800f098b800f0187800f0183800f00008003d181800001807ffc2e7e7ff0fe7c7d7c24767d6c2c7e7bf9ff747befef7f7b6dafff7b6daf767b6daf747b6daf727b6daf667b6daf647b6daf427b6daf067b6dae767b6dae007b6da5767b6da1767b6d2d767b6caf767b6c2e767b6c25767b6c25647b6c24767b6c24007b698f747b6001747b4daf767b4daf667b4daf647b4dae727b4dae007b4da1767a4daf767a4daf647a4dae727a4dae007a4da1767a498f74796dad76796d2d76796d2d04796d2c76796d2c00796d2476796c257673fffe7373feff7b73fcf67673f0f7ff73f0f67073f0f60073f0007073eeef7f73eeef4b73eeee7673eeee0073eecf7f73ec257e73e0017c738fef7b738eff7b738eef7b738eef4b738ecf7b738da17a738c217a73800178736daf76736caf76736caf40736cae76736cae00736ca676736c2576730daf72730da172716ffe77716ee577716e2d7f716dae76716da576716da560716da476716da400716d2576716ca576716c2e76716c2d76716c25ff716c25fe716c25f7716c257f716c257e716c2576716c24ff716c24f6716c247e716c2477716c2476716c2474716c2472716c2470716c2466716c2464716c2460716c2446716c2442716c2440716c2434716c2412716c2406716c2404716c2402716c2400716c2076716c2074716c2072716c2000716c0476716c0076716804747164247271642076716024707160007471600000714c2476712c2072710c2476710c2472710c2442710c2400710c2072710c2040704c2476700ff073700fe173700ee173700da172700da160700da072700da000700c2076700c2072700c20007009f1707000f070700000706ff98f6c6e498f6c6bcfcf6f6bcfcf6b6bcfcf646bcfcf4b6bcfce006bcfc16f6bcecf6f6bcecf4b6bc98f6c6bc98f486bc0016c6bc001486b4daf666b4d8f666b4d8f646b4d8e426b4d8e006b498f646a4fff676a4fcf676a4f8f6f6a4daf666a4d8f666a4d8f646a4d8e066a4d8e006a49bf646a498fff6a498ffc6a498ff76a498ff46a498fef6a498fed6a498f766a498f746a498f6f6a498f6c6a498f676a498f646a498f606a498f446a498f406a498f046a498f006a498e646a498e606a498e406a498e246a498e046a498e006a4989646a4985646a4981646a4981606a4980006a4909646a488f646a4805646a418f606a418b646a4186646a4001646a40000068490d646809896463cecf6f63cecf6b63cecf4b638fcf6b638fcf4b638ecf6b638981686380016862498f6462498e606249876062488f646240866062098f60614c0466604c046660498564604804646048040060400064600fc16360098160600980006008006060000160512c24524ffecf4f4f9ecf4b4b8fcf4f4b8fcf4b4a098f44439edf4b438fff4b438fdf4b438fcf4b438eff4b438eef4b438ecfff438ecf7b438ecf4f438ecf4b438ecf4a438ecf48438ecf43438ecf40438ecf0b438ecf09438ecf08438ece42438ece0b438ece08438ece00438ec94b438ec54b438ec14b438ec148438e8f4b438e0d4b438e094b438e0948438e090b438e014b438c8f4a438c0e4a438c054a438c0548438c0400438c014a43888f484388814843880948438805484386c64b4386414b4382cf494382cb494380ce484380c74b4380c7484380c64043800f484380014b438001484380010843800000430e8f4b430c8f42420ecf43420e8f4b42088f4042088e0042000140418ec14b418e444b410ecd4b410ec543410e0d4b410e0d0b410e094b410c2442410c054b410c054a410c0446410c0442410c04004100014841000040400ec94b400ec143400ec000400c00424008814040080440400001403164203630703030306020342a418b242841002411b6701311b0701011642416112c2412112c20161124207611242012112420000ffffe0f0ff00fff0ff00e0c0ff00e000ff0000c0ef00a0c0e900a080c7000040c0e090f0c09090c0c00098f0c00080c0a498e040a418f040a400e040a018b00080f090f080d090608090904080908000800010405b0000803f00e0003f00600038ece0b038e0f0b0386cb0b03864e0b0382cf0903800f4b03800e08038000080290d2000282cb09018ece0b018e490b0186414b0186400b01800008016c240601600404000fffff000ffe03000ffe00000ff003000f0803000ece03000e090f000e090b000e0800000e0103000c2402000c0006000c0002000c000000098e00000901000008090000080004000670030003da01000130000000f60000000e00000001ff000001fc000001f30000018f00000189000001640000014b00000108000000b40000009b00000076000000700000000c0000000900000008000000070000000600000005000000040000000300000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 32 i)) 4294967295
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
noncomputable def U_0 : BT := (ns (ns (bq 32 0xd4b137859014947139e5e16401400d83529e64f785a451c4e79945e16714752c26797850b52c4e797699051d4b13a69e16394768c4e797858c51c2679784cf139e5da6711451d4a796f1a442d4a796f19d425474aa85bc33d29bc5b5483b94713bda799050b52b0c934aaf9bc6910b52af9bc6690b4ac4de133d4b4d6f19042d4b137858b42d2a798f8cf4a6f18a5210b4a6f1293b8ab51d4a798f0cf52ae9bc6910b529e63c67481009827993de167107099e5e132c4e797698c41d29bc640cb526f18b2ac0150) 0xd4a9f90d482ac0360 [] (ns (bq 32 0x304981e134d4aba25d2a7925c12606f14843c12607853943d4a796f1383b94b529e63c34c12607854843c12797853938d4b529e5bc520e052d4a796f1a435c8161d4b13785203b87e61d4b139e5e16294b52c4de1480ee1cd8752c4e79785900900370d4b139e5e16400460d4b139e5e16dd4713b109352b0a7933d4a79941e16914752c4e797850b52c4e796f19051d4b139e5e163d4752c4e797858e51d4a796f1a44294752c4e797850851c4ee39e5e141d4733c4e837850afaa82795210b339e5e14a4ee51d4aec24d4aba90d482ac0360) 0x304a65e1520ee2040370 [] (bq 32 0x34a9e49704981bc5210f099e5e134c4e79768d3049e5bc4e4e352d4b13b54d34a9e5bc5210f529e5bc4e0e052d2a796f148378ab61d4b139e64c6914b52c4e7990d4852d4b13b4d483b8a661d4b139e6435214b52c4ed3520ee29187099e5e134c4e79769393b8a061d2a796f14843d4a796f1383b94b529e5bc520e02758752c4e7992d0f52c4eba34d4a798f5e16914b52c4e7992d9d52d4b13a7cd352c4e797859052d4b139e6415214b04981e16910f049e5e16710f52c4de157d0f52c4ece34c12d5980d3529e63c520ee2040370))) 0x352c4ece520e32ac0370 [] (ns (bq 32 0x352ca4974ac4ed534d8b1325d4b0eb4cd352c4ed034d4b13b3cd352c4ece34c12c7980d308981e134d2ad725d2ad325c12cd25d4ac325d2abe25d2aa525d2a7925c127225d285b04981bc5210f52c4ece34d2a7925c12606f13943d2a796f13843d2a796f13543d2b13784d352d35bc4a50f13be09752bd1e134d49bc6452043d29bc5211b3b94b13b72797850f13b72796f0e32ac0370) 0x352c4ed5560ee2ac0370 [] (ns (bq 32 0x352ca6ba7850f4a9e49704982436f10f4ac4de134d4b4d6f18a43d4b13785865214b52c4e799050f139e63f7850f139e63f6f13952d4b1392da443d4b137859043d4b1392d484814b52c4e4b6750f52c4e4b5211e52d4a796f1a44294b52c4e797850852d4b137852041d4b52c4edeb4d0f52c4edfb390f13bda797850f13bd8974ab7e7934c12df981bc43d4b13b38d34a9e49704981bc6910f099e5e134c4e79768d3049e5bc6710f529e5bc6690f52c4de157d0f52c4ed5568ee2ac0370) 0x352c4e60905482ac0370 [] (bq 12 0xd4b13785a46194b52c4e7992d0f52c4eba7855a52d4b139e64b5614b52ca67992d0f52c4e799150f52c4ece34d8b1325d4b0e9e64343d4b13b4cd352d349752c4e79905482ac0370))))
noncomputable def U_1 : BT := (ns (ns (bq 32 0xd4b13adcd352c4eaf34d4b139fcd3529e6507850f52d36be34d4b13ae9bc6914b52c4e7992d0f52c4e798e90f52c4eba785a052d4b139e4d352c4e6092d0f52c4e7991d0f52c4e799050f52c4e798f10f52c4e798e90f52c4eba34d4b13ae5e16754b52c4e7992d0f52c4eba34c4e79925e16714b52c4eba7859b52d4b13af9e16694b52d371334d4b13a7cd352c4e7934d4b13981e143d4b139e5bc6414b52c4e7934d4b13981e163d4b52c4e797858e52d4b139e5e16354b52c4e797858c2ac0370) 0x352c4eb8785a42ac0370 [] (bq 32 0x352c26797850f52c4e797692952d4b13a69e14954b529e5bc521093b98752c4e9a7854852c4e798bde14e54b529e5bc5210938d8752c4e79785a43498752c4e79785a452d4b139e5e16814b52c4e797859d3458752c4e79785082cd8752c4ede9e64352d4b13bdcd352c4edf9e64152c4ef69e6437854b13bda7990dbc52d4b13bb67943d4b0e9e64c43d4b139e4d352c4e6092d0f52c4e7991d0f52c4e799050f52c4e798f10f52c4e798e90f52c4e798310f52c4e797c90f52c4eec34d4b13b0cd34ac4ebe34d4b13ae8d352c4eb9785a42ac0370)) 0x352c4e9a785393b80370 [] (ns (bq 32 0xd4b139e5e16914b52c4e797859d52d4b139e64b5210b61d4b139e5e16914b52c4e797859d4258752c26797850f52c4e797694841d8752c4e9f785483c18752c4e9a785a452c4e798bde16714b52c4de16916a52d4b13a7de15394b52c4ecea850f52c4ed5a690f4ac4ea134d8b1325d4b09a7cd352c4e9d34d4b13a70d352c4e9b34d4b13a68d304a526034d4a7993de143d4b13a7dda43d4b13a7dd943d4b4d25d4b4ca84d352c4e9a34c12a1981bc43d2b13784d352d35bc5b50f52c4de15a9483b80370) 0x352c4e9f785a44300370 [] (ns (bq 32 0xd4ad3520ee2ac2a61c4e79785a44514b139e5e15210752c4e79785293b814011c352c4ec59e50f52c4e79945e16918768d4b139e5e16418752c4ea19e50f52c4ea1981e163d8752c4e79785905b58752c4ea934d4b13a7cd352c26797850f52c4e797690f52c4e79709a452da3139e5e16711461d4b139e5e16911361d4b139e64b43d4b139e4d352c4e607850f52c4e796f1a452d4b139e5e16814b52c4e7992d0f52c4e7934d4b13981e143d4b139e5bc6754b52c4e797859c52d4b139e6415214b52c4de16912052d4b137859d4791161d4b139e5e16914b52c4e797859d4340370) 0x3529e643520ab0a80470 [] (bq 15 0x352cd89752cd679784ee1ad8752c4e79520ab1718752c4de16911452d4b137854841d4b52c4e2234c4ea07854843d4b13785293b94b52c4e435210f52c4d484550f4a785483b8ab1498752c4de1520ee13d8752c4d483b8ab0f98752c4ed7520ee0d987529e5e1520ee0c80470))))
noncomputable def U_2 : BT := (ns (bq 32 0x352c4ed7520ee26587339e5e134d4a79738d3529e5bc520ee24d87339e5e1520ee2458752c4e7990d4852d4b13b4cd352b6e7934d4a798f4d304981e1520ee52d4a7990d482ac8161d4aba785482ac7a61d4b369e5e13b87461d4b139e64c5214b52cda797850f52c4ed734c4ee39e5483b87361d4b139e5e13b87061d4b369e5e13b86d61d4b369e6047854b52c4e797858a52d4b3625d4b3525d4b3425d485b36ccc9752cc89733c4c9713b8e797850f52cda797390f52cda796f10f339e5e1520ee1b00470) 0x352c4e79931482640470 [] (bq 25 0x352a7c974a16cce7925c12606f14843c12797854343d4aba25d285b099e5e134c4e797693943d2a797853843d2a79785353b94b52c4ed334d4a798f4d3529e63c34d4a798a14838d4b529e5e1520e152d4b13b5cd352af9e15210f529e5e14e0e052d4a7990d4835cab61d4a7989cd3339e5e15210f049e5e14e4ee281874a9e5e1520ee27587529e5e1520ee2680470))
noncomputable def U_3 : BT := (ns (bq 32 0xd4aea9e4d3529e65034d4a79910d352bb097529e497529823d34d4a798f0d352bf097529e497529822834d4a7989cd3529e62634d4a7988cd3529e5ea34d4a797a4d3529e5e534d4aba25d4ab925d4a9e25d4a9a25d4a9125d405b4e16d285b4616ccc5b3016c867925c245a95981e134d2a79754d3339e5ce520ee2ac0470) 0x352bd279520ee2ac0470 [] (bq 25 0x34a9e5e16910f049e5e16710f529e5e16690f52ae9e16590f529e5e156d0f529e5e15510f52c4efc34d4b13bb0d352d109752ca49752ca0974a16d0b1325c4ee3b5cd352cd89752c4ed334d4b13b48d352c4ed134d4b13b38d352c4c9713b4ecd34d4b13aa0d313c089752c049752bee79520ee2ac0470))
noncomputable def U_4 : BT := (ns (bq 32 0xd4b139e64643d4b13b4cd352d349752cd89752c4c9752c127934d4b139824343d4b139e64243d4b139e64143d4b139e64043d4b139e63f43d4a7990e3d43d4b13b4cd352c4ea834d4a798f4d3529e6288110f52ca6be34d4aba25d285b339e6047854852c4e79925e14e54b52c4e4c5212052d4b139e5484554b529e5e16910a52d4b13b4cd3529e63d34d4a798a1f543ccee625cdae325c4edc9e4d3339e5f57850f13b72796f0ee2ac0470) 0x352cda79919482ac0470 [] (bq 25 0x352c4c9752c12797850f52c4e796f12952d4b139e5e14a14b52c4e797852752d4b139e5e14994b52c4ed334d4a79940d3529e63d34d2a79785484514b529e5e15210f52d4a796f148428ee61d4b139e5e1690d361d4b139e5483b8b461d4a797b9483b8b361c4e79785393b8ae61d4b139e6437d54b52c4e7992d0f52c4eba34c4ebb9e5e16914b52c4e799310f52c4e7992d9d52d4b139e5e16414b52c4eeb9e50f52ca679931482ac0470))
noncomputable def U_5 : BT := (ns (bq 32 0xc4e83a08d352c4e8134c4efd25d4af025d4aef25c4ed925c4ec425d4ac225ccea525cd85b1316c12a025c4e9925c4e9625a829525a829325c4e829e4d3529e65034cce798c4d3529e62934d4a79860d34a16cce7984de143c4ea09e5bc5214b52c4e798850f52c4e8334c4e798bcd3139e62e34c4e79849e14e54b52c4e797852c52d4b139e5e14a94b52c4e83785293b80470) 0x352c1283785483b80470 [] (bq 25 0x352c4e796f14852d4b139e5e14e54b52c4e797851b41d8752c4e797854852d4b139e5e14e50661d4b139e5e15210361d4b139e6227d54b52cdb13a0d0f52cda839e50f52cda798890f52cda798650f52c4e797e50f52c4e8334c4ea09e5f57854b52c4e797859052d4b139e5e15814b13bfea09e50f52c4e798850f52c4ed334d4a798f4d3529e62884d0f52c4c9752c129e34d4b13a68d352c4e83785483b80470))
noncomputable def U_6 : BT := (ns (bq 32 0x352c4ea59e5e16418752c4e7990e1352d4b139e6228114b52c4e8334c4ea09e60443d4b139e6017854b52c4e79785905218752c4e79811e152d4b139e5e16412961d4b139e5e16d94b52c4e797850f52c4e796f1a452d4b139e5e16814b52c4e797859d52d4a79785a46454b52c4e7990d4852d4b13785a44811461d4b139e5e16911261d4b139e5e16914b52c4e797859d4458752c4e79785a44418752c4e79785a44398752c4e79785a452d4b139e64c5210c61d4b139e5e16914b529e5e1691144298752cdb1334d4b13b9a7943d4b139e5f57854b52c4e79785a452d4b13a0cd352c4e797854841c0470) 0x352c4e79801e16900470 [] (bq 24 0xd4b13a7de15214f52c4e79785293b98b52c4e79931a453d4b139e6435214f52c4ed3520ee2ac2471d4b13a7de1520ee62d4b139e6435214f52c4ed3520ee2ac0d0120352c4e79785a44518752c4e797854841d8752c4e798890f52c4e8334c4ea09e5e15214b52c4e79785293b98752c4e7990d4852d4b13b4cd3529e63d34d4a798a0d352ae8974a16cce79785483b8ab61d4b369e5e13b86c015c352c4ec69e50f52c4e79949e16900470))
noncomputable def U_7 : BT := (ns (ns (bq 32 0xd4b139e4d752c4e60520ee2ac4a71d4b139e5e1520ab121c752c4e79785482ac4771d4b139e5e1690ab119c752c4e79785483b83c71d4b139e5e1520ee0edc752c4e79785483b83a71d4b139e5e1520ee0e5c752c4e79785483b83871d4b139e4d752c4e60785483b83771d4b139e5e16914f5617d4b139e5e144d4b139e5bc5214f52c4e79785393b83671d4b139e5e1520ee0d5c752c4e79785483b83271d4b139e5e1520ee0c5c752c4e79785483b98b52c4e797854838c3071d4b139e5e16914f52c4e9035d4b139e5e144d4b139e5bc5214f52c4e79785393b98b52c4e79784ee1582f71d4b139e5e1520ee0b9c752c4e79784ee2ac2d71d4b139e5e16911462d4b139e5e1521070900480) 0xd4b139e5483b8ab12c0480 [] (bq 32 0x352c4e79785483b87171d4b139e5e13b8b362d4b139e5e13b8ab1c1c752c4e797855253d4b139e5e1520ee1bdc752c4edf9e5e153d4b13b7e796f14f52c4e797851352c4e796f1483b86e71d4b099e5e144d4b139e5da520ee62d4b139e5e16294f52c4de1480ee2ac6c71d4b139e5e1520ee1a9c752c4e79784ee2ac6171d4b139e5e1520ab179c752c4e79785a42ac5d71d4b139e5e13b8ab169c752c4e79784ee2ac5971d4b139e5e13b8ab161c752c4e79784ee53d4b139e5e138cab15dc752c4e7935d4b13981e144d4b139e5bc3b94f52c4e79784e32ad8b52c4e79784ee2045671d4b139e5e13b8ab155c752c4e9f785483b85271c4e60785483b8ab145c7529e5bc520ee2ac5071d4b139e5483b8ab1300480)) 0xd4b139e5e14e4ee1c80480 [] (ns (bq 32 0x352c4e79785a453d4b139e5e16754f52c4e7992d1352c4e9f35d4b1326d4b049e4d752c4e6035d4a7984de144d4b139e5bc5214f52c4e797853938d8b52c4e79785483818b52c4e79785a453d4a796f1483b8d762d4b139e5e1690c262c1260785483b8ab205c752c4c9b52c3a79785483b88071d4b139e5e16914f52c4e79785483b87e71d4b13785203b8ab1f5c752c4e79785483b87771d4b139e5e1520ee1d9c752c4e79785483b87571d4b36c4e797854f52c4e79785a453d4b139e4d752c4e607851352c4e796f14853d4b139e5e14e54f52c4e797851b3b98b52c4e797854838c7371d4b139e5e1520ee1c80480) 0xd4b139e5e1520e82040480 [] (ns (bq 32 0xd4b139e5c244d4b13b4cd752c4e9f35d4b4d26d4b4526d4b1326d4b049e4d752c4e6035d4a7984dbc5214f52c4e797854753d4b139e5e15194f52c4e797854353d4b139e5e15014f52c4e797853f53d4b139e5e14f14f52c4e9f35d4b1326d4b049e4d752c4e6035d4a7984de144d4b139e5bc4e54f52c4e797853853d4b369e5e144d4a796f1484b94f52c4e797852953d4b13a7cd752c4e797852653d4b13785a444d4b1378548480ee62d4b139e5e1520ed62d4b139e5e1520eb62d4b139e5e1520ea2040480) 0xd4b139e5cb520ee2040480 [] (bq 7 0xd4b1383de144d4b139e5df44d4b139e5da44d4b139e5d944d4b139e5d544d4b139e5d344d4b139e5ce520ee2040480))))
noncomputable def U_8 : BT := (ns (ns (bq 32 0x352c4e7a35d4b3226d4b2e26d4b2926d4b1d26d4b1426d885f5217d2b1326d4b1126d4b0e26d4b0a26d4b0926d4b0626d4b0426d4adb9e4d752c4e7735d4b139d0d752c4e6e35d4b139b4d752c4e6c35d4b1399cd752c4c9b5217c4f0426c1279980d7529e63d35d4a79850d752a7c9b529e49b529821335d4a79849e1520ee2040480) 0xd4b139ede1520ee2040480 [] (bq 32 0xd4b13b7e796f14f52c4e9f35d4b1326d4b049e4d752c4e6035d4a7984de144d4b139e5bc6914f52c4e79785a053d4b139e5e16754f52c4e797859c53d4b139e5e16594f52c4e797858353d4b139e5e15994f52c4e797856153d4b139e5e15694f52c4e797855253d4b139e5e15394f52c4e797854d53d4b13b567944d4b13b566044d4b139e64b44d4b139e5ee44d4b13b4cd752c4eba35d4b1326d4b04a7cd752c4e9e35d4b13a68d752c4e9935d4b13a44d752c4e8135d4b139f1e1520ee2040480)) 0xd4b13a2279784ee2040480 [] (ns (bq 32 0xd4b13981e144d4b139e5cb44d4b139e5bc5214f52c4e79785393b98b52c4e797854838c8f71d4b2926d4b139e5e1520ee239c752c4e79785483b88d71d4b139e5e1520ee231c752c4e79785483b88b71d4b139e5e1520ee229c752c4e79785483b88971d4b139e5e1520ee221c752c4e79785483b88771d4b139e5e1520ee219c752c4e79785483b88571d4b139e5e1520ee20dc752c4e79785483b88271d4b13afa7944d4b139e64c785a462d4b13ad27944d4b139e6437854f52c4e7990dbc53d4b139e5e16294862d4b139e5e16911462d4b139e5e16910c62d4b139e5e15210762d4b139e5e15210362d4b139e5e1520fe62d4b139e5e1520f962d4b139e5e1520f062d4b13b7e79784ee2040480) 0xd4b139e5e1520ee23c0480 [] (ns (bq 32 0xd4b139e5bc5214f52c4e797853953d4b139e5e14e0ee62d4b139e5e1520e362d4b139e5e1520e0275c752c4e7935d4b13981e1520ee271c752c4e79785483b89b71d4b139e5e1520ee269c752c4e79785a453d4b139e4d752c4e607851352c4e796f14853d4b139e5e14e4ee62d4b139e5e1520e3265c752c4e79785483b89871d4b139e5e1520ee25dc752c4e79785483b89671d4b139e5e16914f52c4e79785483b89571d4b139e5e1520ee251c752c4e79785a453d4b139e4d752c4e607851352c4e797391352c4e796f14853d4b139e5e14e4ee62d4b139e5e1520e324dc752c4e797854853d4b139e5e14e4ee249c752c4e79785483b89071d4b139e5e1690ee23c0480) 0xd4b4d9e5bc520ee2740480 [] (bq 7 0x352c4e79785483b89e71d4b139e5e16914f52c4e9f35d485f4ac4e7935d4b13981e144d4b139e5d5520ee2740480))))
noncomputable def U_9 : BT := (ns (ns (bq 32 0x352c4ed5520ee2f58b52c4e79784ee2e8ab71d4b139e5e1520ee2a9c752c4e79785a453d4b139e4d752c4e7735d4b13981e144d4b139e5df44d4b139e5bc5214f52c4e797854753d4b139e5e14e4ee62d4b139e5e1520e32a5c752c4e79785a453d4b13b5e7944d4b139e64c44d4b1326d4b0e9e4d752c4e7435d4b13981e144d4b139e5bc5214f52c4e797853c53d4b139e5e14e4ee62d4b139e5e1520ea62d4b139e5e1520e3299c752c4e79785483b8a571d4b139e5e144d4b139e5bc520ee291c752c4e79785483b8a271d4b139e5e1520ee285c752c26797851352c4e797694853da3139e5e14e4ee2800480) 0xd4b139e64b520bd2ac0480 [] (bq 32 0xd4b139e5e16714f52c4e797855a53d4b299e5e15214f52c4de16911352c4de15212035d8b52c4e79785a453d4b139e5e1674d662d4b139e5e1690d562d4b139e5e1690d362d4b139e5e1520cb62d4b139e5e144d4b139e5bc520ca62d4b139e5e1520c962d4b139e5e1690c862d4b139e5e1690c762d4b139e5e1690c562d4b139e5e1690c462d4b139e5e1690c362d4b139e4d752c4e607851352c4e796f1a453d4b139e5e16814f52c4e797859d53d4b139e5e16714f52c4de1691203098b52c4e79785a453d4b139e5e16814f52c4e797859d3058b52c4e79785a43018b52c4e7992d1352c4eba7854853d4b13b55483b8be2ac0480)) 0xd4b139e5e1674d72ac0480 [] (ns (bq 32 0x352c4de16751352c4de15211e38d8b52c4e79785483898b52c4e79785483858b52c4e79785a453d4b139e5e166d4f52c4ed735d4b13ae8d752ca49b5217d2b139e4d752c4e607851352c4e797551352d349b52c4e796f14853d4b139e5e14e54f52c4e797853853d4b137854846ce062d4b139e5e1520df62d485f4ac4e79785483798b52c4e79785a43758b52c4e79785a43718b52c4e79785a436d8b52c4e79785483698b52c4e79785483658b52c4e79785483618b52c4eba35d4b139e4d752c4e607851352c4e796f1a453d4b139e5e1680d72ac0480) 0xd4b1378548480e32ac0480 [] (ns (bq 32 0x352c4e6735d4b1326c4f04980d7139e6037851352c4e7977d1352c4e797691352c4e797551352c4e7974d1352c4e797391352c4e7972d1352c4e797091352c4ed335d4b4d26d4b1326d4b049e4d752c4e606f11352c4e796cd4853d4b139e5e151d4f52c4e797854653d4b139e5e150d4f52c4e797854053d4b139e5e14f14f52c4e7992d136817d4b1326c4f049e4d752c4e6078513139e5e17591352c4e796f13953d4b139e5e14e14f52c4e797852953d4b13785a4480e32ac0480) 0xd4b139b5e1520e32ac0480 [] (bq 7 0x333c4c9b52c389b52c249b13b8e7935d4b139dcd752c4e7435d4b139b9e1520e32ac0480))))
noncomputable def U_10 : BT := (ns (ns (bq 32 0xd4b13981e144d4b139e5bc6754f52c4e797859c53d4b139e5e16594f52c4e797859453d4b139e5e160d4f52c4e797858153d4b139e5e15994f52c4e797856453d4b139e5e15694f52c4e797855853d4b139e5e15494f52c4ed59e51352c4ed59811352c4e7935d4b139824b44d4b139e64744d4b139e64144d4b139e63c44d4b139e63a44d4b139e63844d4b139e62444d4b139e5ee44d4b13b4cd752c4eba35d4b13ae4d752c4e9f35d4b139f0d752c4e7a35d4b2926d4b1d26d4b139e5e1520e32ac0480) 0xd4b139e5e1674e32ac0480 [] (bq 32 0x352c4e797854053d4b139e5e14e4eb62d4b139e5e16914f52c4e7992d1352c4c9b52c3a7935d4b139d0d752c4e607851352c4e796f14853d4b139e5e14f14f52c4e79785393a98b52c4e79785483a58b52c4e79785a453d4b139e5e16754f52c4e7935d4b1399cd752c4e607851352c4e796f14853d4b139e5e14e4e862d4b139e5e1520e762d4b139e5e1520e662d4b139e5e1520e562d4b139e5e1520e462d4b13b7cd752c4e889e5e153d4b13b7e796f14f52c4e7992d1352c4e7935d4b13981e144d4b139e5bc6914f52c4e79785a053d4b139e64b674e32ac0480)) 0xd4b139e5bc520eb2ac0480 [] (ns (bq 32 0x352c4de15691352c4de135d4b136f14844d4b137853944d4b137852e4814f52c4de16811352c4de15211352c4de14e51f53d4b137859d44d4b13785484794f52c4de16911352c4de16711352c4de15211d53d4b13a2de144d4b2926d2b13784d752d35bc5211b53d4b13785484654f529e5bc5210a3b98b52c4e79785a453d4b139e4d752c4e607851352c4e796f14853d4b139e5e15194f52c4e79785393b58b52c4e79785483b18b52c4e79785a453d4b1326d4b099e4d752c4e6d35d4b13981e144d4b139e5da520eb2ac0480) 0xd4b1378591480ee2ac0480 [] (ns (bq 32 0xd4b4d26d4b139e5bc4e14f52c4e7935d4b13981e14dd4f52c4e797853653d485f4ac4e797853553d4b139e5e14c54f52c4e797853053d4b139e5e14b14f52c4e797852b53d4b139e5e14a94f52d371335d4b139e4d752c4e607851352c4e796f12953d4b139e4d752c4e607852853d4b139e5e149d4f52c4e9f35d4b139e5e14994f52c4de135d4b136f14848d4f52c4de16911352c4de15212253d4b13be4d752c4ee635d4b13b04d752c4e8f7851352c4de135d4b136f1a444d4b137859c480ee2ac0480) 0xd4b139e5d54e0ee2ac0480 [] (bq 7 0xd4b4d26d4b1326d4b049e4d752c4e606f13953d485f4ac4e7935d4b13981e14e0ee2ac0480))))
noncomputable def U_11 : BT := (ns (ns (bq 32 0x352c4e7a35d4b3126d4b2d26d4b2926d4b1d26d905f5417d485f4a17cec5f2ac4c9b52c389b52c267935d4b139dcd752c4e7435d4b139b8d752c4e6d35d4b1399cd752c4c9b13c126035c4e79924d7139e62e35c4e797d1e144d4b139e5df44d4b139e5da44d4b139e5d544d4b139e5d344d4b139e5ce44d4b139e5cd44d4b139e5cb44d4b139e5c444d4b139e5c24e4ee2ac0480) 0xd4b139f1e14e4ee2ac0480 [] (bq 32 0xd4b139b8d752c4e607851352c4e796f14353d4b139e5e15094f52c4e797854153d4b1326d4b099e4d752c4e6d35d4b13981e144d4b139e5da44d4b139e5bc5014f52c4e797853f53d4b139e5e14f94f52c4e797853d53d4b1326d4b0e9e4d752c4e7435d4b13981e144d4b139e5bc4f14f52c4e797851352c4e796f13b53d4b139e5e14e94f52c4ed535d4b13b2e7944d4b13b566044d4b139e64b44d4b139e63a44d4b139e62144d4b139e5ee44d4b13b4cd752c4eba35d4b13a7de14e4ee2ac0480)) 0xd4b139e5e150cee2ac0480 [] (ns (bq 32 0xd4b139d0d752c4e7235d4b139b8d752c4e6d35d4b1399cd752d349b52d309b52c4c9b5217c4f0426c1279980d74a9e49b04981e16f11352c4e796ed1352c4c9b52c26796e91352c4e796d51352c4e796d11352c4e796cd13529e5bc64513529e5bc5dd13529e5bc5c14853d4b139e4d752c4e7735d4b13981e144d4b139e5df44d4b139e5bc51d4f52c4e7935d4b13981e144d4b139e5bc5194f52c4e797854553d4b139e5e1510ee2ac0480) 0xd4b139ddbc520ee2ac0480 [] (ns (bq 32 0x352c4ecd35d4b4daf8d752c4eba35d4b13ab4d752d36a535d4b13a7cd752c4e7c35d4b139ecd752c4e7a35d4b4d26d4b4c26d4b4b26d485f4dd289b52d049b52ce89b52cc89b52cb89b52ca49b52c889b52c749b52c509b6217d485f4ac4c9b52c449b52c389b52c289b52c249b52c189b7017d4b049e5bc520ee2ac0480) 0xd4b13b39bc520ee2ac0480 [] (bq 7 0xd4b139e5be44d4b139e5bd44d4b4db5cd752d349b52c4c9b52c12d335d4b13b45bc520ee2ac0480))))
noncomputable def U_12 : BT := (ns (ns (bq 32 0xd485f4ac4e7935d4b13981d544d4b139e4d752c4e607511352c4e7935d4b13981d344d4b139e5d244d4b139e5d144d4b139e5d044d4b139e5cf44d4b13b4cd752c4e7935d4b13981ce44d4b139e5cd44d4b139e5cc44d4b4d26d4b139e4d752c4e6072d1352ca49b52c4e797291352c4e797251352c4e797211352c4e7971d1352c4e797191352c4e797151352c4e797111352c4e7970d1352c4e7935d4b13981c244d4b139e5c144d4b1d9e5c0520ee2ac0480) 0xd4b13b4dd5520ee2ac0480 [] (bq 32 0xcec5f3317cab1326d4b0e26d4b0926c4f04980d752c4e5f35d4b13978d752c4e5a35d4b13960d752c4e5635d4b13954d7529e65035d4a79868d752c4e0f35d4b13838d7529e60a35d4b137fcd752c4dfe35d4a797e9e144d4b139e5e044d4b139e4d752c4e7735d4b13981df44d4b139e5de44d4b139e5dd44d4b139e5db44d4b1326d4b099e4d752c4e6d35d4b13981da44d4b139e5d9520ee2ac0480)) 0xd0b13981e1520ee2ac0480 [] (ns (bq 32 0xd4b139dcd752c4e7635d4b139d4d752c4c9b52c3a7435d4b139ccd752c4e7235d4b139c4d752c4e7035d4b139bcd752c4e6e35d4b1326d4b099b4d752c4e6c35d4b139acd752c4e6a35d4b139a4d752c4e6835d4b1399cd752c4e6635d4b13994d752c4e6435d4b1398cd752c4e6235d4b13984d752cc49b52ca49b52c749b6417d505f5217d2b13981e1520ee2ac0480) 0xd4b139e1e1520ee2ac0480 [] (ns (bq 32 0xd4b1c26d4b1b26d4b1926d4b1826d4b1726d4b1626d8c5f6217d805f5617d4c5f5217d405f4e17d285f3f17cdf1326d4b1226d4b1026d4b0f26d4b0e26d4b0d26d4b0c26d4b0b26d4b0926d4b0826d4b0726d4b0526c4f0226d4b0126c4ef826d4af49e5e1520ee2ac0480) 0xd4b1d9e5e1520ee2ac0480 [] (bq 7 0x352c4e7a35d4b3126d4b2d26d4b2926d4b2726d4b2526d4b239e5e1520ee2ac0480))))
noncomputable def U_13 : BT := (ns (ns (bq 32 0x352c4e797891352c4efc35d4b13bc8d752c4eec35d4b13b60d752ca49b4ac4ed735d4b13b4cd752c4ed235d4b13b44d752c4ece35d4b13b34d752c4ec335d2b13af8d752c4eba35d4b13ae4d752c4eb835d4b13adcd752c4eaf35d4b13ab4d752c4ea935d4b13aa0d74ac4ea535d4b13a7cd752c4e9e35d4b13a68d752c4e9935d4b13a44d752c4e9035d4b13a04d752c4e7f35d4b139f1e1520ee2ac0480) 0xd4b139e5e3520ee2ac0480 [] (bq 32 0xd4b13b1e6044d4b0e9e64c44d4b139e4d752c4e6092d1352c4e7991d1352c4e799051352c4e798f11352c4e798e91352c4e7935d4b139823844d4b139e62444d4b139e62144d4b139e4d752c4e6087d1352c4e798411352c4e798311352c4e7981d1352c4ed37d51352c4e797c91352c4e797c51352c4e797c11352c4e7935d4b13981ee44d4b139e5ed44d4b139e5ec44d4b139e5eb44d4b139e5ea44d4b139e5e944d4b139e5e844d4b139e5e744d4b139e5e644d4b139e5e5520ee2ac0480)) 0xd4b13b2660520ee2ac0480 [] (ns (bq 32 0x352c4e7c35d4b139e4d752c4e607851352c4e796f15253d4b139e5e15454f52c4e797855053d4b139e5e153d4f52c4e797851352c4e796f14e53d4b139e5e15354f52c4e797854c53d4b139e5e152d4f52c4e797854a53d4b139e5e15254f52d349b52d3313b55137117dc352c4ed344d4b13b568f44d4b13b568d44d4b13bb4d752c3ad735d4b13b54d752c4ece35d4b13b2cd752c4ec935d4b13b1e7944d4b13b567444d4b1326c4f04b54d752c4ece35d4b13b2e60520ee2ac0480) 0xd4b139e5e154cee2ac0480 [] (ns (bq 32 0xd4b139e4d752c4e607851352c4e796f18353d4b139e5e16094f52c4e797858153d4b139e5e16014f52c4e797857f53d4b139e5e144d4b139e5bc5f94f52c4e797856753d4b139e4d752c4e607851352c4e796f16653d4b139e5e15954f52c4e797856453d4b139e5e158d4f52c4e797856253d4b139e5e15854f52c4e797856053d4b139e5e156d4f52c4ed735d4b2926d4b139e4d752c4e607851352c4e796f15a53d4b139e5e15654f52c4e7935d4b13981e15614f52c4e797855753d4b139e5e15594f52c4e797855553d4b139e5e1550ee2ac0480) 0xd4b139e5e1610ee2ac0480 [] (bq 7 0x352c4e607851352c4e796f19653d4b139e5e16554f52c4e797859453d4b139e5e164d4f529e5bc6919153d4b139e5e1640ee2ac0480))))
noncomputable def U_14 : BT := (ns (ns (bq 32 0xd4b139e5ce44d4b139e5cb44d4b139e5c244d4b13b4cd752d349b52c4c9b52c127935d4b13981bc6914f52c4e79785a353d4b139e5e16894f52c4e79785a153d4b139e4d752c4e607851352c4e796f1a053d4b139e5e167d4f52c4e797859e53d4b139e64b44d4b139e4d752c4e607851352c4e796f19d53da05f52c4c9b13c127935d4b13981e144c4e79785d644d4b139e5bc6714f52c4e797859b53d4b139e5e16694f52c4e797859953d4b139e5e16614f52c4e797859753d4b13ae9e1658ee2ac0480) 0xd4b139e5cf690ee2ac0480 [] (bq 32 0x352c4ed59811352c4e7992d1352c4e797b91352c4ed335d4b13ae8d752c4ea935d4b13a7cd752c4e7c35d4b139e8d752ca49b52c749b5217d285f37c4c9b52c389b52c249b13be09b52bd27935d4b139dcd752c4e7435d4b139c0d752c4e6e35d4b139b4d752c4e6735d4b1326c4f04980d752c4e5e35d4b13969e144d4b139e5df44d4b139e5da44d4b139e5d544d4b139e5d3690ee2ac0480)) 0xd4b13b5679690ee2ac0480 [] (ns (bq 32 0xd4b13ba0d752c4ee135d4b13b80d752c4edf35d4b13b78d752c4edd35d4b13b70d752c4ec035d4b13afcd752c4e8935d4b13a20d752c4e8735d4b13a18d752c4e859e51352c4edf35d4b13a20d752c4e86981e153d4b13b7e797394f52c4ee19e5cb53d4b13b7ed344d4b13bdcd752d349b52c4c9b52c12df35d4b13b78d752c4edd35d4b13b70d752c4e889e51352c4edf981bc53d4b139e5e16a54f52c4e79785a853d4b139e5e1694ee2ac0480) 0xd4b13bd679784ee2ac0480 [] (ns (bq 32 0x352c4e7a35d4b139e4d752c4e607851352c4e796f14853d4b139e5e14e4fe62d4b139e5e15214f52c4e79785393f58b52c4e79785483f18b52c4e79785483ed8b52c4e79785483e98b52c4e79785a553d4b139e5e16914f52c4e797855253d4b139f0d752c4e7935d4b13981e144d4b139e5bc5214f52c4e79785393e58b52c4e79785483e18b52c4e79785483dd8b52c4e79785483d98b52c4e79785483d58b52c4e79785483d18b52c4e79785483cd8b52c4e79785483c98b52c4e79785483c58b52c4e797851352c4e796f1483c18b52c4e79785483bd8b52c4edf9e5f553d4b13b7ed344d4b13bde79784ee2ac0480) 0xd4b139e5e1690fe2ac0480 [] (bq 7 0xd4b139e5e15210562d4b139e5e15210462d4b139e5e15210362d4b139e5e16910262d4b139e5e16910162d4b139e5e16910062d4b139e5e1520ff2ac0480))))
noncomputable def U_15 : BT := (ns (ns (bq 32 0x352c4e797858a4b98b52c4e79785904a58b52c4e79785a44918b52c4ebe35d4b13931e16914f52c4de16918a53d4b13af8d752c4e4c7851352c4de1629484818b52c4e79785484558b52c4e7935d4b13981e144d4b139e5bc6914f52c4e79785a053d4b139e5e16754f52c4e797859c53d4b13785a44811462d4b139e5e16911262d4b139e5e16914f52c4e797859d4458b52c4e79785a44418b52c4e79785a44398b52c4e79785a44318b52c4e79785a44298b52cdb139e5e153d4b139e5e16914f52c4e7935d4b13981e144d4b139e5bc5214f52c4e797853953d4b139e5e146d0762d4b139e5e1521062ac0480) 0xd4b139e5e1625392ac0480 [] (bq 32 0xd4b139e64044d4b139e63f44d4b139e6367854f52c4e79919ce53d4b139e64372d4f52c4eb49e51352c4ed335d4b4d26d4b1326d4b049e4d752c4e6090d1352c4e799051352c4e799011352c4e798fd1352c4e798d9bc53d4b139e64b44d4b13ae9e16914f52c4e7992d9d53d4b139e5e16414f52d371335d4b139e4d752c4e607851352c4e796f18a53d4b139e4d752c4e607858953d4b139e5e16214f52c4e797858753d4b139e5e16154862d4b13ad27944d4b139e6437854f52c4e7990dbc53d4b139e5e1629392ac0480)) 0xd4b139e641785482ac0480 [] (ns (bq 32 0xd4b13afa7944d4b139e64c7859c62d4b13a96797859062d4b13b98d752c4e8f9e5e153d4b139e5e16918a62d4b13afa7944d4b139e64c7855a62d4b2cc4e7992d4f7117dc352c4e7990d4f52c4e7990df553d4b4dcb2be44d4b2cc4eba44d4b13bacd752ca6be35d4b13ad8d752c4eb535d4b13ad0d752c4eb335d4b13ac8d752c4eb19e51352c4eb435d4b13aca6044d4b139e64d44d4b299e64c44d4b139e64644d4b13b4cd752d349b52c4e7935d4b139824344d4b139e642785482ac0480) 0xd4b139e64b7859d2ac0480 [] (ns (bq 32 0x352c4eee35d4b13b18d752c4ebe35d4b13af4d752c4ebc35d4b13aecd752c4eba35d4b13ad0d752c4eb035d4b13a027944d4b13af8d752c4ebc9811352c4e799491352c4e799391352c4e7935d4b139824c44d4b139e64b44d4b139e64a44d4b139e64944d4b139e64844d4b139e64344d4b139e63d44d4b139e63b44d4b139e6377854f52c4ebe9e51352c4e799311352c4e7990dbc6918b52c4ebe9e51352c4e79931e16818b52c4ebe35d4b13af67944d4b139e64c7859d2ac0480) 0xd4b4dc4ebe785a42ac0480 [] (bq 7 0xd4b13ad2889e54f52c4ef735d4b13b7e7990de162d4b13bdcd752c4edf9e6436f18b71d4b139e64c53d4b139e64c7d5a42ac0480))))
noncomputable def U_16 : BT := (ns (ns (bq 32 0xd4b139e5e14e4ee62d4b139e5e1520e3345c752c4e79785a453d4b139e5e15694f52ca49b52c4e7935d4b13981e144d4b139e5bc5214f52c4e79785393b98b52c4e797854838cd071d4b139e4d752c4e60785483b98b52c4e797854838ccf71d4b139e5e1520ee339c752c4e79785483b8cd71d4b139e5e1520ee331c752c4e79785483b8b871d4b139e5e1520ee62d4b139e5e1520e32d9c752c4e79785483b8b471d4b139e5e16914f52c4e797b91352c4e7935d4b13981e144d4b139e5bc5214f52c4e79785393b98b52c4e797854838cb371d4b139e5e1520ee2c9c752c4e79785483b8b171d4b139e5e1520ee2c1c752c4e79785483b8af71d4b139e5e1520ee2b40480) 0xd4b139e5e1520ee3440480 [] (bq 32 0x352c26797851352c4e797691352c4e79709484518b52c4e797854844d8b52c4e79785a453d4b139e5e16754f52c4e7992d1352c4e7935d4b13981e144d4b139e5bc5214f52c4e79785394458b52c4e79785484358b52c4e9f785484318b52c4e797854842d8b52c4e7978548424ee71d4b139e5e1521133b5c752c4e7978548444eb71d4b13a867944d4b13a866044d4b139e62f7854f52c4e797856d5218b52c4e79785a453d4b139e5e16754f52c4e7992d1352c4e7935d4b13981e144d4b139e5bc5214f52c4e79785394458b52c4e79785484358b52c4e797854842d8b52c4e7978548424e371d4b139e5e1520ee3480480)) 0xd4b13a7de1521143b80480 [] (ns (bq 32 0xd4b139821d7854f52c4ea59e51352c4e798c51352c4e798bdda53d4b13a867944d4b13a866044d4b139e62f44d4b139e62a6f14f52c4e9f7857653d4b13a7de15c54f52c4e797856f53d4b139e5e15b94f52d371335d4b139e4d752c4e607851352c4e796f16d53d4b139e4d752c4e607856c53d4b139e5e15ad4f52c4e797856953d4b139e5e15a14862d4b13a867944d4b13a866044d4b139e62f7854f52c4e797856d53d4b139e5e15b13962da352c4e797854f52c4e797856d4a58b52c4ea19e51352c4ea1981e14a18b52c4de16916f53d4b137856f521203b80480) 0xd4b139e61d785483b80480 [] (ns (bq 32 0x352c4e79785a45b58b52c4ed5a867953d4b13b56a19814f52d349b52d3313a85136817d9f52c4e9f44d4b13bf8d752c4ec535d4b09a94d752c4ea335d4b13a88d752c4ea135d4b13a68d752c4e9735d4b13a527944d4b13a8a6e44d4b13a866d44d4b13a8e6744d4b1326c4f04a84d752c4e9a35d4b13a5cd752c4e949811352c4e799451352c4e798c91352c26798c51352c4e7935d4b139822f44d4b139e62c44d4b139e62a44d4b139e626785483b80480) 0xd4b139e5e16916f3b80480 [] (bq 7 0xd4b139e5e16d9a4451c752c4e79785a453d4b139e5e167548445c768d4b139e5e15210771d4b13a867944d4b13a866044d4b139e62f785a43b80480))))
noncomputable def U_17 : BT := (ns (bq 32 0xd4a79785483b8ab099c752c4e799314853d4b13b5d483b8ab091c7529e5e1520ee2ac1d71d4a79785483b8ab061c7529e5e1520ee2ac1671d4a79785483b8ab055c713a967935c4e798c5e15214f139e5e1521143b98b139e5e1520ee2b98b139e5e1520f953c4e79785a444c4e797855244c4ed726c4e7c26c505f1317c127926c4e60784d7139e5d635c4e796f14844c4e79785393b94f139e5e1520e32ad8b139e5e1520ee2818b139e5e1520ee2058b139e5e1520ee1b01471c4e79785483b8ab0480580d4b139e5e16296d521c768d4b1335d4b13a967944d4b139e604785a44500480) 0xd4a79785483b8ab0a40580 [] (bq 12 0x3529e5e1521143b98b529e5e1520ee2cd8b529e5e16911352b5e7935d4a79930d7529e5ee35d4a7926d4a60784d7529e5bc52113529e5e14e4ee53d4a797854838cab62d4a79785483b8810a80580))
noncomputable def U_18 : BT := (ns (bq 32 0x352c4de16911352c4ee635d4b13b5cd752c4e4c35d4b138c4d752d349b52c4c9b52c109b13981e135d4b13758d752c4dbc35d4b135e54844d4b13785393b94f52c4de1520e32ad8b52c4de1520ee2818b52c4de1520ee2058b52c4de1520ee1b05271d4b13785483b8ab145c7529e5e1520ee2ad8b52785483b8ab1485071d4b139e5e1520ee135c752c4e79520ee2ad8b52c4d483b8ab1484971d4b13b5d483b8ab109c752c4e7935d4b13785483b8ab0f5c752c4e79785483b98b52c4de1520ee1483671d4b139e5483b8ab0d1c752c4e79811e15218b52c4e79785483b82f71d4a79785483b8ab0ac0580) 0xd4b13931e1520ab1480580 [] (bq 9 0x352c4e79520ee2ac5b71d4b139e6047854f52c4e79784ee2ac5671d4b1326c4e79785483b8ab14dc752c4ea535d4b138c4d752c4e137854853d4b1378548450ee1480580))
noncomputable def U_19 : BT := (ns (bq 32 0x352c4e79785a453d4b139e5e1520ee1f5c752c4e799314853d4a797854835cab1e9c7529e5e1520ee2ac7871d4b139e5e1520ee1d1c752c4ee69e51352c4e79785483b87371d4b139e5e1520ee1b5c752c4e79811e15218b52c4e797854841d8b52cdb1335d4b13b9a7944d4b139e5f57854f52c4e79785a453d4b13a0cd752cd89b52cbc9b52c4c9b52c127935c4e79981e144d4b139e5bc5214f52c4e797853953d4b139e5e146cee62d4b369e5e13b8ab1b1c752c4e797854853d4b139e5e14e4ee1adc752c4e79785483b86971d4b13b5d483b8ab19dc752c4e79785483b98b52c4e79520ee2ac6071d4b139e5e1520ee17c0580) 0xd4a79785483b8ab1fc0580 [] (bq 9 0xd4a7926d4a60784d7529e5d635d4a796f14844d4a79785393b94f529e5e1520e32ad8b529e5e1520ee2808171d4b1326d4b049e5e1520ee1fc0580))
noncomputable def U_20 : BT := (ns (bq 32 0xd4a79785483b8ab265c752cd89b52c4e79785483b98b529e5e1520ee2ac9371d4b139e5e1520ee23dc752c4e79785483b88471d4b139e6047854862d4b139e5f57854f52c4e79785a453d4b13b98d752c4ed79e51352c4e799311352c4e798c51352c4e798b51352c4e9f35d4b1326d4b049e4d752c4c9b139e66035d4a7984de144d4b139e5d644d4b139e5bc44d4b139e5795214f52c4e79785393b98b52c4e797854838d8b529e64c35d4a79811e15214f529e5e169113529e64c35d4a798c4d7529e62d35d4ad7785483b8ab2040580) 0xd4b139e5e1520ee2640580 [] (bq 9 0x35217c4f049e4d7139e6607851352c4e796f14853d4b139e5e14e4ee281c752d349b52c4e79785483b98b529e5e1520ee2ac9d71d4b459e5e1520ee2640580))
noncomputable def U_21 : BT := (ns (bq 32 0xd4a79785483b8e062d4a79785483b8dd62d4b139e5e1520dc62d4a79785483b8db62d4b139e5e16914f529e64c35d4a79811e15214f529e5e169113529e5e16591352ae89b529e5e135d4a796f14844d4a79785393b94f529e5e1520e335d8b529e5e1520ee3598b52c4e79785483218b52c4e797851352c4e795e54831d8b52c4e79785a43098b52c4e799311352c4ebe7854853d4b13b5d483b8be2adc752c4e79785483b8a971d4b139e5e1520ee2a1c752c4e79785483b8a771d4b139e5e1520ee299c752c4e79785483b8a371d4b139e6047854862d4b139e5f57854f52c4e79785a453d4b139e63044d4b369e5e1520ee2800580) 0xd4b139e5e1520e02ac0580 [] (bq 9 0xd4b3626d4b139e4d752c4c9b139e6607851352c4e797591352c4e796f11352c4e795e54853d4b139e5e14e4e362d4b4d9e5e1520e02ac0580))
noncomputable def U_22 : BT := (ns (bq 32 0x352d149b52cd89b52cd49b6817d4b1326d485f13c127935d4b13981e144c4e79785d644d4b139e5bc44d4b139e57944c1279785484e54f52d349b52c4e797853853d4b139e5e14a54f52c4de15212153d4b13785a444d4b13785484814f52c4de15211853d4a7978548428ee62d4b139e5e1520ed62d4b139e5e1520eb62d4b139e5e1520ea62d4b139e5e1520e862d4b139e5f57854f52c4e79785a453d4b139e5e16754f52c4ee635d4b13b5e7944d4b139e64c44d4b139e64b44d4b139e631520e32ac0580) 0xd4b4d9e5e14e4ee2ac0580 [] (bq 9 0xd4a797857044d4a797855e5214f52c4e797854753d4b139e5e15194f52c4e797854353d4b139e5e15014f52c4e797853c53d4b13b967944d4b13b5de14e4ee2ac0580))
noncomputable def U_23 : BT := (ns (bq 32 0xc4f049e4d752c4e607591352d349b52c4e797551352c4e7974d1352cd89b52c4e797391352c4e7972d1352c4e797091352c4e796fd1352c4ed335d4b4d26d4b3626d4b1326d4b049e4d752c4c9b139e6606f11352c4e796e51352c4e796c91352c4e7969d13529e5e165913529e5e16451352c4e795f51352c4e795f11352c4e795ed1352c4e795e91352c4ed735d4b139e4d752c4e605e51352c4e795e11352c4e7935d4a7978577520ee2ac0580) 0xd4b139e5d6520ee2ac0580 [] (bq 9 0xd4a797ccd7529e5ee7851352c4e7977d1352c4e797711352c4e797691352c4e797611352c4e7975d1352c4ed735d4b13b59d6520ee2ac0580))
noncomputable def U_24 : BT := (ns (bq 32 0xc4ed426c4ebb26d4aba26d4ab026c4ea026d4a9f26d4a9526c4e8c26d4a7e9e4d752c4e7735d4b139d0d752c4e6e35d4b139b4d752c4e6735d4b4c26d4b3626da05f52c4c9b13c109b13a949b3617c4c5f049e66035d4b1396cd752c4e5735c4e60950d7529e64835d4a798f4d7529e62d35d4a798a0d7529e61635d4a79819e1520ee2ac0580) 0xc4ee39e5e1520ee2ac0580 [] (bq 9 0xcec5f33c4c9b52c449b52c389b52c289b52c249b52c189b6a17d4b049e5e1520ee2ac0580))
noncomputable def U_25 : BT := (ns (bq 32 0xd4b4d26d4b4c26d4b4b26d485f4dd289b52d1c9b52d149b52d109b52d0c9b5217d174226d4b4126d4b3a26d4b3926d4b3626d4b3526d4b3426d485f36ccc9b52cc89b52cbc9b52cb89b52ca49b52ca09b52c909b52c889b52c749b52c509b6117d5c5f5217d2b139e5e1520ee2ac0580) 0xd4b4f9e5e1520ee2ac0580 [] (bq 9 0xd4b13ae8d752c4eae35d4b13a7cd752c4e8335d4b13a00d752c4e7d35d4b139f0d752c4e7a35d4b519e5e1520ee2ac0580))
noncomputable def U_26 : BT := (ns (bq 32 0xd4b139e4d752c4e609311352c4e7992d1352c4e799291352c4e799251352c4e799211352c4e7990d1352c4e7935d4a799323d44d4b139e63b44d4b139e63944d4b139e4d752c4e608c51352c4e798c11352c4e798bd1352c4e798b91352c4e798b51352c4e798ad1352c4e7935d4a798c62844d4b139e62544d4b139e62244d4b139e62044d4b139e5ee44d4b139e5e444d4b3626d4b13b5cd752c4ed635d4b13b54d752c4c9b13b5ed435d4b13b4de1520ee2ac0580) 0xd4b369e64c520ee2ac0580 [] (bq 9 0xd4b13b30d752c4eca35d4b13b20d752c4ea79e51352c4ee635d4b13b5cd752c4ed535c4ed59e66044d4b139e652520ee2ac0580))
noncomputable def U_27 : BT := (ns (bq 32 0xd4b139e5e16714f52c4e797859653d4a79785a46454f52c4e797858353d4b139e5f544d4b139e5a45e54f52c4e797856653d4b139e5e15694f52c4e797855253d4b4d26d4b45c4cd752c4ee6b5d1352c4ed7a3d1352c4f0335d4b13c00d752c4ef935d4b13bb8d752c4ee735d4b13b98d752c4ee535d4b13b90d752c4c9b13b9ae335d4b13b88d752c4edf35d4b13b6cd752cd89b52c4ed735d4b13b58d752c4ed535d4b1326c4ed7b5279520ee2ac0580) 0xd4b139e5e1674ee2ac0580 [] (bq 9 0xd4b139e5f56f14f52c4e79785b653d4b4d26d4b4526d4b1326d4b049e4d752c4e607851352c4e796f1a453d4b139e5e1680ee2ac0580))
noncomputable def U_28 : BT := (ns (bq 32 0xd4b139e6046c94f52c4e79931af53d4b139e64c6914f52c4e797858a53d4b139e64c44d4b139e6045e54862d4b139e64c44d4b139e6047853962d4b139e5e16911462d4b139e5e15210762d4b139e5e15210062d4b139e5e1520fe62d4b139e5e1520f962d4b13b98d752c4ed79e51352c4e799311352c4e798c5f553d4b36b98d752c4edf35d4b36a3cd752c4e889e51352c4e799391352c4e797d91352cd89b52c4c9b52c127935d4b1326c4e79981f544d4b139e5f444d4a797d5f37854f52c4e797d5d653d4b139e5f5708ee2ac0580) 0xd4b139e6046f1482ac0580 [] (bq 9 0x352c4c9b52c127935d4b1326c4e799820444d4b139e6037854f52c4e799311352c4e799291352c4e79811d653d4b139e6436f1482ac0580))
noncomputable def U_29 : BT := (ns (bq 32 0x352c4e79785483b8b771d4b139e5e1520ee2cdc752c4e79785483b8ae71d4b139e5e1520ee2b1c752c4ebe9e51352c4e799311352c4e79811e16918b52d149b52cb31335d4b13b9a799314f52c4ee635d4b13b5e7944d4b139e64c44d4b139e6318114f52c4eb49e51352c4ed735d4b3626d4b139e4d752c4c9b139e6609311352c4e7992d1352c4e799291352c4e799251352c4e7990d13529e64c8f51352c4e798dd1352c4e798211352c4e798151352c4ed735d4b4d26d4b4526d4b369e604785482ac0580) 0xd4b139e5e1520ee3140580 [] (bq 9 0xd4b139e5e1521073b9c752c4e7984de15218b52c4e79785484518b52c4e7978548444e371d4a7984de15214f529e5e15211453d4a7978548438ee35dc752c4e79785483b8d371d4b139e5e1520ee3400580))
noncomputable def U_30 : BT := (ns (bq 32 0xd4b139e63144d4b139e62b44d4b139e6136f14f52c4e798c57653d4b139e5e15b54862d4b13a967944d4b139e63144d4b139e6137853962d4b13a96797854f52c4e79785484a58b52c4e797d5e153d4b139e5e16914f52c4ee635d4b13b5e7944d4b139e65244d4b139e64c44d4b139e63144d4b4d26d4b1326d4b049e4d752c4c9b139e6607851352c4e797591352c4e796f11352c4e795e54853d4b139e5e14e51462d4b139e5e15211262d4b139e5e15211162d4b139e5e15211062d4b139e5e15210e62d4b139e5e15210c62d4b139e5e15210a3b80580) 0xd4b13a96796f1483b80580 [] (bq 9 0xd4b3626d4b1d26d4b1326d4b049e4d752c4e6084d1352c4e798491352c4e798451352c4e79801e153d4b139e62f759483b80580))
noncomputable def U_31 : BT := (ns (bq 32 0x352c4ea135d4b1326c4ea5a80d752c4e9f35d4b13a60d752c4c9b52a969535d4b13a0e7944d4b13a84d713a949b13a86799811352c4e799491352c4e798cd1352cd89b52c4c9b52c127935c4e799823144d4b139e63044d4b139e62f44d4b139e62e44d4b139e62d44d4b139e62b44d4b139e4d7529e6318a11352c4e798891352c4e798791352c4e798651352c4e798591352c4e798551352c4e798511352c4ed735d4b4d9e613785483b80580) 0xd4b13a9279785483b80580 [] (bq 9 0x352c4e798c61353d4b13a968f44d4b13c00d752c4ef135d4b13b68d752c4ec635d4b3626d4b1326d4b04a9679785483b80580))
noncomputable def U_32 : BT := (ns (bq 32 0x352cd89b52c4c9b52c127935d4b1326c4e79981e144d4b139e5d644d4b139e5bc44d4b139e5795214f52c4e79785393b98b52c4e797854838d8b529e5e1520ee35cab71d4b139e5e1520ee281c752c4e79785483b98b529e5e1520ee2ac8171d4b139e5e1520ee1b1c752c4de1520ee2ac5271d4a79785483b8ab0a9c7139e5e1520ee2ac1401a0352c4e799321353d4b13a967944d4b139e631811e1521c752c4e79811e153d4b139e5e169148451c752c4ea59e51352c4e798cd1352c4e798c51352c4e7984df57858b52c4ea59e51352c4e798c51352c4e7984de16918b52c4ee635d4b13b5e7984d483b80580) 0xd4b459e5e1520ee2ac0680 [] (bq 1 0xd4b4d9e5e1520ee2ac0680))
noncomputable def U_33 : BT := (ns (bq 32 0xd4b139e5e1520ee2041481d4b139e5e1520ee2ac1381d4b139e5e1520ee2ac1281d4b139e5e1520ee2ac1181d4b139e5e1520ee2ac1081d4b139e5e1520ee2ac0f81d4b139e5e1520ee2ac0e81d4b139e5e145d4b139e5bc520ee2adcb52c4e79785483b8810360752c4e79785483b8ab0320752c4e79785483b8ab02e0752c4e79785483b8ab02a0752c4e79785483b8ab0260752c4e79785483b8ab0220752c4e797851752c4e796f1483b8ab00a0752c4e79785483b8ab0060752c4e79785483b8ab0000590d4b139e5e1520ee2ac0780d4b13a967944d4b139e63144d4b139e6137854862d4b139e5e1521143b9c752c4e799311352c4e79811e15218b52c4e797d5e153d4b139e5e16914f52c4ee635d4b13b5e7944d4b139e64c44d4b139e631520ee2ac0680) 0x352c4e797854838cab0500590 [] (ns (bq 32 0xd4b139e5e1520ee2ac2381d4b139e5e1520ee2ac2281d4b139e5e1520ee2ac2181d4b139e5e1520fe63d4b139e5e16915352c4e7a36d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b8810820752c4e79785483b8ab07e0752c4e797854854d4b139e5e14e4ee2ac1e81d4b139e5e1520ee2ac1d81d4b139e5e1520ee2ac1c81d4b139e5e1520ee2ac1b81d4b139e5e1520ee2ac1a81d4b139e5e1520ee2ac1981d4b139e5e1520ee2ac1881d4b139e5e1520ee2ac1781d4b139e5e1520ee2ac1681d4b139e5e1520ee2ac1581d4b139e5e1520f963d4b139e5e16915352c4e797855254d4b139f0db52c4e7936d4b13981e145d4b139e5bc5215352c4e79785393b8ab0500590) 0x352c4e79785483b86c0900590 [] (bq 7 0xd4b13981e145d4b139e5d645d4b139e5bc5215352c4e79785393b98f52c4e797854838cab72d4b139e5e1520ee281cb52c4e79785483b8810900590)))
noncomputable def U_34 : BT := (ns (ns (bq 32 0xd4b139e5e145d4b139e5bc520ee2ac4081d4b139e5e1520ee2ac3f81d4b139e5e1520ee2ac3d81d4b139e5e1520ee2adcb52c4e79785483b8520da0752c4e79785483b8ab0d20752c4e79785483b8ab0ce0752c4e79811e1520ee72d4b139e5e1520ee2ac2f81d4b139e5e1520ee2ac2c81d4b139e5e1520ee2ac2b81d4b139e5e1520ee2cdcb52c4e79785a454d4b139e5ee45d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b8810aa0752c4e79785483b8ab0a60752c4e79785483b8ab0a20752c4e79785483b8ab09e0752c4e79785483b8ab09a0752c4e79785483b8ab0960752c4ea59e51752c4e798c5e15218f52c4e7978548450ee72d4b139e5e16915352c4ed79e51752c4e79931483b8ab0900590) 0x352c4e797854838cab1040590 [] (bq 32 0xd4b139e6047855352c4e79785483b8ab15a0752c4e79785483b8ab1520752c4e7936d4b13981e1520ee2ac5381d4b13a9679785483b9cb52c4e79785a454d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b88114a0752c4e79785483b8ab1460752c4e79785483b8ab1420752c4e79785483b8ab13a0752c4e79785483b8ab1360752c4e79785483b8ab1260752c4e79785483b8ab11a0752c4e79785483b8ab1160752c4e79785483b8ab1120752c4e79785a454d4b139e5e1520ee2ac4381d4b139e5e16915352c4e797858354d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b88110a0752c4e79785483b8ab1040590)) 0x352c4e79785483b8ab16c0590 [] (ns (bq 32 0x352c4e797854841d8f52cdb139e5e154d4b139e5e16915352c4e7936d4b13981e145d4b139e5bc5215352c4e797853954d4b139e5e146cee63d4b139e5e1520e32adcb52c4e79785483b8811b20752c4e797854854d4b139e5e14e4ee2ac6b81d4b139e5e1520ee2adcb52c4e79785483b8811a60752c4e79785483b8ab1a20752c4e79785a454d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b88119e0752c4e7936d4b13981e1520ee2ac6681d4b139e5e1520ee2ac6581d4b139e5e1520ee2ac6481d4b139e5e1520ee2ac6381d4b139e5e1520ee2adcb52c4e79785483b88118a0752c4e79785483b8ab1820752c4e79785483b8ab17e0752c4e79785483b8ab1740590) 0x368d4b139e5e1520ee1b00590 [] (bq 6 0x352c4e79785483b8ab72d4b139e5e1520ee2047881d4b139e5e1520ee2ac7481d4b13b9a79785483b9cb52c4e79785483b8ab1ce0752c4e79785483b8ab1b40590)))
noncomputable def U_35 : BT := (ns (ns (bq 32 0xd4b139e5e15210c63d4b139e5e1520ee3b9cb52c4e79785483b8e372d4b139e5e1520ee35dcb52c4e79785483b8c272d4b139e5e1520ee2f9cb52c4e79785a454d4b13a7cdb52c4c9f52c127936d4b13980db529e6137851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b8a072d4b139e5e1520ee2048181d4b139e5e1520ee2adcb52c4e79785483b8811fe0752c4e79785a454d4b139e5e1520ee2ac7d81d4b139e5e1520ee2ac7c81d4b139e5e1520ee2ac7b81d4b139e5e16915352c4e797856654d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32adcb52c4e79785483b8811ea0752c4e79785483b8ab1e40590) 0x352c4e7978548450ee2040590 [] (bq 32 0x352cd89f52cb09f52c4f1336d4b13c10db52c4ee636d4b13b5cdb52c4ebe36d4b13a94db52c4e9f36d4b13a3cdb52c4e799e51752c4e799811752c4e799511752c4e799311752c4e798c51752c4e798b51752c4e798591752c4e7984d1752c4e798111752c4e797d51752c4e79785e154d4b139e5e17595352c4e79785bc54d4b139e5e16bd5352c4e79785a454d4b139e5e15e55352c4e797857654d4b139e5e15c55352c4e79785485218f52c4e79785484e58f52c4e79785484b98f52c4e797854846cee2040590)) 0x352cfb139e5e1520ee2040590 [] (ns (bq 32 0x352c4e79785483b8ab2a60752c4e79785483b8ab2a20752c4e79785483b8ab29e0771d4b139e5e1520ee72d4b139e5e1520ee2aca681d4b139e5e1520ee2aca381da352c4e79785483b9cb52c4e79785a454d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e32aca081d4b4dc4e79785483b9cb52c4e79785483b8ab2760752d17139e5e1520ee72d4b139e5e1520ee2ac9981d4b36c4e79785483b9cb52c4e79785483b8ab24e0752cb3139e5e1520ee72d4b139e5e1520ee2ac8f81d4b139e5e1520ee2ac8481de0637518dc4636a18da0636718d746352d489f52d349f52d17139e5e1520ee2040590) 0x378d4b139e5e1520ee2a40590 [] (bq 6 0xd4b139e5e16915352c4e7936d4b13981e145d4b139e5bc5215352c4e79785393b98f52c4e797854838cab2ac0590)))
noncomputable def U_36 : BT := (ns (ns (bq 32 0xd4b13981e145d4b139e5bc5215352c4e79785393b98f52c4e797854838cc272d4b139e5e15215352c4e79785393b98f52c4e797854838cc172d4b139e5e1520ee301cb52c4e79785483b8bf72d4b13afa7945d4b139e64c7854863d4b139e5e16915352c4e797855a54d4b13b5cdb52ca49f52c4e7936d4b13981e145d4b139e5bc5215352c4e797853954d4b137854846cee63d4b139e5e1520e363d4b139e5e1520d72f9cb52c4e7936d4b13981e1520ee63d4b139e5e1520e32f5cb52c4e79785483b8bc72d4b139e5e1520ee2edcb52c4e79785483b8b972d4b139e5e1520ee2ddcb52c4e79785483b8b572d4b139e5e1520ee2cdcb52c4e79785483b8ae2ac0590) 0x352c4e79785483b8c22ac0590 [] (bq 32 0x352c4e796f14854d4b139e5e14e4ee63d4b139e5e1520e338dcb52d37139e5e15218f52c4e79785483b8e072d4b139e5e1520ee375cb52c4e79785483b8dc72d4b139e5e1520ee36dcb52cb3139e5e154d4b139e5e16914863d4b139e5e16915352c4e797859654d4b13ae8db52c4e7936d4b13981e145d4b139e5bc5215352c4e79785393b98f52c4e797854838cd772d4b139e5e1520ee63d4b139e5e1520e3359cb52c4e79785483b8d572d4b139e5e1520ee351cb52c4e79785483b8d372d4b139e5e1520ee341cb52c4e79785483b8c872d4b139e5e1520ee31dcb52c4e79785483b8c672d4b139e5e1520ee315cb52c4e79785483b8c472d4b139e5e1520ee30dcb52c4e79785a45218f52c4e79785a43b8c22ac0590)) 0x352c4e60785483b8e32ac0590 [] (ns (bq 32 0x352c4ebe36d4b13af4db52c4ea536d4b13a3cdb52c4e799e51752c4e799811752c4e799511752c4e799311752c4e7992d1752c4e798c51752c4e7984d1752c4e798151752c4e798111752c4e797d51752c4e79785e154d4b139e5e17595352c4e79785bc54d4b139e5e16bd5352c4e79785a454d4b139e5e16755352c4e797857954d4b139e5e15d95352c4e79785485218f52c4e79785484e58f52c4e79785484b98f52c4e797854846d8f52c4e79785484518f52c4e79785484458f52c4e79785a454d4b139e5e16755352c4e7992d1752c4e79785483b8e32ac0590) 0x352c4ed79e5e1520e32ac0590 [] (bq 6 0x352cf89f52cd89f52cb09f52c4f1336d4b13c10db52c4ee69e5e1520e32ac0590)))
noncomputable def U_37 : BT := (ns (ns (bq 32 0x352c4e79785484458f52c4e79785484418f52c4e79785484398f52c4e79785484318f52c4e79785484298f52c4e797854841d8f52c4e79785484098f52c4e79785484058f52c4e79785484018f52c4e79785483f98f52c4e79785483e58f52c4e79785a454d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e4ee3b9cb75d4b139e5e15218f52c4e79785483b8ed72da352c4e797854863d4b139e5e1520ee3adcb71d4b139e5e15218f52c4e79785483b8ea72d7752c4e797854863d4b139e5e1520ee3a1cb7818dd4637118da8636818d746352d489f52d37139e5e1520e32ac0590) 0x352c4e7978548448ee2ac0590 [] (bq 32 0x352c4e796f14854d4b139e5e14e52e63d4b139e5e15215352c4e79785394b58f52c4ea59e5e154d4b139e5e15212963d4b139e5e15212463d4b139e5e15212163d4b139e5e16915352c4e797851752c4de1691484818f52c4e79785484718f52c4ee636d4b13a3e797855352c4e79785a454d4b4dc4cdb52c4e7936d4b13981e145d4b139e5bc5215352c4e797853954d4b139e5e14b91b63d4b139e4db52c4e607854854d4b139e5e14e51a63d4b139e5e15211863d4b139e5e15211763d4b139e5e15211663d4b139e5e16915352c4e7936d4b13981e145d4b139e5bc5215352c4e7978539450ee2ac0590)) 0x352c4e60785484b8ee2ac0590 [] (ns (bq 32 0xd4b13a38db52c4e799e51752c4e799811752c4e799511752c4e799311752c4e798c51752c4e7984d1752c4e798111752c4e797d91752c4e797d51752c4e79785e154d4b139e5e17595352c4e79785bc54d4b139e5e16bd5352c4e79785a454d4b139e5e16815352c4e797857954d4b139e5e15d95352c4e797857554d4b139e4db52c4e607851752c4e796f14854d4b139e5e14e53963d4b4dc4e797855352c4e79785484e18f52c4e79785484d18f52c4e79785484cd8f52c4e79785484c98f52c4e79785484bd8f52cdb139e5e154d4b139e5e16915352c4e79785484b8ee2ac0590) 0x352c4e8f9e5e14e4ee2ac0590 [] (bq 6 0xd4b13c10db52c4ee636d4b13b94db52c4ed736d4b13af8db52c4ea59e5e14e4ee2ac0590)))
noncomputable def U_38 : BT := (ns (ns (bq 32 0x352c4e797856654d4b139e5e15795352c4e797855d54d4b139e5e15715352c4e797855a54d4b139e5e15495352c4e7936d4b13981e145d4b139e5bc5214863de352c4e797855352c4e797854851d8f75d4b139e5e154d4b139e5e15214663dab52c4e797855352c4e797854850d8f68d4b139e5e154d4b139e5e15214063dc752c4e797855352c4e79785484f18f7818dd4637118da8636818d746352d489f52d349f52d149f52cf89f52cd89f52cd49f52cb3139e5e14e4ee2ac0590) 0x352c4e797856d520ee2ac0590 [] (bq 32 0xd4b139e5e169d5352c4e79785a654d4b139e4db52c4e607851752c4e796f1a454d4b139e5e16815352c4e797859d54d4b139e5e16715352c4e797859654d4b139e5e16495352c4e797859154d4b139e5e16295352c4e797858354d4b139e5e145d4b139e5bc5f55352c4e797857c54d4b139e5e15ed5352c4e797857a54d4b139e4db52c4e607851752c4e796f17954d4b139e5e15e15352c4e797857754d4b139e4db52c4e607851752c4e796f17654d4b139e5e15d55352c4e797857454d4b139e5e15cd5352c4e797857254d4b139e5e15c55352c4e7978570520ee2ac0590)) 0x352c4e79785aa520ee2ac0590 [] (ns (bq 32 0xd4b139e66045d4b139e65445d4b139e64c45d4b139e64345d4b139e63145d4b139e62b45d4b139e61345d4b139e60445d4b139e5f545d4b13b4cdb52d349f52c4c9f52c127936d4b13981e145d4b139e5d645d4b139e5bc6f15352c4e797851752c4e796f1b954d4b139e5e16e15352c4e79785b654d4b139e5e16c95352c4e79785b154d4b139e5e16c15352c4e7936d4b13981e145d4b139e5bc6bd5352c4e7936d4b13981e16b95352c4e79785ad54d4b139e5e145d4b139e5bc6b15352c4e79785ab520ee2ac0590) 0x352c4e799e5bc520ee2ac0590 [] (bq 6 0xd4b13b7cdb52c4ed736d4b13b4cdb52c4ebe36d4b13a94db52c4e8f9e5bc520ee2ac0590)))
noncomputable def U_39 : BT := (ns (ns (bq 32 0xda352c4e7945d4b139e5e17695352c4e79785d854d4b139e5e175d5352c4e7936d4b13981e17595352d37139e51752c4e79785d554d4b3ec4e7945d4b139e5e174d5352cdb139e51752c4e79785ce54d4b2cc4e7945d4b139e5e172d5352c4e797d51752c4e79785c254d4b139e5e16fd537818dd4637118dc0636a18da0635d18d4b5227d4b4d27d4b4527d4b3e27d4b3627d4b2c27d4b13c4cdb52c4f049e5bc520ee2ac0590) 0x352c4e79785dc520ee2ac0590 [] (bq 32 0xd4b139e4db52c4e6084d1752c4e798491752c4e798451752c4e798351752c4e7982d1752c4e798251752c4e798211752c4e798191752c4e798151752c4e7936d4b139820445d4b139e60345d4b139e60245d4b139e60045d4b139e5fd45d4b139e5fc45d4b139e5fb45d4b139e5f845d4b139e5f745d4b139e5f645d4b139e4db52c4e607d51752c4e797d11752c4e797cd1752c4e797bd1752c4e797b91752c4e797911752c4e7936d4b13981e17855378d4b139e51752c4e79785df520ee2ac0590)) 0x352c767984de1520ee2ac0590 [] (ns (bq 32 0xd4b139824c45d4b139e64b45d4b139e64a45d4b139e64945d4b139e64845d4b139e64345d4b139e63d45d4b139e63b45d4b139e63945d4b139e63745d4b139e63545d4b139e63445d4b139e63345d4b139e4db52c4e608c51752c4e798c11752c4e798bd1752c4e798b91752c4e798b51752c4e798ad1752c4e798a11752c4e798951752c4e798891752c4e798811752c4e798791752c4e798711752c4e7986d1752c4e798651752c4e7985d1752c4e798591752c4e798551752c4e79851e1520ee2ac0590) 0x352c4e79931e1520ee2ac0590 [] (bq 6 0x352c4e7936d4b139825445d4b139e4db52c4e6094d1752c4e799491752c4e79939e1520ee2ac0590)))
noncomputable def U_40 : BT := (ns (ns (bq 32 0x352c4e7999d177818dd4637118da8636818d746352d489f52d349f52d309f52d149f52cf89f52cd89f52cb09f52c4f1336d4b13c10db52c4ee636d4b13b5cdb52c4ed536d4b13af8db52c4ebc36d4b13a94db52c4ea136d4b13a3cdb52c4e8d36d4b1327c4f049e4db52c4e609811752c4e799751752c4e799711752c4e7996d1752c4e79965e1520ee2ac0590) 0x35dd4b1399de1520ee2ac0590 [] (bq 32 0xd4b13a98db52c4ea536d4b13a90db52c4ea136d4b13a80db52c4e9f36d4b13a60db52c4e9536d4b13a48db52c4e8f36d4b13a38db52c4e8d36d4b13a30db52c4e8b36d4b13a28db52c4e8836d4b13a10db52c4e8336d4b13a00db52c4e7e36d4b139f4db52c4e7c36d4b139e8db52c4e799e51778d4b1336d4b139e67745dc752c4cdb52c4e799d1176ad4b1336d4b139e66e45da352c4cdb52c4e799b5e1520ee2ac0590)) 0x352c4ea79e5e1520ee2ac0590 [] (ns (bq 32 0xd4b13bb8db52c4ee936d4b13b9cdb52c4ee636d4b13b94db52c4ee436d4b13b8cdb52c4ee236d4b13b7cdb52c4edb36d4b13b68db52c4ed736d4b13b58db52c4ed536d4b13b50db52c4ed336d4b13b30db52c4eca36d4b13b20db52c4ec636d4b13b04db52c4ebe36d4b13af4db52c4ebc36d4b13aecdb52c4eba36d4b13ad0db52c4eb036d4b13ab8db52c4eac36d4b13aacdb52c4eaa9e5e1520ee2ac0590) 0x352c4ef19e5e1520ee2ac0590 [] (bq 6 0xd4b13c18db52c4f0436d4b13c0cdb52c4f0036d4b13be4db52c4ef39e5e1520ee2ac0590)))
noncomputable def U_41 : BT := (ns (ns (bq 32 0x352cec9f52ce89f52ce49f52ce09f52cd89f52cd49f52cd09f52ccc9f52cc89f52cbc9f52cb89f52cb09f52cac9f52ca89f52ca49f52ca09f52c989f52c909f52c889f52c809f52c7c9f52c789f52c749f52c689f52c549f52c509f52c4f1336d4b13c44db71d489f52c4f0e36d4b13c28db68d4b099e5e1520ee2ac0590) 0x352cf3139e5e1520ee2ac0590 [] (bq 32 0x36418d84635f18d78635d18d70635b18d68635918d60635718d54635418d4b5227d4b5127d4b4f27d4b4d27d4b4c27d4b4b27d48634dd289f52d249f52d209f52d1c9f52d149f52d109f52d0c9f52d089f52d049f52d009f52cf89f52cf7139e5e1520ee2ac0590)) 0x365d4b139e5e1520ee2ac0590 [] (ns (bq 32 0x371d4b13b5e7954d4b13b56799815371d4b139e64c54d4b13b98db52c4ed79e51752c4e79931f554d4b4dc4ed745d4b4dc4ebe45d4b4dc4ea545d4b13b5e8f45d4b4dcb0db7a18de4637818ddc637618dd4637418dcc637218dc4637018dbc636e18db4636c18dac636a18da4636818d9c6366d4b139e5e1520ee2ac0590) 0x352c4e79785a45d8ee2ac0590 [] (bq 6 0x352c4e79785af54d4b139e5e16995352c4e79785a46918f52c4e79785a46718f52c4e79785a46458f52c4e79785a45e4ee2ac0590)))
noncomputable def U_42 : BT := (ns (bq 32 0x37118db0636a18da0635d18d4b5227d4b4d27d4b4527d4b3e27d4b3827d4b3627d4b2c27d4b13c4cdb52c4f0436d4b13be4db52c4ee636d4b13b5cdb52c4ec136d4b13af8db52c4ea536d4b13a3cdb52c4e799e51752c4e799811752c4e799511752c4e799311752c4e798c51752c4e7984d1752c4e798111752c4e797d51752c4e79785e154d4b139e5e17595352c4e79785bc690ee2ac0590) 0x375d4b139e5e1690ee2ac0590 [] (ns (bq 32 0x352c4e79785483b8ab19e0752c4e79785483b8ab14a0752c4e79785483b8ab10a0752c4e79785483b8ab0aa0752c4e79785483b8ab0920752c4e79785483b8ab0820752c4e79785483b8ab0500690da352c4ea59e55352c4ea19e66054da352c4e798c5e163d4b139e62f785d663d4b13a967978576521cb52c4e797856d5211b72da352c4cdb52c4ea59e51752c4e798111752c4e797d5e1521143ba0752c4e7978548444ee38e0752c4e79785483b8d02fa0752cb313afa7954d4b13ad2799515352cb3139e64c7858f52c4e7990de16f18f52c4ebe9e51752c4e79931e16914872d4b139e5e16294846dcb52c4e79785a45211472d4b36c4ee645d4b36c4e8f9e55352c4e889e6547858f52c4edf9e5e16f18f78d4b139e5e1690ee2ac0590) 0x352c4e79785483b8ab1b00690 [] (bq 6 0x352c4e79785483b8c272d4b139e5e1520ee2f9cb52c4e79785483b8ab2ae0752c4e79785483b8ab2820752c4e79785483b8ab2060752c4e79785483b8ab1e80690)))
noncomputable def U_43 : BT := (bq 32 0xd4b3e27d4b3627d4b2c27d4b13c4cdb52c4f0436d4b13b98db52c4ed736d4b13af8db52c4ea536d4b13a3cdb52c4e799e51752c4e799811752c4e799511752c4e799311752c4e798c51752c4e7984d1752c4e798111752c4e797d51752c4e79785e154d4b139e5e17595352c4e79785bc54d4b139e5e16bd5352c4e79785a454d4b139e5e15e55352c4e797857654d4b139e5e15214863d4b139e5e15213963d4b139e5e15212e63d4b139e5e15211b63d4b139e5e15211463d4b139e5e1520ee3b9cb52c4e79785483b8e32ac0690)
noncomputable def U_44 : BT := (bq 8 0x37818dd4637118da8636818d746352d489f52d37139e5e1520ee2ac0690)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0x352c4e8b7858a2ac0370 [] U_1) 0x3339e5e13b8ab1b00470 [] (ns U_2 0x352ae9bc520ee2ac0470 [] (ns U_3 0x352ae9e1690ee2ac0470 [] U_4))) 0x352cda79785293b80470 [] (ns (ns U_5 0x3139e6607854841c0470 [] (ns U_6 0xd4b139e622520ee0900480 [] U_7)) 0xd4a79845e1520ee2040480 [] (ns U_8 0xd4b139e5e1520ee27c0480 [] (ns U_9 0xd2b139e5e1520e32ac0480 [] U_10)))) 0xd4b13b4dbc4e4ee2ac0480 [] (ns (ns (ns U_11 0xd4b139e5c0520ee2ac0480 [] U_12) 0xd4b139ede1520ee2ac0480 [] (ns U_13 0xd4b139e5e1658ee2ac0480 [] (ns U_14 0xd4b139e5e14e5062ac0480 [] U_15))) 0xd4b13b02b49e5e12ac0480 [] (ns (ns U_16 0xd4b139e5f5785a44500480 [] (ns U_17 0xd4a7984de1520ee0a80580 [] U_18)) 0xd4b139e5e1520ab16c0580 [] (ns U_19 0xd4a9f785483b8ab2040580 [] (ns U_20 0xd4b139e5e1520ee2800580 [] U_21))))) 0xd4b13b5de1520e32ac0580 [] (ns (ns (ns (ns U_22 0xd4a7978571520ee2ac0580 [] U_23) 0xd4b137f1e1520ee2ac0580 [] (ns U_24 0xd0b139e5e1520ee2ac0580 [] (ns U_25 0xd4b4daf9e1520ee2ac0580 [] U_26))) 0xd4b13b4e79520ee2ac0580 [] (ns (ns U_27 0xd4b13b7e796f0ee2ac0580 [] (ns U_28 0xd4b229e604785482ac0580 [] U_29)) 0xd4a79785484510a3b80580 [] (ns U_30 0xd4b459e613785483b80580 [] (ns U_31 0xd4b139e64c84d483b80580 [] U_32)))) 0xd4b13b5de1520ee2ac0680 [] (ns (ns (ns U_33 0x352c4e79785483b8ab0900590 [] (ns U_34 0x352c4e797854838cab1e40590 [] U_35)) 0x352c4e79785483b8ac2ac0590 [] (ns U_36 0x352d17139e5e1520e32ac0590 [] (ns U_37 0x352c4f139e5e14e4ee2ac0590 [] U_38))) 0x352c4ee69e5bc520ee2ac0590 [] (ns (ns U_39 0x352c4e7995de1520ee2ac0590 [] (ns U_40 0x352c4f099e5e1520ee2ac0590 [] U_41)) 0x352c4e79785b6690ee2ac0590 [] (ns U_42 0x352c4e79785483b8d72ac0690 [] (ns U_43 0x352d17139e5e1520ee2ac0690 [] U_44))))))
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
theorem s_0 : P_ (up (sk 0x352c4e8b7858a2ac0370)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x3339e5e13b8ab1b00470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x352ae9bc520ee2ac0470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x352ae9e1690ee2ac0470)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x352cda79785293b80470)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x3139e6607854841c0470)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0xd4b139e622520ee0900480)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0xd4a79845e1520ee2040480)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0xd4b139e5e1520ee27c0480)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0xd2b139e5e1520e32ac0480)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0xd4b13b4dbc4e4ee2ac0480)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0xd4b139e5c0520ee2ac0480)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0xd4b139ede1520ee2ac0480)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0xd4b139e5e1658ee2ac0480)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0xd4b139e5e14e5062ac0480)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0xd4b13b02b49e5e12ac0480)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0xd4b139e5f5785a44500480)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0xd4a7984de1520ee0a80580)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0xd4b139e5e1520ab16c0580)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xd4a9f785483b8ab2040580)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xd4b139e5e1520ee2800580)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0xd4b13b5de1520e32ac0580)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0xd4a7978571520ee2ac0580)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0xd4b137f1e1520ee2ac0580)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0xd0b139e5e1520ee2ac0580)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0xd4b4daf9e1520ee2ac0580)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0xd4b13b4e79520ee2ac0580)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0xd4b13b7e796f0ee2ac0580)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0xd4b229e604785482ac0580)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0xd4a79785484510a3b80580)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0xd4b459e613785483b80580)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0xd4b139e64c84d483b80580)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0xd4b13b5de1520ee2ac0680)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0x352c4e79785483b8ab0900590)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0x352c4e797854838cab1e40590)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0x352c4e79785483b8ac2ac0590)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0x352d17139e5e1520e32ac0590)) [] = true := by decide +kernel
theorem s_37 : P_ (up (sk 0x352c4f139e5e14e4ee2ac0590)) [] = true := by decide +kernel
theorem s_38 : P_ (up (sk 0x352c4ee69e5bc520ee2ac0590)) [] = true := by decide +kernel
theorem s_39 : P_ (up (sk 0x352c4e7995de1520ee2ac0590)) [] = true := by decide +kernel
theorem s_40 : P_ (up (sk 0x352c4f099e5e1520ee2ac0590)) [] = true := by decide +kernel
theorem s_41 : P_ (up (sk 0x352c4e79785b6690ee2ac0590)) [] = true := by decide +kernel
theorem s_42 : P_ (up (sk 0x352c4e79785483b8d72ac0690)) [] = true := by decide +kernel
theorem s_43 : P_ (up (sk 0x352d17139e5e1520ee2ac0690)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4))) s_4 (allB_nd (allB_nd c_5 s_5 (allB_nd c_6 s_6 c_7)) s_7 (allB_nd c_8 s_8 (allB_nd c_9 s_9 c_10)))) s_10 (allB_nd (allB_nd (allB_nd c_11 s_11 c_12) s_12 (allB_nd c_13 s_13 (allB_nd c_14 s_14 c_15))) s_15 (allB_nd (allB_nd c_16 s_16 (allB_nd c_17 s_17 c_18)) s_18 (allB_nd c_19 s_19 (allB_nd c_20 s_20 c_21))))) s_21 (allB_nd (allB_nd (allB_nd (allB_nd c_22 s_22 c_23) s_23 (allB_nd c_24 s_24 (allB_nd c_25 s_25 c_26))) s_26 (allB_nd (allB_nd c_27 s_27 (allB_nd c_28 s_28 c_29)) s_29 (allB_nd c_30 s_30 (allB_nd c_31 s_31 c_32)))) s_32 (allB_nd (allB_nd (allB_nd c_33 s_33 (allB_nd c_34 s_34 c_35)) s_35 (allB_nd c_36 s_36 (allB_nd c_37 s_37 c_38))) s_38 (allB_nd (allB_nd c_39 s_39 (allB_nd c_40 s_40 c_41)) s_41 (allB_nd c_42 s_42 (allB_nd c_43 s_43 c_44))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [13, 15]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_103840__k10_aux

theorem PEqualNP.Outside.V_meta_103840__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103840__k10_aux.upper, PEqualNP.Outside.V_meta_103840__k10_aux.lower⟩
