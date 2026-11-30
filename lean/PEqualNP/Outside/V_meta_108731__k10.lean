import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108731__k10_aux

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

noncomputable def L_ : List ℕ := [20,21,27,28,29,31,33,42,45,48,49,54,56,57,59,60,61,62,68,71,78,80,81,84,94,96,97,109,113,114,117,125]
noncomputable def M_ : ℕ := 4294967295
noncomputable def Y_ : ℕ := 4291018928
noncomputable def XS_ : List ℕ := [3695797622,555370660,3382675771,2299785660,4058250815,4261674944,4294705152]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000,0x2000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000000000010000000000000002000000000000000400000000000000080000000),(0x100000000000000030000000000000007000000000000000f000000000000000f000000000000000f000000000000004f000000000000004f000000000000014f000000000000034f000000000000074e0000000000000f4c0000000000001f480000000000003f400000000000003f510000000000003f730000000000003f370000000000003fbf0000000000043eae00000000000c3c8c00000000001c38c800000000003c304000000000003c215000000000003c037000000000003c473100000000003ccfb200000000003ddeb500000000003ffcbb00000000003bb8a6000000000033309c00000000002220e800000000,0xffffffff),(0x20,0x7c0),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f),(0x20,0x1f)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,4291018928),(1,4291018928),(2,4291018928),(3,4291018928),(6,4291018928),(8,4291018928),(9,4291018928),(10,4291018928),(11,4291018928),(12,4291018928),(13,4291018928),(18,4291018928),(19,4291018928),(20,4291018928),(21,4291018928)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffffffffcfffffffbfffffff6ffffffe4ffffffc0ffffffbfffffff7fffffff3ffffffebffffffe3ffffffe00fffff9bffffff9bcfffff7fcfffff5fefffff5fcfffff1fcfffff1bcfffff1b8fffff1b4fffff180fffff0bcfffff03cffffed7fffffc9bfffffc8bfffffc1bcffffc0bcffff8f7bffff893bffff8900ffff883bffff8800ffff8138ffff8038ffff6df6fffe9a89fffe4ee7fffe48bffffe48a4fffe48a0fffe4880fffe4824fffe4800fffe40a4fffe40a0fffe4080fffe4024fffe0820fffe0020fffdb75bfffd6576fffd6540fffd6436fffd6134fffd0132fffd0032fffc76c4fffc4084fffc4080fffc4024fffc4000fffc0e43fffc01c0fffc0080fffc003ffffc0020fffc0000fffbfffffffa48a4fff80000fff7bfdbfff40000fff3fffffff3f1bcfff00000ffebffffffe80000ffe7ff7fffe40000ffe3ffffffe3ffc0ffe3febfffe3fe3fffe3f1bcffe248a4ffe00000ffdfffffffdffff6ffdf893bffdd6576ffdc0000ffb7ffc9ff9fffffff9ffffbff9fffc0ff9ff1bcff9ff1b8ff9fc9bbff9f8f7bff9f893bff9e48a4ff9e48a0ff9c0000ff9a48a4ff83fffbff83ffc0ff83c8bbff83883bff800000ff5f6df6ff5bfffeff5bfff6ff5bf1bcff5bf1b4ff5b6df6ff5a48a4ff596576ff4bfff6ff43fff6ff1bfffcff1bffe4ff1bffe0ff1bffc0ff1bf1bcff1a48a4ff180000ff13fffcff13fff8ff13ffe4ff13ffc0ff13f5fcff13f1bcff1248a4ff1240a4ff100000ff03fffcff03ffe4ff03ffe0ff03ffc0feefffc3feedbf5bfeed6f77feec0000fee7ffdbfee5f7dffee40000fe6977f6fe63ffc4fe5ffff6fe4bfff6fe4bfff4fe4bfff2fe4bffc0fe4bff76fe4bfe36fe4bf5f6fe4bf1b4fe4bed76fe4b8932fe4b6df6fe4a48a4fe4977f6fe496f76fe496576fe480000fe43fff6fe43fff2fe43ffd2fe43ffc0fe43f1b4fe416436fe1fffc0fe0bfff2fe0bffe4fe03fffffe03fff4fe03fff2fe03fff0fe03ffc3fe03ffc0fe03ff80fe03fe80fe03fe00fe03f980fe03f5c0fe03f180fe03c980fe03c880fe038900fe024880fe024080fe01f7c0fe016540fe000000fdffff7ffdfbfffffdfbf1bcfdfa48a4fdebff7ffdebfe3ffde96576fde80000fde3ff7ffde3fe3ffddfedfffddf893bfddf6df6fdde48a4fddd6576fd5bfff6fd5bfdfefd5bfdf6fd5bf1bcfd5bedf6fd5b6df6fd5b6d76fd5b6cb6fd5b6c36fd5b69b4fd5b65f6fd5b61b4fd5b49b6fd5b48b6fd5b0932fd5a48b6fd5a48a4fd596576fd580000fd4bff76fd4b6df6fd4b6d76fd496576fd436df6fd1b6de4fd1a48a4fc4bfff6fc4bff76fc4bfdf6fc4bedf6fc4b6df6fc4b6d76fc4a4880fc496d76fc4965f6fc496576fc03ff40fc036dc0fc024880f9ffffbff9ffff3ff9fffe3ff9fff1bcf9ff893bf9fe48a4f9fc0000f9fbffbff9fbf1bcf9fa48a4f9f3ffbff9f3ff3ff9f3fe3ff9f3f1bcf9f248a4f9f00000f9ebff3ff9e3ffbff9e3ff3ff9e3fe3ff99fff3bf99f893bf95b6db6f95b6d36f9536db6f913ffbcf913f1bcf84bff36f843ffb6f843f1b4f803ff80f803ff00f7effe7ff7e3fefff7e3fe7ff7e3fe3ff7e3f6fcf7e3f0bcf603fec0f5e3fe7ff3f7febff3e3febff1fffe3ff1fbfebff1fbfe3ff1fbf0bcf1fbc8bff1fa48a4f1f80000f1f3febff1f3c0bcf1f240a4f1ebfe3ff1e3fffff1e3fefff1e3febff1e3fe7ff1e3fe3ff1e3fe3cf1e3fe3bf1e3fe36f1e3fe24f1e3fe00f1e3f83ff1e3f83cf1e3f43ef1e3f0bcf1e3f03cf1e3ec3ff1e3c8bbf1e3c83ff1e3be1bf1e38e3bf1e3883bf1e38038f1e36c36f1e24880f1e24824f1e1b61bf1e16436f1e00000f1dbc8bff1c3fe3ff1c3fe36f1c3ec3ff1c3c8bbf1c3883bf1a3fe09f183fe3bf183883bf15bfeb6f15b6cb6f15b48b6f15a48a4f1596436f143fe36f1436c36f1416436f11bfea4f11a48a4f103fe3cf103fe24f04bfeb6f043fe36f0436cb6f0436c36f0416436f003fe80f003fe00f0024880f0000000ebbf9bbbe99ff9bfe99ff1bce99fc9bfe99fc9bce99fc9bbe99fc980e99fc93fe99fc93be99fc8bfe99fc8bbe99fc1bce99fc1b8e99f89bbe99f893be99e48a4e99e4880e99c0000e91bc9a4e91b49b6e91a48a4e803c980e803c900e8024880e19bc8bfe19bc8bbe19bc0bce19b883be19a48a4e183c8bbe183c83fe183c83be183c0b8e183883be11bc8a4e11b48b6e003c880e003c800dfffbf7bdffdb77fdff7f7ffdff7f1bcdfe7bf7bdf13f7fcdefdb7dbdeedf77fdee7ffffdee5b75bdee40000de5d65f6de5d6576de4d6576de49f776de4965f6de41b752de03ffc0de03f7c0de01b740ddfd657fdddffdffdddff1bcdddfed7fdddfed76dddf8d7bdddf893bdddf6d76dddd6576dddc0000ddcbed7fddcb883bddc96576dd9fed7bdd9f893bdd5bf5fedd5bf5fcdd5bf5f6dd5bf1bcdd5bed76dd5be57edd5b6df6dd5b6d76dd5b65f6dd5b6576dd5a40a4dd596576dd580000dd4bf57edd4b6d76dd4b6576dd496576dd1bf5fcdd13f5fcdd13f1bcdccd6d77dc5d6576dc5965f6dc4bffffdc4bfff6dc4bfdf6dc4bf5f6dc4bf576dc4bf1b4dc4bed76dc4be576dc4b6df6dc4b6d76dc4b65f6dc4977f6dc4975f6dc496f77dc4965f6dc496576dc496574dc496572dc496540dc496536dc496436dc496136dc496134dc496034dc494136dc492576dc492572dc492552dc490572dc490132dc490130dc490032dc484024dc480036dc480000dc416576dc416556dc416552dc416436dc412572dc412552dc096572dc096564dc03f5c0dc03ed40dc016574dc016540dc000000d9dfed3fd9df893bd9dd6436d953f5bed953f1bcd9516436d913f5bcd8496536d8496436d8490132d843f5b6d843ed36d8416536d8416436d8416134d4496476d4416476d1e3f63fd1e3be3bd1e1b63fd1c3fc3fd1c3ec3fd1c3ec36d1c38c3bd1c3883bd1c16436d15b6c36d15364b6d143f43ed1436c36d1436436d1416436d0e1b61bd0496436d043f436d043ec36d0416576d0416436d0416034d0412412d0410032d0400000d0016400cf9f89fbcf9f897bcf9f893bcf9f81f8cf9f81b8cd9f897bcb9f89bbc9ff893fc99fffffc99ff9bfc99ff9bbc99ff93fc99ff1bcc99fe93fc99fc9bfc99fc9bbc99fc93fc99fc93bc99f8f7bc99f89fbc99f89bbc99f893bc99f8938c99f8932c99f8920c99f8900c99f883bc99f813ac99f8138c99f8038c99e48a4c99e40a4c99e0820c99d813bc99d0132c99c0000c99b893bc997813bc993f9bfc993f1bcc993893bc993883bc9938138c98b893bc98b883bc987893bc983893bc983883bc91bf1bec91bf1bcc91b8920c91b813ac91b0932c913f9bcc913f1bcc9138938c88d813bc887893bc885811bc8490136c80b8932c8096136c8094136c8090132c8080000c803f980c8038900c8010100c8000000c1e3883fc19f883bc19b883bc197883bc193c8bfc193883bc18f883bc18b883bc183f83fc183f03cc183c8bbc183893bc183883bc1838038c1800000c0038800c0010032bf7ff7fcbf73f7fcbf73f1bcbf13f7fcbe43f7f4be03f7c0b973f7bcb763f6fcabb7fbbdabb7f1bcab33f3bca91bf9bca91bf9a4a91bf1bca91bc9bca91b69b4a91a48a4a9180000a913f9bca913f1bca9124880a803f980a803c980a8024880a11bf8bca11bc8bca11a48a4a103f83c9f77f7fc9f73f7fc9d53f5fc9c4165748f1ff1fc8f1ff1bc8f1f81f88f17f1fc8f13f1fc8e03f1c08d1bf1fc8bb7f3bd8b17f1bc89fff1bf89fff1bc89b7f1bd899f813b899789398973f1bc891ff1bc891bf9bc891bf1bc891bc13c891b89388913ffff8913f7fc8913f1fc8913f1bc8913f1b88913f1b48913f1a48913f1808913f13c8913f0bc8913f03c8913e1bc8913e13c8913c1bc8913c1b88913c13c8913c0bc8913b198891391b8891381b88913813889138038891361b4891240a48912408089116134891000008903f1bc8903f1b88903f13c8903e13c88496136880961348803f1bc8803f1b48803f1b08803f1988803f18088038100880240808801b1188801613488016100880101308800000081e3f03f8113f0bc8113c0bc811240a48103f1bc8103f0bc8103f03c8103c0b88103c03c81038038810000008003f000800160347efc7fc77efc0fc37efc000077fe9ecb77fe4eff77fe4ee777fe48a477fc0e7f771a4ee476efffff76ee4ec376ec7ec776ec3e4376ec0e4376ec00007603ffc076024ec076000e40755a4cf6755a4ce671fa4ea770e00e03619e48a756e40643544965765448047654480442408f893b408c0803408008033e7c77c437fc76ff37f6fecd377a7ee4377a4ee4377a48a43663ffff36607ec7366076c43660408436600640366000003603ffc03602fec0360076c0306076042fbe9bc92f1e49e42f1e48a42e1e49c0271e48e4271a48e423fe9abf23bedaad23be4aa523be48a423b7ffff23b69a8923b40000231e48a422a40a01222012802202da8022029a8021fe48bf21fe48a721fe48a421fa48bf21be48ad21a29a09219ec8ad219e48bf217a48a4215a48b6211e48a4211bffff211a4ee7211a48bf211a48bc211a48a4211a48a0211a4880211a4824211a40a4211a4080211a0820211840a4211840842118402421180000211248a4211248a02112488421124880211240a421120880210a48a4210a4824210248a4210248a0210248802102482421000000204a48b6201a488020184084200a48a4200a48a0200a4880200a40a420084884200840a420080800200248a4200248842002488020024800200240802000408420004080200000001e64374017fc367f166036401448647614416576144064440ffc01ff0e1fffff0e1c41e40e1c0fc30e1c01c00e1c00000e0401400e03ffc00e0001c00c4801760c080140081c01000813f1bc08100180060c0040060000c002a492090214008001ffffff01fe40bf01fc003f01fc000001e3fe3f01e0003f01b40009019f893b019c003b0197893b01968809015a40b601580036011a48a4011a48a0011a4824011a40a4011a082001180024011800000113f1bc011290bc01129088011248a4011240bc011240a4011240a001124080011200200110003c01100000010240a4010240240102082000ec000300e4001b006000040049657600484036004800360040003600400012001c0000001a48a4001840a400180080000a48a4000a40a40008402400080020000800000003ffff0003ffc00003fe3f0003f1bc0003893b00029a89000248a400024880000240a400024080000208000001b77f0001b75b00016576000076c40000708400004084000040240000400000000e43000001c00000003f000000090000000800000007000000060000000500000004000000030000000200000000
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
noncomputable def U_0 : BT := (ns (ns (bq 32 0xe1b23910cf86c8e4233e1b5224dcf3324e1b235551942e1b23554fa1bd4786c55ac33e1b156ad5442e1b21555190e14786c8d554641551e1b239111900d43b8e1b239110786c56416b107b8e832332ee3a2c855541e1b339114f41e1b5ec8ccb86d488f73ccc8f86c8e4432e1b2355ccb9bc8c8f9dc85554650786c8e443e90786d83233b50786c8e4432e1b23554e841e1b1f554cb865554c1bc0250e1b1f910c786c8e4131e1a445300140) 0xe1a976454c1bc0360 [] (ns (bq 32 0xe1b159a4cf73c55f233e1b15778cf86c55c533e1b156b1553b54786c56446b10b86c55ac554e851e1b33911192f147b8e1b2133e1b1fc54cf86c56b333e1b0f6ad5542e1b0f6b0cf86c3dab5510b86c55555310b865554b4c50b86c8e4433e1b226e4cf86c889386c85554650b86c8d554610b86c8d554010b86c567a33e1b156e4fa24d4786c8d554649251e1b23555192454786c55ac33e1b156ad5423d4786c8d554647f51e1b1fa5d9142ee386c8d5542e1b335554f1bc0360) 0xe1b159c1553b40360 [] (bq 32 0xe1b1599e4442e1b339123242e1b159eccf86c8c9373c56447c90b86c56447790b86c56447150ba2e5b1533e1b159d0cf9dc55f26e50b86d7b1533e1b2324e1b15911ac42e6f2324e7721a5ccf86c8e446450b86c55ac55d0ba0e1b2333e8b86c84cf86c8f0b33e1b0b9a4cf86c8e4433e1b238f4cf9dc55d933e6f1524e1b0d6b1554654786c55ac5550c51e1b60cce9742e1b157c9b942e1b60c55ac42dcf157c99142e1b23c55553b40360))) 0xe1b159a2444640360 [] (ns (bq 32 0x386c56c39110b86c5697905f251ee3a2c55f26e547b8e1b15911ac51ee3a0c8ccfb8e8b2133e1b2cc2e9742e6f1524e80579bc3e8d33e7715a19f242e6f0fa5deb645479bc5493a015e6f0fa5df26294786c569e33ebb15a01f242ee3a2c55d942ee3a024ebb86c54cf86c56476b15551e1b15911f253d4786ddf67ccd0b86d7b33a5d0b86cceaf33e1b23a665c42e1b60c8e4942e1b79ccccf86c8f1533e1b23a5ccf86c567033e1b159a6444640360) 0xe1b15a66557c80360 [] (ns (bq 32 0x3a2c55f25690b86c863233dd0576415d8c5761c55f233e8b15778cfa2c55d933e8b15714cfa215e80579dc55ac5551951e1b33a5d914394786a5e5b7c90851e1a97971f23e94786a5e5e7c8f951e1b156b1553b547a2c563033dd3157c99142e8b157c97b42e8b156b1553a547a2c55ac554d551e8b157c9553354786cb31533e1b15bb0cf86c3deb5550b86c3df25510b86cce4433e1b215551924d4786c55f25508f51e1b23555191bc0460e1b15a3a5c7c80360) 0xe8b157c97a4640460 [] (bq 15 0xe8b157c95550d47a2c55f25553051e8b157c95547d4786cce9933e1adca5e5c42e1b3324e1adca5e5942e1b60cce4942e1a97971fb42e8b157c9b942e1b15911ac42e1b33a5d9542e6c578ccce9733e1b33911914640460))))
noncomputable def U_1 : BT := (ns (ns (bq 32 0xe1b21a5d9143e1b23c54d386c567034e1b159a4d373c55f234e1b15778d386c55d934e1b15714d386c55b334e1b156b1554654b86c569787d0f86c55f26f10f86c55ac5550852dcf157c99143e1b156b1553a54b86c55ac554e60e18786c5555464930a58786c5555464930a18786c55ac5549306d8786c55ac555190618786c568d7c99152e1b15a5df26294b86c8e976450f86c55ac555190540470e8b156b1554640560e1b15a5e557c947a0c568d33e8b15a18cf86a364c7c99151e1a97931f262947a2c55f26455851e1b1591df25540460) 0x386c55f26e5190e00470 [] (ns (bq 32 0xe1b156b1554644461e1b15a35f26454b86c56977c98a52e1b156b1554644161e1b156b1554643a61e1b2cc569743e1b33c54d386c56f2a350f86c568d8410f86c549786c3e8d34e1b15a19f243e1b0fa5cd386c568d7ad0f86c568d6b10f86c568d6ad9152e1b33c54d386c56f2a5d0f86c56978410f86c549786c3e9734e1b15a35f243e1b15a5deb43e1b15a5dac6294b86c56977c98952e1b15a5df25f14b86c56c334e1b15a35f243ee386c55ac5554b86c569734e1b15a35f25514b86c55f25554f0e00470) 0x386c5697645191180470 [] (bq 32 0xe1b5225dcf3325e1b23a5d9143e1b79cccd386c8f1534e1b23a5cd386c567034e1b159a4d386c566834e1b1599cd386cce3234e1b2325dcf157c8d386c55de34e1b15714d386c8c9786c55ac34e1b23645554654b86c8e97644fa52e1b33555192f14b86c8d55464931bd8786c549786c3e8d7c90f86c3e977ad9152e1b1525e1b0fa5df26286d61e1b15a35f26454b86c56977c98a52e1b157c95553d4b86c55ac555191b18786c55f2554ed1a58786c5555464931940470))) 0x386c8e99645191bc0470 [] (ns (bq 32 0xe1b157c95553c8461dcf157c8d386c55de34e1b156b1554648061e1b156b1554647f61e1b15a5d914647b61e1b156b1554647961e1b2cc56976454b86c566934e1b156b1554647861e1b2cc56976447561e1b23c54d386c55ac555191c58786c5697955f252e1b45cccd3b8e1b2334e1b2cc569743e1b19a5e1843e1b15a38d386c3e8d7c90f86c3e977ad9152e1b0fa5df26294b86c56c37c90fb8e1b156b15552e1b33a5d9143e1b157c95553d4b86c8e979710f86c55f26e50f86c564434e1b15909ac43e1b76cccd386cceaf645191bc0470) 0x386c56c37c9552100470 [] (ns (bq 32 0xe1b157c9542f09361e1b23a5d9143e1b156b1554649261e1b23a5d9143e1b156b1554649161e1b2cc569743e1b33c54d386c56f234e1b15bb68d43e1b1525e1b0fa35f243e1b0fa5cd386c568d7ad0f86c568d6b10f86c568d6ad9152e1b33c54d386c56f234e1b15bb69743e1b1525e1b0fa5cd386c568d7c90f86c56977ad0f86c56976b18a52e1b15a35f243ee386c55ac5554b86c569734e1b15a35f25514b86c55ac5551923d8786c55c534e1b156b1554648861e1b15a35f26454b86c56977c97c2100470) 0x386c55ac554ed24c0470 [] (bq 17 0x386c55ac5550f52dcf157c8d386c55de34e1b156b1554054b86c55ac5550052e1b70c569743e1b15a5e2143dbb15a5cd386c567e34e1b156f19143e1b23c54d386c566934e1b156b1553e94b86c8d55464f752e1b156e5193cd4b73c55f26450f86c55ac554ee24c0470))))
noncomputable def U_2 : BT := (ns (ns (bq 32 0xe1b1576cd386c55da34e1b2125e1b15764d386c55c734e1b15718d386c55c534e1b15710d386c55c334e1b15704d386c55b834e1b156d0d386c55b334e1b156c8d386c55af34e1b156b8d386c55ad34e1b5f25e1b3f25e1b2025e1b1825e185b73c549786c3dac34e1b156acd386c55aa34e1b156a4d386c85915550f86c55ac34e1b156ad5443e1b15555314654b86c8e976451824c0470) 0x386c55dc5551924c0470 [] (ns (bq 32 0x3c5e189786dac9786d832334e1b5225dcf3325e1b2325e1b2125e1b1ec54d373c56f234e1b15b80d386c56b434e1b21a5cd386c567134e1b159c0d386c566f34e1b6025e1b159a4d386c566834e1b1599cd386c566634e1b218c8d386c562b34e1b2125e1b2025e045b7e16de85b7316cdf157c8d38616dcf15778d386c55dd5551924c0470) 0x386ce7335551924c0470 [] (bq 32 0x386c567a7c90f86c55f26e90f96e189786ccf1534e1b15bc8d386c55f234e1b15791b943e1b5dc54d386c567734e1b15910d386c564234e1b15900d386c55b96b10f86c55b96a50f86c889786c869734e1b22a1cd386c567d34e1b6025dcf159a4d386c55bb6450f73c55f26310f86c56695e10f73c55f234e1b1576cd386c55ac5dd0f6ec569734e1b159f8d386c55bc5a90f86c55b959d0f73c55f257d0f86de3335551924c0470))) 0x386c568787d1924c0470 [] (ns (bq 32 0x386c560634e1b15734d386c55cb6b10fb8e1b156ad0f86c55ac6690f86c55ac5fd5552e1b15b0cd386c3e9734e1b0fa35f243ee386c55ac43ee386c55ab5514b86c55ac5555052e1b33c54d386c55f234e1b156b15553d4b86c55f25554e52e1b15a5d915314b867c95553d4b52e1b157c9555294b86c55f25554952e1b156b15550d4b86c55f25553452e1b157c9554cd4b86c55f25553252e1b155554f43e1a976454b4c54b86c55ac5553052e1b157c9554894b86c55ac5551f52e1b33c54d386c56f29e90f86c8e979711924c0470) 0x386c56156b15524c0470 [] (ns (bq 32 0xe1b15bb29743e1b15a5e3043e1b15a5e1043e1b15a5dfe43e1b1025e1b0fa5cd386c3e8d7c90f86c3e977ad0f86c3e976b18a52ee386c8f1543e1b33c56c343e1b2cc569743ee386c567043ee386c566943e1b7f25e1b7525ee05b7fdcf1534e1b15b0cd386c3e8d34e1b158e0d3b8c56317c90f86c3e977ad0fb8e1b157790fb8e1b157650f86c55f27350fb8e1b157150f86c56c370d0fb8e189786d171534ee386c3cd386c56c36b15524c0470) 0x386c56eda5d8a24c0470 [] (bq 28 0xe1b0fbc8d386c56ed34e1b15bb28d43e1b15a363043e1b17a5e1843e1b15a361043e1b15a35fe43e1b15a5dfc43e1b15ab0d386c56ab34e1b0fa58d386c3e9034e1b15a38d386c409786c3e8d7c90f86c3e977c50f86c409786c3e9734e1b0fa35eb43e1b0fa35ac43e1b0fa5cd386c3e8d6ad9152e1b0fa5df26414b86cb49786cb31534e1b3325e1b2dc3cd386c3ef2a5d8a24c0470))))
noncomputable def U_3 : BT := (ns (ns (bq 32 0x386c5697911f252e1b15a5df26454b86c56977c9553a18786c55ac555193758786cce97645193498786c5697645193418786cce979710f86c56447c91952e1b157c95543d4b86c55f2554ed2f18786c55f2555192ed8786c55ac5551928987b8e1b15a5d9152e1b15a5d9143e1b15a5d554649961e1b15a5e557c94bb8e1b1534e1b15855f26e54b86c56977c9a352e1b15a5df26894b86c56877c99a52ee386c84d386d5c9786cb097b6c909786c7f1534e1b2cc3cd386c3eec34e1b15ace9743e1b2d25e1b2cc54d386ccf0fa359124c0470) 0x39dc56807c9913a40470 [] (ns (bq 32 0xe1b5525e1b28c54d386ccf0b34e1b15b9e9743e1b0ba5df2644fa61e1b15a5e5c7c8ee61e1b6b25e1b60c56977c94b86ccf1534e1b15bca9743e1b79c54d386c569734e1b15a1cd386c56807c90f86c56976b19152e1b15a5df257d4b86ccf1534e1b15bca9743e1b79c54d386c56c634e1b15a7cd386c569734e1b15a00d386c56327c90f86c569734e1b15924d386c55f26b10f86c55ac6455552e1b156b155464ed61e1b15a64d386c5697971f23a9879bc56977c9913a40470) 0x386c5697925f24000470 [] (bq 32 0x3a016e778625e1b4cc54d386c570b34e1b15b9cd386c56a134e1b159ccd386c565234e1b15924d386c564534e1b15910d386c563f34e1b158f8d386c563d6b10f86c55ac5755552e1b156b1555014b86c55ac555374658786c5697925f252e7315a5df26451861e1b15a5e7543e1b15abcd386c56997c99143d8786c5699971f252e1b15a65f26450e61e1b15a5df26454b86c56977c98c52e1b15a5df25550c61e6f15a5df26454b86c56977c9874218786c568d7c99152e1b15a5df26294b86c55ac555194140470))) 0x3a2e1b156b1554640470 [] (ns (bq 32 0x373c56497c90f9dc56977990f9dc56977910f9dc56977650f9bc569734e1b15911ac6454b86c56977c95752e8b86c8f1543e1b33c2cd386c56eaa5d0fa2e1b159c10fa2e1b159a50f86c8f1534e1b159c0d386c56699250f86dd097a216e1373c54d386c56c234e1b15a74d39bc549786c369734e1b15a10d39dc568034dcf15924d39dc56327c90fa2e1b1534e1b15925de43e8b86c55d943e8b86c54d386c56497150fb0e1b156b1554640470) 0x39dc56877c9914640470 [] (ns (bq 32 0xe1b15a5e4443e1b15911f26b14b86c569934e6f15a5df265d4b86ddf33c2d0fa0e1b2334e8b86c84d39bccf1534e1b5925e1b3325e1b23c2cd386ccf0a34e6f15bc8d386c56ea34e1b15ba0d386c2edc34e6f15b669743e1b15a5cd386c56879d10f86c2e979a50f9bc56978410f9bc549786c2e977f90f86c2e977ed0f9bc56977dd0f9bc569934e705b9b16e3b1525e6f0f25e1b0da5cd386c568b7c9914640470) 0x386d8315925ac4640470 [] (bq 28 0xe1b33c54d386c56f234e1b15b66979114ba2e5b15a5e2152e1b77d9f1543e1b5ec569743e1b15abcd386c569934e6f15a5e5c43e1b15a5e5743e1b15a1e5243e1b18a5cd386c56879250f86c56979210f86de71534e1b15b18d386c569934e1b15a5cd386c56809110f86c56498dd0f86c56448c90f9dc5697885f252e1b15a5e497914b86c5697925e252e8b86c54d386c56e734e1b159fdf26e54b86c5699971ac4640470))))
noncomputable def U_4 : BT := (ns (bq 32 0x3b8e80979de1b1534e8b86c3e8d43ee3a2c568743e1b15a5e477c94bb8e831534e8b86c3e977ad4bb8e8b15a5de452ee3a2c56977654bb8e8315a5dac64587b8e80979de1b1534e8b86c3e977c98a61e8b86c56c343e1b15b0ea143ee3a025ebb86c569743ee3a2c568043e1b15b0e4943e1b15a5e4743ee3a2c56327c94bb8e8b86c550fb8e1b15925ac55587a2e1b1534e1b15925f25554f61e1b15925f25553461e1b67ccf0ba5d4b86ccf1534e1b15bc8d386c56d9a650f86c56979d50f86c56979a25c4640470) 0x3b8e6f0fa5df26440470 [] (ns (bq 32 0x315a5df26450f52c5697979f24214b15a5df26290fb8c55f25550f157c897156b1554650f157c9553549307987a2c56977c99152e1b157c95524d4b157c95524c1e06d8786cce97645190558715a5df26451904d87157c955464930498786cce97645190318786c55f25549302c0570ee386c569943ee3a0c56979714bb8e1b15a5e4452ee3a2c5697885f261ee3a0cccd3a2e1b2cc550fb8e1b33c2d0fb8e8315bc90fb8e8315b669752ee3a0c569943edfa225ee3a125ee3a025ea39d25ee39b25ebb86c54d3b8e830fa5df26440470) 0x3158c9f2555190780570 [] (bq 27 0xe8b157c9913554b86c55f26289352e1b33645191bc5f61e8b157c9914645861e1b155551924c5361e1a97971f243e82977c9914654b86a5df26450f52e8a97645192a54b86a5d914649952e1a8d7c99143e1b3325e19ac5551943e1955464a924c4f61e1b155551924c4b61e1b157c9554644461e1b157c9554644161e8b157c9554644061e1b15a35f26454b86c56977c98a52e1b156b1554643861e1b15a5d914642b61e1b155551924c2a61e1b15a5df26294ba2c55f2555190858715a5e5c7c90f15925f2555190780570)))
noncomputable def U_5 : BT := (ns (bq 32 0x386ccc9786c8c9786b729734e1a977f8d386a5dfb6450f86c55ac34e1b33645554654b86cce976450852e1b33a5cd386a5df2644fa52e1b33a5d913554b86cce97464bc52e1b335551924c6f61e1b3325e1adca5d914646e61e1b157c9554646961e1a977c9914646861e1b157c9914646161e1b157c99124c6061e1b15971f243e8b157c9a643e885ba016e7c5b9d16e371525e8a6425e1a4c7c8d3a2c55ac6450fa2c55f25551952e1b157c99143d4b86c565e7c90817c0570) 0x386cce99645191bc0570 [] (bq 25 0x386c5555464ad52e1b15a359143e1b15a5d8a43ee386c555543e1b155551943e1b155550843e1b15554e943e1b15554e62a54b86c55913a49d24d8786cce976450f86c55f2555192498786cce976450f86c55f2555192458786c568d7c99152e1b15a5df26294bb8e1b157c95552e1b157c9554648f61e8b157c9554648961e1b15a5df26287d61e1b157c9554647961e1b33c54d386c55f2555191e18786c568d7c99152e1b15a5df26294b86cce97971191bc0570))
noncomputable def U_6 : BT := (ns (bq 32 0xdcf157c99143e1b157c97e43e1b157c97b43e1b157c97843e1b157c95f43e1b33c54d386c56f234ecc5ba216e1b157c8d386c55ac554e952e1b15875f243e1b33c54d386c56f234e9c5ba216e1b157c8d386c55ac554e652e1b157c9553894b86c55f2554e152e1b157c95535d4b86ccf1534e1b15bc8d3a216e1b157c8d386c55ac554d552e1b157c9553354b86c55f2554c652e1b157c9553154b86c55ac464c452e1b15a5df22f54b86c568d7c8bc24c0570) 0x386c5630644e924c0570 [] (bq 25 0x386c567834e1b1590df243e1b157c9bc43e1b157c95943e1b33c54d386c56f234e885b86c55f234e1b156b1554214b86c55f25550752e1b15bc8d386c55f25550652e1b157c9554054b86c55f25550052e1b157c9553fd4b86c55f2554fe52e1b33c54d386c55f2554fa52e1a977c9913e54b86a35f234e1a977ad9143e1a977c98a3dd4b86c5618554f352e1b157c9553b94b86c55f2554ed24c0570))
noncomputable def U_7 : BT := (ns (bq 32 0x3a216e805b9f16e745b9916e445b8d16e185b7316d885b5cc549786c489786c3c97158c5f234e1b157b4d386c55eb34e1b15790d386c55e234e1b15778d386c55d934e1b15728d386c55c534e1b156c0d3a216e1b156b15543e1b157c9544654b86cce976450f86c55f25551852e1b157c9554514b86c55f25551252e1b157c9554414b86c55f25550f24c0570) 0x3a7c55f25551924c0570 [] (bq 25 0x386c8f1534e1b15bc8d386c56e634e1b15b88d386c56dc34e1b15b64d386c567534e1b159c0d386c566934e1b1586cd386c561134e1b15840d386c560d34e1b15828d386c55fe34e1b157ecd386d7c9786d3c9786d389786d1c9786cfc9786cc09786c709786c6097a9c55f25551924c0570))
noncomputable def U_8 : BT := (ns (bq 32 0xee386c55ac43e1b157c99a43e1b157c98a43e1b157c97f5554bb8e1b1534e1b15a5df243e1b157c99143e1b157c9555514b86c55f25555052e1b157c95553d4b86c55f25554352e1b157c9554c14b86c55f25551f52e1b33a5e5c43e1b5dc54d386c567734e1b15910d386c564234e1b15900d386c561c7c90f86c55f26e50fa0ccc9786cc49786c869734e1b159e59143e1b157c97a43e1b157c97743e1b157c95a43e1b60cccd386db49786d649786ccf155551924c0570) 0x3b8e1b157ad5524c0570 [] (bq 25 0xe1b0fa5cd386c568d7ad0f86c568d6b10f86c568d6ad9152e1b1525e1b0fa5df243e1b15a5deb43e1b15a5dac6294b86c56977c98952e1b15a5df25f14b86c55f26455852ee386ccf1543ee386c56f243ee3a225ee05bb316ea05ba716e2f8625e1b45c54d3b8e1b0f34e1b15b0cd386c568d34e1b15854d386c56067c95524c0570))
noncomputable def U_9 : BT := (ns (bq 32 0x386c564934e1b158c9f243e8b157c991554d561e8b15a5df2644cd61e1b15925f243e8b157c991464c461e8315a5cd386a5e4c7c90fa2c55f25551952e1b15a5df243d4ba2c56977c8d52f18786c563034e1b1d7c9914654b86c55f2644e92cd8786c55f2645192c58786c56979710f9d16e3715a5cd386a5e4c6450f86c564934e1b158c9554654b86c56976450f52e1b15a5e5e420a961e1a977c991464a461e1b15a5d914649961e1b2cc54d386c56eca5d0f86ccf1534e1b15bca8d43e885b86c549786c3e8d7c99124c0570) 0x3a2c56977c9553540570 [] (bq 25 0x3a2c568334e8b15a00d386a5e4c7c90fa2c56976b19152e8b15a5cd386c565e34e1b15924d386c56327c90fa2c55f2645553a58786c56977c99139d8786c56979790f86c5697925f252e1b15924d386c56327c95552e1b157c9554dd4b86c56497c91939987a2c56977c9913858786c5697979f235d8786c56977c9913598786c5697971f252e885ba016e7715a5cd386a5e4c7c90fa2c56976b1913540570))
noncomputable def U_10 : BT := (ns (bq 32 0xe1b1597a437c94b86c5697979ac52e8b15a5df26754b86c56977c99852e1b15a5df26594ba0c569734e1a97931f26454b86c565e34e1b15924d386c56327c95552e1b157c9555094b86a5df26453a42187a2c56977c99141987a2c56977c99140587a2c56977c9913fd87a2c56977c9913e98786a5df26454252e1a97971f24654b86a5e5e7c9083dd87a2c5697861913cd87a2c56977c9913b98786c56977c99152e1b15a5cd386c56497c90f86c55f2645553b58786c5697971f252e8b79c54d3a2c570234e885ba016e745b9ac56977c9913a40570) 0x386c569790df24200570 [] (bq 25 0xe8b15a5df26451361e8b15a5df26451261e8b15a5df26451061e1b6bc56977c94b86ccf1534e1b15bca9743e885b86c569734e1a97990d386a5e4c34e1b1590df243e1b15a5dac6454b86c56977c90f86c55f26455543d8786c5697971f252e1b15a5df26450e61e1b15a5df26450d61f178625e1b15a5cd386a5e649790f86c56979710f86c56979690f86c56979490f86a5e5e9310f86c5697925f24200570))
noncomputable def U_11 : BT := (ns (bq 32 0xe8b15a0cd3a2c568034e8b15978d386c565234e885b86c564934e1b15914d386c563f34e1b158f8d386c563734e885b86c563234c56328c5f243e1b158c9d943e8b86c54d3a2c569734e1b15924d386c563234e8b157c9ac43e8b157c99d43e885ba016e77157c8d3a2c55ac6450fa2c55f26190fa2c55f260d0fa2c55f259d5552e8b157c9555154b86c55f25554052e1a977c9914e94b86c55f2555374658786c5697979f24600570) 0x38dc56977c9554640570 [] (bq 25 0xe745b8dc569734e1a97931ac6454ba2c56977c99052e8b15a5df26394ba2c56977c98c52e8b15a5df25f94ba2c56977c97b52e8b15a5df25e14b86a5e5c7c96452e8b15a5df257d4ba2c55f26455952e1b33c54d386c56f29250f86ccf1534e1b15bca3243e8b7925e8b6b25e8b5025e1b4cc54d3a2c56c634e885ba016e7c5b9dc56977c9554640570))
noncomputable def U_12 : BT := (ns (bq 32 0xe8b15a40d3a2c568d34e8b15a28d386c568934e8b15a1cd3a2c568534e1b15a08d3a2c568134e8b159e0d386a5e5b34e1a97930d386a5e4b34e1b15910d3a2c564334e1a978f4d386a5e3c7c90fa2c56977b50fa2c56977ad0fa216e1b15a5de943e8b15a5de443e8b15a5dde43e8b15a5dd943e8b33a5dd343e8b15a5dca43e8b15a5dc543e1b157c9bf43e1b157c9be43e8b157c9bc43e8b15a5db043e885ba0c56976b1914640570) 0x3a2c56927c9914640570 [] (bq 25 0x3a0ccc97a2cc097a2c7497a2c7097a216e845ba016e7c5b9e16e745b9b16e685b8f16e345b8c16e105b7416d905b63c5497a2c4c97a2c4897a2c4497a216e1b0ea5cd3a2c56937c9914640570))
noncomputable def U_13 : BT := (ns (bq 32 0xe8386cccd39d16e373325e8b25c54d386ccf0b34e745b8dc56f234e1b15bacd3a2c56e6a5d0f86cce979710f86ccc9786bc89786b6a979310f86cce978e90f86c86978c90fa2c56978c10fa2c569787d0fa216e7715a5e1043e8b15a5e0d43e8b15a5dfe43e8b7725e8b76c54d3a2c570134e8b15abcd3a216e3715a70d3a216e8315a64d3a0d4097a2d3c97a2d3a977c9914640570) 0x386c56977c9954640570 [] (bq 25 0xe8b15a5df26454361e8b15a5df26453061e885b8dc56977c99147d8786c56977c9914798786d9f15a5d0f86c729734e1b159e25e43e1b15a64d3c5e189786d409786ccc9786c569734e1a979925c43e1b15a5cd386a5e649650f86a5e5c9310f86d83159250f86c56979110f86c569734e1b159724243e8b15a5e217c94b86c5697979e452e8b15a5df26994b86c56977c9974640570))
noncomputable def U_14 : BT := (ns (bq 32 0xe1b157c8d386c55ac5551952e1b157c9554214b86c55f2554e952e1b157c9553994b86c55f2554d552e1b157c9193114b86c5555464a924d8786cce97645191bd87a2c55f26451917d87a2a5df26451952e19f25551924c4f61c55f25551924c1e61c56977c99146412019c3a8e1b15a5e5e52ee386c5697971f261ea3a225ee3a025e8b8b25ebf8625e8b45c569743e8b86c568d43e1b15a365e43e1b15a5e5643ee386a5e4c43e1b15a363243e8b15a5e067c94ba2c56977c99a64587a2e1b15a5d0f86c56979790f86c5697975f262987b8e1b15925f25540570) 0x3a2c55f25551924c0670 [] (bq 13 0x386c56327c90fa2c55f2645554658786c56977c99143d8786c5697979f242187a2c56977c9913a587a2c56977c99135587a2c56977c9192f187a2c5697645192a58786c568d7c99152e1b15a5df26294bb8e1b157c95552e1b33c54d386c56f25551924c0670))
noncomputable def U_15 : BT := (ns (ns (bq 32 0xe1b15a5df2644fa62e1b15a5df26441b059c7b8e1b15a5df26458b86c5697971f253e1b15a5df265d4f86ccf1535e1b15bc8d786c56d9a5d1386c56978411386c56977f91386c56977dd1386c569935e6c5f86c56977c91386c56976b19153e1b15a5df25551962e1b15a5df26450862e1b15a5df2644e9055c786c56977c9914640e71e1b156b155464930340580e8b15a5df26451961e1b157c9554649301dc386c5697971f252e885ba016e7c5b9d16e3715a5cd3a2a5e6434e1a97931f243e8b15a5dac6454ba2c56977c9554640670) 0xe1b33c5697644fa0580580 [] (bq 32 0x386c5697645191bd8b86c5697645190e02a71e1b15a5d91464930a5c786c56976451924c2871e1b15a5df264519099c786c56978c11386c56977c9914642571e1b15a5df26451908dc786c56977f91386c56977c9914642271e1b156b15546493085c786c55ac5551924c1e71e8b86c56977c99162e1b33c54d786c56f2a5d1386c56977c91386c56976b19153e1b15a5df25549362e1b15a5df26446f62e1b15a5df26443806dc7b8e1b15a5df26458b86ccf1535e1b15bca9744e1b15a5df944e1b15a64d786c56977c91386c56976b19153e1b15a5df25551962e1b15a5df26441b061c786c56977c9914641771e1b33c569744e1b15a5df2645190580580)) 0xe1b15a5d55464930a80580 [] (ns (bq 32 0x386c5697861913cd8b86c56977c9913b98b86ccf1535e1b15bca9744e1b15a5e1044e1b79c54d786c569735e1b15a01f244e1b15a5dac6454f86c56977c9553a58b86c56977c99153e1b15a5df2554e662e1b157c955464bc62e1b15a35f26454f86c56977c98a53e1b156b155464930e1c786c56977c9914658b86c56977c9914603771e1b15a5df2645190d9c786c56977c9914658b86c56977c9914043271e1b156b155464930c1c786c55f25551924c2e71e1b157c955464930b5c786c56976451924c2c71e1b15a5d91464a262e1b15a5d91464930adc7a2e1b15a5d914658b86c5697645192898b86c5697645192658bb8e1b15a5d9153e1b15a5d91464930a80580) 0xe1b15a5df2644f40e00580 [] (bq 12 0xe1b15a5df26614f86ccf1535e1b15bca9744e1b15a5e1044e1b15a5df244e1b15a5dac6454f86c56977c98353e1b15a5df25550862e1b15a5df26450162e1b15a5df2644ff62e1b33c569744e1b15a5df2644fa0e00580)))
noncomputable def U_16 : BT := (ns (ns (bq 32 0x386c55f26f11386c56976d91386c56976cd1386c56976c11386c56976b19153e1b15a5df26314f86c56977c98a53e1b15a5df25f94f86c56977c97b53e1b15a5df25e14f86c56977c95f53e1b15a5df25714f86ccf1535e1b15bca9744e1b15a5e1044e1b79c54d786c56c635e1b15a7cd786c569735e1b15a00d786c56327c91386c569735e1b157c9ac44e1b156b1915551962e1b15a5df26451862e1b15a5df26451462e1b15a5df26451262e1b15a5df26451062e1b15a5df26450f62e1b6bc569744e1b15a5e5e44e1b15a5e247c9080e00580) 0xe1b15a5dc5645190e00580 [] (bq 32 0x386c56d9a5d1386c56979d51386c56979c11386c56979a51386c56978c11386c569787d1386c56978451386c56978411386c569783d1386c56978351386c56978251386c56977f91386c56977ed1386c56977dd1386ddb1535e1b15abcd786c569935e6c5f9817e185f7317ceb1526e1b0fa5cd786c568d35e1b15a1df244e1b15a5ded44e1b15a5deb44e1b15a5de644e1b15a5de444e1b15a5dde44e1b15a5dd944e1b15a5dca645190e00580)) 0xe1b15b7297645190e00580 [] (ns (bq 32 0xecc5fa8e189b86d171535ee386c3cd786c56c3a5d13b8e1b1535e1b15a5e8d44e1b15a5e1544e1b15a5e067c94fb8e1b15a5deb53ee386c56976b14f86c56977c99a6458bb8e1b15a5df253e1b15a5df26458a62ee386c56977c95562e1b15a5df26454f62e1b15a5df26454362e1b15a5df26453062e1b15a5df26451f62e1b65c569744e1b15a5e5c44e1b15a5e5344e1b15a5e217c94f86c56977c9a653e1b15a5df265d4f86d649b86ccc9b86c949b86c8f1535e1b15bc8d786c56e635e1b15b8a97645190e00580) 0xee386c56977c9910e00580 [] (ns (bq 32 0xe1b15a5d9146493115c7b8e1b15a5df26458b86ccf1535e1b15bca9744e1b15a5e1244e1b15a5df244e1b15a5dac6454f86c56977c9554644471e1b15a5df26451910dc7b8e1b15a5d1386c5697855f253e1b15a5df26699162e1b15a5df26453062e1b15a5df26451f62e1b33c54d786c56f2a5d1386c56978411386c56977c91386c56976b19153e1b15a5df25551962e1b15a5df26450862e1b15a5e18644f362e1b15a5df2644e9105c786c55ac5551924c4071e1b15a5df2644930f5c786c56977c99124c3c71e1b15a5df26454f86c56977c9554643a71e1b15a5df2645190e5c7b8e1b33c5513b8e1b15bca9753ee386c5697841910e00580) 0xe1b15a5df2464931200580 [] (bq 7 0x386c56977c99124c5771e1b15a5df264519141c786c5697645192658b86c55ac5551924c4f71e1b157c99146493135c786c55f25551924c4c71e1b15a5df2464931280580))))
noncomputable def U_17 : BT := (ns (ns (bq 32 0xe1b157c955464bc62e1b23a5d9144e1b156b155464931bdc7b8e1b1535ee386c3e977c99162e1b1526e1b0fa5df2645191b5c7b8e1b15a5df26458b86c56977c99153d8b86c56977c9914f58b86ccf1535e1b15bc8d786c56d5a5d1386c56af35e1b15a64d786c56977c91386c56976b19153e1b15a5df25551962e1b15a5df26450862e1b15a5df2644e962e1b157c955464bc1b1c786c56977c9914646b71e1b15925f25551962e1b157c955464931a5c786c55f25551924c6771e1b15a5d9146493199c786c56976451924c6571e1b157c95546493191c786c568d7c99153e1b15a5df26294f86c55ac5551924c5f71e1a977c991464931700580) 0xe1b33a5d91464bc1bc0580 [] (bq 32 0xe1b2326e1b15a5dac6454f86c56977c98c53e1b15a5df26294f86c56977c98553e1b15a5df25f94f86c56977c97b53e1b15a5df25e14f86c56977c95f53e1b33c54d786c56f235e1b15b669744e1b79c54d786c56c635e1b15a64d786c569735e1b15a00d786c56327c91386c569735e1b157c9ac44e1b156b1915551962e1b15a5df26451862e1b15a5df26450f62e1b15a5e5c7c94f86c56977c9914398b86c56977c9914058b86ccf15a5d1386c56977c9913e98b86c5697861913cd8b86c56977c9913b98b86c569935e1b15a5df2644ea1bc0580)) 0xe1b15a65ac645191bc0580 [] (ns (bq 32 0x386c56978411386c56978351386c56977f91386c56977ed1386c56977e11386c56977dd1386ddb1535e1b15abcd786c569935e1b4026e1b2326e1b1926e6c5f8c17e185f73c549b86c489b86c3c9b86c329735e1b15a34d786c568735e1a978a1f244e1b15a5ded44e1b15a5deb44e1b15a5de844e1b15a5de444e1b15a5dde44e1b15a5dca44e1b15a5dc544e1b157c9be44e1b157c9bc44e1b15a5db0645191bc0580) 0xe1b15a5e11645191bc0580 [] (ns (bq 32 0xe1b15a5e4444e1b15a5e4244e1b15a5e217c94f86c5697971ac53e1b15a5df26994f86c56977c99753e1b15a5df26554f86ccf1535e1b15bc8d786c56d9a651386de49b86d2b3335e1b5926e1b3326e1b2526e1b23c54d786ccf0735e1b15bc8d786c56e635e1b15b88d786c56dc35e1b15b64d786c56d835e1b15b529744e1b15a5e7544e1b15a5e7044e1b15a5e6944e1b15a5e6844e1b15a5e6744e1b33a5e3244e1b15a5e3044e1b15a5e1f645191bc0580) 0xe1b15a5e537c9191bc0580 [] (bq 7 0xe1b33c54d786c56f235e1b15b66979714f86d9715a5d1386c569935e1b15a5e5c44e1b15a5e597c9191bc0580))))
noncomputable def U_18 : BT := (ns (ns (bq 32 0x386ccf15a5d1386c56977c9913e87871e1b15a5df2645191ddc786c56977c9914647671e1b15a5df2645191d1c786c56977c9914647371e1b23c569744e1b15a5df244e1b15a5dac645191c5c786c56977c9914647071ee386c5697971f262ee386ccf1544ee386c56f244ee386c56d9a5d4fb8e1b15a6513b8e809bb8e189b86d171535ee386c3cd786c56c3a5d13b8e1b15a351386c56978551386c5697819f253ee386c56977ad4fb8e1b15a5dac53e1b15a5df26699162ee386c56977c98a62ee386c56977c95562e1b15a5df26454f62e1b15a5df26454362e1b15a5df26453d62e1b15a5df2645301bc0580) 0xe1b15a5df2555191e00580 [] (bq 32 0x386c56977c9914648271ee386c56977c99162e1b33c54d786c56f235e1b15b8e9744e1b15abcd786c569935e185f73c56977c91386c56977791386c56976b19153e1b15a5df25e14f86de71535e1b15a5df25551962e1b15a5df264501201c786c56977c99153e1b15a5df2555191fdc786c56977c9914647e71e1b156b155464931f5c786c56977c9914647a71e1b15a5df26454f86c56977c9554647971ee386ccf15a5d4fb8e1b15a5df26458b86d649b86ccf1535e1b15bc8d786c56d9a5d1386c56979a51386c56977c91386c56976b19153e1b33c5697555191e00580)) 0xe1b33c5697645192080580 [] (ns (bq 32 0xe1b15bb69744e1b1526e1b0fa5cd786c568d7c91386c56977ad1386c56976b19153e1b15a5df26294f86c56977c9554658b86c56977c9914218b86c56977c9913a58b86c568d7c99153e1b15a5df26289323dc786c56977c9914648e71e1b15a5df264519231c786c56977c9914648b71e1b156b15546493225c7b8e1b15a5df26458b86ccf1535e1b15bca9744e1b15a5df244e1b15a5dc544e1b15a5dac6454f86c56977c97e53e1b15b18d786c56977c9554648871e1b15a5df26451921dc786c56977c9914648671e1b15a5df264519215c786d171535e1b15b0e977c99162e1b15a5df26454f62e1b15a5df2645192100580) 0xe1b15bca976451923c0580 [] (ns (bq 32 0x386c55ac645192758b86c5697645192658b86c55ac5551924c9371ee386c56977c99162e1b15a5e5c7c94f86ccf1535e1b15bca9744e1b15a5df244e1b15a5dac6454f86c56977c9554658b86c56977c9914609271ee386c56977c99162e1b15a5e5c7c94f86ccf1535e1b15bca9744e1b15a5df244e1b15a5dac6454f86c56977c9554649171ee386ccf1544ee386c56f244ee386c56eda5d4fb8e1b1535ee386c3e9744ee386c54d786c5697a35f253ee386c56977ad4fb8e1b15a5dac6458bb8e1b15a5df253e1b15a5df26458a62ee386c56977c95562e1b15a5df26454362e1b33c56976451923c0580) 0xe1b156b155464a924c0580 [] (bq 7 0xe1b157c955464ba62e1b157c955464b962e1a977c991464b862e1a977c991464b762e1b33a5d91464b662e1b157c955464b562e1b156b155464b424c0580))))
noncomputable def U_19 : BT := (ns (ns (bq 32 0x386c56977c9913a98b86c56978c11386c56978411386c56977f91386c3e977c99153dcf157c99144e1b156b155464e962e1b156b155464e662e1b15a5e1844e1b15a5dce6454f86c55ac5551938d8b15a5df2645193818b86c55ac555193558b86a5df26451934d8b86c55f2555193358b86c55f25551932d8b86c5697645193298b86c5697645193258b86c56977c91931d8b86c55ac555193118b86c55f2555193098b86c55f2555192f98b86c568d7c99153e1b15a5df26294fb8e1b157c95553e1b157c95553d4f86ccf1535e1b15bc8d786c55f235e1b156b1554654f86c55f25550853e1b157c9553a4bc24c0580) 0xe1b15a65f2644ea24c0580 [] (bq 32 0x386c56977c9913e18b86d049b86c669735e1b15a35f244e1b15a5deb6454f86c56977c98a53e1b23a5d9144e1b156b155464f762e1b15a5e1844e1b15a5e1544e1b15a5dfe44e1b0fa5df244e1b15a5dce6454f86c56978615553e1b15a5e2144e1b156f19144e1b156b155464f362e1b15a5e18644f162e1b157c991464ef62e1b33c54d786c56f2a5d1386de71535e1b15a5cd786c56807c91386c56976c11386c56976b19153e1b15a5df257d4f86c56977c9553b98b86c56977c99153e1b15a5df2554ed62e1b15a5df2644eb62e1b15abdf2644ea24c0580)) 0xe1b15a5df2644f924c0580 [] (ns (bq 32 0xe1b15a5e186450362e1b156b1554650262e1b33c54d786c56f2a5d138617dcf15a5df244e1b15a5dde44e1b15a5dac6454f86c56977c97853e1b79c54d786c56977c9554058b86c56977c99153e1b15a5df25550062e1b15a5d91464fd62e1b15a5e18644fc62e1b15a5df2644fb62e1b7226e1b5a26e1b5926e1b3326e1b2426e1b23c54d786c56f2a5d1386c56979a51386c56978911386c56978611386c56977f91386c56977c91386c569777d1386c56976b19153e1b33c569744e1b15a5df2554fa24c0580) 0xe1b15a5e186450624c0580 [] (ns (bq 32 0xe1b33c54d786c56f2a5d1386c56977c91386c56976b19153e1b15a5df25551862e1b5926e1b33c54d786c56f2a5d1386c56977c99145d8b86c56977c99144d8b86c56f2a5d1386c56977c9914458b86daf15a5df253e1b33c54d786c56f2a5d1386c56977c91386c56976b19153e1b15a5df25550f62e1b15a5e5c7c94f86c56977c9914398b86c56977c99142d8b86c56977c9914298b86c56977c9a653e1b15a5df26450962e1b15a5df26694f86c56978c11386c56978411386c56977f91386c3e977c99153e1b15a5e1f44e1b157c9bc44e1b156b1554650824c0580) 0xe1b15a5e5e7c91824c0580 [] (bq 7 0xe1a977c99152d4f86c55ac5554553e1b15a5d914c54f86a5df26452b53e1b15a5df24914f86c56977c92353e1b156b1554651924c0580))))
noncomputable def U_20 : BT := (ns (ns (bq 32 0xe1b15890d786c561d35e1b15860d786c55f235e1b1577cd786c55d335e1b15744d786c55ce35e1b156f0d786c55ac6b11386c55f235e1b156b1a844e1b156b1a744e1b156b19d44e1b23c54d786c567035e1b159a4d773c55f235e1b15778d786c55d935e1b15714d786c55ac6451386c55ac60d1386c55ac6011386c55ac59d1386c55ac5911386c55ac5555553e1b15a5cd786c568d7c95453e1b156b15554d4f86c55ac5555253e1b156b1555451924c0580) 0xe1b158c9ac5551924c0580 [] (bq 32 0xe1b157c9b544e1b157c9b144e1b15a5db044f145fc017ee05fac17ea85fa217e585f9417e1b8626e1b7926e1b6b26e1b6026e1b5026e1b4a26e1b3326e1b2326e1b15c54d786c570735e1b15c08d786c56f235e1b15b3cd786c56c635e1b15a94d786c569735e1b15a00d786c567535e1b15990d786c565e35e1b15925ac5551924c0580)) 0xe1b157c9bc5551924c0580 [] (ns (bq 32 0xe185f73c549b86c3e9735e1b15a48d786c568d35e1b15a1cd786c568335e1b15a04d786c549b15c1e8035e1b159c0d786c566935e1b158e4d786c563735e1b158ccd786c563235e1b158c5f244e1b15a5ded44e1b15a5deb44e1b15a5de444e1b15a5de244e1b79c54d786c569735e1b157c9de44e1b15a5cd786c563235e1b157c9d944e1b157c9ce44e1b15a5dca44e1b15b18d786c569735e1b157c9c55551924c0580) 0xe1b18a5df25551924c0580 [] (ns (bq 32 0x386c56978411386c56978351386c56978291386c56977f91386c56977ed1386e089b86e009b86dec9b86de49b86de09b86dd89b8617de77326e1b3926e1b3826e1b3526e1b23c54d786c56fe35e1b15b18d786c56c535e1b15b10d786c56c335e1b15b04d786c56bf35e1b15af8d786c56af35e1b15aa0d786c569f35e1b15a6cd786c569935e1b5f26e1b3fa5df25551924c0580) 0xe1b15a5e115551924c0580 [] (bq 7 0xe1b33c54d786c56979a51386ccf1535e1b15bca3244e1b15a5e3044e1b15a5e1f44e1b15a5e1b5551924c0580))))
noncomputable def U_21 : BT := (ns (ns (bq 32 0x386c55f26456153e1b15a5df25814f86ccf1535e1b15bca9744e1b79c54d786c569735e1b15a01f244e1b15a5db044e1b15a5dac57d4f86c56977c95e53e1b15a5df25714f86c56977c95b53e1b15a5df25694f86c55ac6455953e1b15a5df25594f86de733c551386de715bc91386ccf15b191386d833335e1b5926e1b3326e1b2526e1b23c54d786c56f235e1b15b98d786c56e235e1b15b70d786c56d9a5d1386ccf1535e1b15bca8044e1b15a5e7544e1b15bca705551924c0580) 0xe1b156f19159d1924c0580 [] (bq 32 0x386c56977c98553e1b15a1df260d4f86c56f2a5d1386c56977c98253e1b15a5df26054f86ccf1535e1b15bca9744e1b15a5df244e1b15a5dc544e1b15a5dac5f94f86c56977c97d53e1b15a5df25f14f86ccf1535e1b15bca9744e1b15a5df244e1b15a5dac5ed4f86c56977c97a53e1b15a5df25e54f86ccf1535e1b15bca9744e185f73c56977c91386c56977791386c56976b17853e1b76c54d786c56977c97753e1b15a5df25b94f86c56977c96d53e1b15a5d915ad4f86dcb15a5d1386c56978916a53e1b15a5e2159d1924c0580)) 0xe1b15a5df26251924c0580 [] (ns (bq 32 0x38617dcf1526e1b0fa5cd786c569235e1b15a34d786c568735e1b159e0d786c564335e1b156f1ac44e1b15a5cd786c568d6ad1386c56976a91386c569735e1b15a1da96454f86c56977c99053e1b33c569744e1b15a5df263d4f86ccf1535e1b15bca9744e1b79c54d786c569735e1b15a01f244e1b15a5ded44e1b15a5dac6314f86c56977c98b53e1b33c54d786c56f2a5d1386c549b86c3e9735e1b15a35f244e1b15a5deb44e1b15a5dac6291924c0580) 0xe1b18a5dac6451924c0580 [] (ns (bq 32 0xe1b15a5dc844e1b15a5dc744e1b15a5dc644e1b15a5dc544e1b15a5dc444e1b15a5dc344e1b15a5dc244e1b15abcd786c56977051386c55f27011386c55f26fd1386c55f26f91386c55f26f51396e189b86ccf1535e1b15bc8d786c55f26f11386c55f26e51386c56976e11386c56976dd1386c56976d91386c56976d11386c56976cd1386c56976c91386c56976c11386c56976bd1386c56976b91386c56976b51386ddb1535e1b15abcd786c569935e1b20a5dac6451924c0580) 0xe1b15a5dc96451924c0580 [] (bq 7 0x386ddb1535e1b15a5ddb44e1b2126e1b15a5dd944e1b15a5dcf44e1b15a5dcc44e1b15a5dca6451924c0580))))
noncomputable def U_22 : BT := (ns (ns (bq 32 0xe1b15a28d786c568935e1b15a20d786c568735e1b15a18d786c568235e1b159f8d786c567c35e1a978a8d786a5e297c91386c56977c51386c56977c11386c56977b91386c56977b51386c56977b11386c549b86c3e9735e1b15a35eb44e1b15a5dea44e1b15a5de944e1b15a5de844e1b15a5de744e1b15a5de644e1b15a5de544e1b15a5cd786c56877911386c569778d1386c56977891386c5697781138617dcf15a5dde44e1b15a5ddd6451924c0580) 0xe1b15a31f26451924c0580 [] (bq 32 0x386c589b9b17e605f8c17e245f8717e185f8317e045f7e17df05f7a17dcc5f6e17ce85f37c549b86c509b86c4c9b86c449b86c409b86c3c9b86c389b86c249b86aaa9735e1b15a58d786c569535e1b15a50d786c569135e1b15a40d786c568f35e1b1526e1b0fa35f26451924c0580)) 0xe1b17a5df26451924c0580 [] (ns (bq 32 0xe1b15a5dfd44e1b15a5dfb44e1b15a5dfa44e1b15a5df944e1b15a5df844e1b15a5df744e1b15a5df644e1b15a5df544e1b15a5df444e1b15a5df344e1b7726e1b7626f005f76dcf1535e1b15bf4d786c56bd35e1b15abcd786c56ae35e1b15ab4d786abeaa35e1b15aa4d786c56a735dcf15a94d786c569a35e1b15a64d786c569835e1b5f26e1b3f26e1b3e26e1b2126e1b2026e1b18a5df26451924c0580) 0xe1b15a5dfe6451924c0580 [] (ns (bq 32 0xe1b79c54d786c569735e1b15a026944e1b15a5e6844e1b15a5e6744e1b15a5e6644e1b21a5e3244e1b15a5e3044e1b15a5e2f44e1b15a5e2e44e1b15a5e2d44e1b15a5e2c44e1b15a5e2b44e1b15a5e2344e1b15a5e2044e1b15a5e1f44e1b15a5e1b44e1b15a5e1644e1b15a5e1444e1b15a5e1244e1b15a5e1144e1b15a5e1044e1b15a5e0f44e1b15a5e0d44e1b15a5e0a44e1b15a5e0944e1b15a5e0844e1b15a5e0444e1b15a5e0344e1b15a5e0244e1b15a5e0044e1b15a5dff6451924c0580) 0xe1b15a5e6a6451924c0580 [] (bq 7 0xe1b15bca7c44e1b15a5e7644e1b15a5e7544e1b15a5e7244e1b15a5e7144e1b15a5e7044e1b15a5e6f6451924c0580))))
noncomputable def U_23 : BT := (ns (ns (bq 32 0xe1b15bc0d786c56ef35e1b15bb8d786c56ed35e1b15bb0d786c56eb35e1b15ba4d786c56e635e1b15b90d786c56e335e1b15b88d786c56e135e1b15b80d786c56dd35e1b15b70d786c56db35e1b15b68d786c56d935e1b15b60d786c56d635e1b15b54d786c56d435e1b15ae8d786c56b935e1b15ae0d786c56b535e1b15ad29744e1b33c569444e1b33c54d786c56f2a351386ccf1535e1b15bca876451924c0580) 0xe1b15bc6976451924c0580 [] (bq 32 0xe1b5226e1b3426e185f7c17dcc5f6eccc9b86cc89b86cc49b86cbc9b86cb89b86cb49b86cb09b86cac9b86ca89b86ca49b86c9c9b86c989b86c949b86c8c9b86c849b86c7b1535e1b3326e1b2dc3cd786ccf0b35e1b15be8d786c56f835e1b15bdcd786c56f535e1b15bccd78617dcf1526e1b0fbca976451924c0580)) 0xe1b53c56976451924c0580 [] (ns (bq 32 0xe1b15a5df26954f86c56977c9a453e1b15a5df26854f86c56977c9a053e1b15a1df26754f86c56977c99753e1b15a5df26554f86c56977c99453e1b15a5df264d4f86c56977c99253e1b76cccd786ddb25c551386ddb15bc91386ccf1535e1b15bcaaf44e1b33c54d786c56f235e1b15b669944e1b7826e1b6d26e1b6026e1b4926e1b4726e1b39cccd7c5e189b86daf2335e1b7126e1b6f26e1b5b26e1b5926e1b5626e1b54c56976451924c0580) 0xe1b15a5dac6991924c0580 [] (ns (bq 32 0x386c56979dd1386c56879791386c569935e1b15a5e5c44e1b15a5e5944e1b15a5e5444e1b15a5e5344e1b15a5e4644e1b15a5e4444e1b15a5e4244e1b15a5e4044e1b15a1e2444e1b15a5e2244e1b15a5e2144e1b15a5e1c44e1b15a5e197c94f86c56979791386c5697885e453e1b15a5df27414face1b157c9bc53e1b15a5cd786c56217c91386c55f277db953e1b65c569744e1b15a5e5c44e1b15a5e5344e1b15a5e2144e1b15a5dd06b14f86ccf1535e1b15bca9744e1b15a5e3044e1b15a5df26991924c0580) 0xe1b6bc56877c91924c0580 [] (bq 7 0xe1b7026e1b6726e1b6626e1b6526e1b5dc54d786c56fb35e1b15aee977c91924c0580))))
noncomputable def U_24 : BT := (ns (ns (bq 32 0x386a5df2645304ad8b86c56977c9914a98b86c56f2a5d1386c56977c9914a58b86c56977c9914a18b86c56977c9914998b86ccf15a5d1386c56977c9914958b86c56977c9914898b86c56977c9914858b86ccf1535e1b15bca9744e1b15a5df244e1b15a5dac6454f86c56977c95547d8b86c56977c99146d8b86c56977c9914698b86dc09b86d973335e1b65c971544e1b65c54d786c56fbbca9753e1b33c54d786c56f235e1b15b66979714f86ccf1535e1b15bc8d786c56e6a5e5353e5b8626e1b33c54d786c56f2a5e2153eb386c569787d1924c0580) 0xe1b15a5df26452c24c0580 [] (bq 32 0x386c55f26455553d8b86c56977c9915398b86c56977c9915358b86a5df26454f52d8b86c56977c9915298b86c56977c9915258b86c56977c99151d8b86c56977c9915198b86c56977f91386c3e977c9915158b86c569794df253e1b33c54d786c56f235e1b15b9a9744e1b15a5df244e1b15a5dac6454f86c56977c95550d8b86c5697861915058b86c56977c9914f58b86c56977c9914cd8b86c56977c9914c98b86c56976454f4c58b86c56977c9a653e1b33c54d786c56f2a5d1386c56978c11386c56977c91386c56976b19153e1b15a5df25553062e1b15a5df26452f62e1b15a5df26452e62e1b15a5df26452d24c0580)) 0xe1b15a5df25554f24c0580 [] (ns (bq 32 0xe1b15a5e156456762ee386c56977c95f62ee386ccf1544ee386c56f2a5d4fb8e1b79c5513b8e1b15b1913b8e189b86d171535ee386c3cd786c56c3a5d13b8e1b15a3513b8e1b1535e1b15b0e8044ee386c563244e1b15a5e1544e1b15a5e067c94fb8e1b15a5deb53ee386c569744ee386c55f26b14f86c56977c99a53e1b15b0df244ee386c55ac6454f86c56977c97f5558bb8e1b15a5d13b8e1b15a35f25518b86c56977c99153e1b15a5df25555062e1b33c54d786c56f2a5d1386c56af35e1b15a5df244e1b15a5dac6454f24c0580) 0xe1b15a5df26457024c0580 [] (ns (bq 32 0xe1b15a5e1544e1b15a5e0644e1b15a5dcd44e1b15a5dcb6b14fb8e1b15a5d13b8e1b15a35ab53e1b33c54d786c56f2a5d1386c569787d1386c56977c91386c56976b19a6458bb8e1b15a5df26418bb8e1b15a5df26318bb8e1b15a5df262d8bb8e1b33c5513b8e1b15bca9753eec5fb8e1b1535ee38626e1b15c3e9744ee386c568d44e1b15a5e187c94fb8e1b15a5deb53ee386c56976b14f86c56977c99a53e1b0fa5df26458a62e1b15a5df26457f62ee386c56977c97e62e1b15b0e977c97c62ee386c56977c97b62ee386c56977c97862e1b15a5df26457524c0580) 0xee386c568d6b19124c0580 [] (bq 7 0x386c56c3a5dc353ee386c55f26f14fb8e1b15a5db053ee38626e1b45c54d7b8e1b0f35e1b15b0e976b19124c0580))))
noncomputable def U_25 : BT := (ns (ns (bq 32 0xee386c568744e1b15a5e5f44e1b15a5e5644e1b15a5e3844e1b15a5e3644ee315a5e3144e1b15a5e2544e1b15a361844e1b15a5e1744e1b15a5e1544e1b15a5e0744e1b15a5e0644e1b15a5e057c94fb8e1b15a5df153ee386c56977b94fb8e1b15a5ded53ee386c56977b14fbb17ee386c54d7b8e189b86c570fa5d13b8e1b15a351386c56978611386c56978551386c3e977c9eb53ee386c56977914fb8e1b15a5dde53ee386c56977654f86c5697861d453e1b15a5df27354f86c56977c9cb53ee386c56977299124c0580) 0xe1b0fa5e8d7c99124c0580 [] (bq 32 0xdff7326e1b6926e1b6826e1b5826e1b4d26e1b4626e1b4526e1b2cc54d7b8e1b1435ee386c44d7b8e1b1035f245fbd17ee38626e1b4a26e1b45c3cd786c570435e1b15bd0d786c56cd35e1b15b20d786c56c335e1b15ad8d786c56a3a5d13b8e1b15a5913b8e1b15a4513b8e1b15a4113b8e1b15a3d13bb17ee386c54d7b8e189b86c570f35e1b15b0e8d7c99124c0580)) 0xee373c56977c99124c0580 [] (ns (bq 32 0xe1b19c56978614f96e189b86ccf1535e1b15bca978554fb8e1b15a5e1153ee386c56978414fb8e1b15a5e0d53e1b33c54d786c56f2a5e0653ee38626e1b4ac56977f94fb8e1b15a5dfb53ee386c56977d14fb8e1b7635e1b76d171544ee386c56af44ee386c569944ee386c569844ee386c58d7b8e809bb8e649bb8e2c9bbc17ee85fb917ee05fb717ed85fb417ebf8626e1b7f26e1b75c56977c99124c0580) 0xe4f86c56978619124c0580 [] (ns (bq 32 0x3b6e189b86d609b86d173335ee386cc8d7b8e1b2d35ee38626e1b33cb0d7b8e189b86d172535ee386c8f1544ee386cccd7b8e1b2dc3d13b8e189b86d171535ee386c3cd786c56f4bc913b8e1b15bb913b8e1b15bb513b8e1b15bb113b8e1b15b9913b8e1b15b8913b8e1b15b7113b8e1b15b651386ccf1535e1b15bcac3a5d4fb8e1b33c5513b8e1b15bca8d53ee386c56979d54fb8e1b15a5e7053ee386c56979a54fb8e1b15a5e3053ee386c569787d9124c0580) 0xee386ccf15a5d9124c0580 [] (bq 7 0xee386c569794d4fb8e1b15a5e2153e1b15a5e21855f262ee386c56977c9a662eb386c56977c99a62ee386c56977c99462ee386d6715a5d9124c0580))))
noncomputable def U_26 : BT := (ns (ns (bq 32 0x386c56977c991464bb71e1b15a5df2645192c9c786c56977c991464b071e1b15a5df2645192bdc786c56f2a5d91464ad71e1b15a5df2645192b1c786c56977c991464ab71e1b15a5e5c7c91962e1b15a5df26450f2a5c786c56977c991464a771ee386c56977c99162e1b33c54d786c56f2a5d1386c56977c91386c56976b19153e1b15a5df255519289c786c56977c991464a171e1b15a5df264519281c786c56977c9914649f71e1b33c569744e1b15a5df264519279c786c56977c9914649c71e1b15a5df26451926dc786c56977c9914649a71e1b15a5df264519265c786c56977c9914649871ee386c56977c99162e1b15a5df264519259c786c56977c9914649571e1b15a5df264519251c7b8e1b6535e1b65d1715a5df224c0580) 0xe1b15a5e5e7c9082f00580 [] (bq 32 0xe1b15a5e497c94f86c56977c9915558b86c56977c99153e1b15a5df2555193b5c786c56977c991464ec71e7786c56977c99162e1b15a5df2645053a5c786c5697925f2464e671e1b15a5df264519379c7b8e1b15a5df26458b86ccf1535e1b15bca9744e1b15a5df244e1b15a5dac6454f86c56977c955464dd71e1b15a5df264519371c786c56977c991464da71e1b15a5df264519361c7b8e8b15a5df26458b9dc56977c991464d571e8b15a5df264519351c786c56977c991464d271e1b15a5df26451933dc786c56977c991464ce71e1b15a5df264519331c786c56977c991464c071e1b15a5df2645192fdc786c5697971f253e8b86c54d786c565e35e1b15925f25551962e1b15a5df26450f2f00580)) 0xe1b15a5e497c9913b40580 [] (ns (bq 32 0x386c56977c9555018b86c56977c9914f18b86c56977c9914e58b86c56977c99153e1b15a5df25553762e1b15a5df264536465c7a2e1b15a5df26451871e8b86c56977c99144dc7a2e1b1535e1b15a96977c99143dc79de1b15a5df26458b86c56979491386c5697925f24650871ee386c56977c99162e1b33c54d786c56f2a5d1386c56978411386c56977c91386c56976b19153e1b15a5df25551962e1b15a5df264508415c786c56977c9914650471e8b86c56977c991405c7a2e1b33c569753e8b86c56977c9913e9c79bc549b86c2e977c991464f771e1b15a5df2645193d5c7a2e1b15a5e186458b86c56e7a5d91464f371e8b86c569744e1b15a5e5e7c9913b80580) 0xe1b15a5dac645404640580 [] (ns (bq 32 0xe778626e1b4cc54d786c570b35e1b15b9cd786c56a1a5d13a2e1b15a0d13a2e1b1535e1b15a868044e1b15a5e5244e1b79c54d786c56c635e1b15a5cd786c56809251386c56979151386c56979111386c56978fd1386c56978f91386c56978f513a2e1b1535e1b15926327c94fa2e1b15a5d1386c569792513a2e1b1535e1b15925f26b14fa2e1b1535e1b15925ac6454f86c56977c95d5558b86c5697925f25458b86ccf1535e1b15bca9744e1b15a5e0d44e1b15a5df2645404640580) 0xe8386c56977c9554640580 [] (bq 7 0xe8b86c56f2a5d4f86ccf1535e1b15bca979254fa2e1b79c5513a2e1b15b1913b017e8b86c56977c9554640580))))
noncomputable def U_27 : BT := (ns (ns (bq 32 0xe8b86c56977794fa2e1b15a5dd953e8b86c56977294fa2e1b15a5dc553e8b86c55f26f14fa2e1b15a5db053e885fa017e778626e1b4cc54d786c570b35e1b15b9cd786c56a1a5d1386c56979cd1386c56979491386c56979251386c56978f9ac6458ba2e1b15a5df26418ba2e1b15a5d1386c5697961f26318ba2e1b15a5df26298b86c56977c9916218b86c56977c99161d8ba2e1b15a5df25f98ba2e1b15a5df25ed8ba2e1b15a5df25e18b86c5697925f253e1b15b9e976456762e1b0ba5df26456462e8b86c569744e1b15a5e497c95f62e1b15a5df26455d4640580) 0xe7715a5df277d914640580 [] (bq 32 0x3a2e1b15a2913a2e1b1535e1b15a8a8744e1b15a5e8444e7715a5e8044e1b15a5e7344e1b15a5e6d44e1b0ba5e6444e1b15a5e6344e1b15abcd786c56999791386c56999711386c56979611386c56979491386c56979451386c56979351386c56979291386de71535e1b15a5cd786c56809251386c56979151386c56979111386c56978fd1386c56978f91386c56978f5139dc56978c91386c5697839f253e8b86c56977b54fa2e1b15a5deb53e8b86c56977a54fa2e1b15a5de453e8b96c569777d914640580)) 0xe8b86c568d7c9914640580 [] (ns (bq 32 0x384dcc9b86d909b86d8c9b86d549b86d309b86d109b86d0c9b9dcf09b86ca31535e8b86c4cd7a2e1b1135e8b86c3cd7a2e1b0e35f185fc5e189b86d409b86ccc9b86c570b35e1b15c28d786c570335e1b15be4d786c56e735e1b15b78d786c56d735e1b15b44d786c56cb35e1b15b1cd786c56c235e1b15a88d786c56a135e1b15a769744e8b86c56907c9914640580) 0xe8b73c56977c9914640580 [] (ns (bq 32 0x39de1b15a5e1053e8b86c56978354fa2e1b15a5dfe53e8b86c56977ed4fa2e1b7735e8b86dd8d786ddb4cc551386ddf15c2d13a2e1b15abd13a217e8386c569944ed45fa8e889bb8e809bc517eb39d26e8b9726e839626e8b9526e8b9226e8b8a26ec05fa417e8c5fa217e845fa017e745f9b17e3f8626e1b8426e1b74c56977c9914640580) 0xe8b86c5697841914640580 [] (bq 7 0x386ccf1535e1b15bca979254fa2e1b15a5e3053e8b86c56978814fa2e1b15a5d1386c569794a1f53e8b86c5697845914640580))))
noncomputable def U_28 : BT := (ns (ns (bq 32 0x39de189b86d549b86d333335e8b86ca4d786ccf2835e8b8626e1b4cc94d7a2e1b23c5513a2e1b3335e1b3326e1b29c570b44e885fa017e778626e1b4cc54d786c570bbc91396e189b86ccf1535e1b15bcae744e8b86c56e644e8b86c56e244e8b86c56dc44e885fa0e1b15b651386ccf1535e1b15bcaa1a5d4fa2e1b15a5e7553e8b86c56979c14fa2e1b15a5e6953e1b15a5e759794f86ccf1535e1b15bea97949914640580) 0xe8386ccf15a5d914640580 [] (bq 32 0x3b8e8b15a5df277d8bb8e8b86c56976b18ba2e1b15a5d1386c5697949f26699171ee3a2e1b15a5df2629c7b8e8b86c569753ee386c5697925f2555c7a2e1b15a5df26454f71e8b86c56977c99150dc7b8e1b15a5df26454071e8b86c56977c9914c1c7a2e1b15a5df26451f71e8b86d9cd7a2e1b6535e1b65d331544e1b67c570ba5d4fa217e8386c54d786c56a535e1b15a66979714fa2e1b15a5e5353eb386c56979494fac17eab8626e1b6b26e1b60c56979254fa2e1b1535e1b15b9e97885f262e8b86c56977c9a662e8b86d64d786d5b4c35e8b86ccf15a5d914640580)) 0xee3a2e1b15a5deb6440580 [] (ns (bq 32 0xe885f86c56977c9914658b15a5df26451924c1271e1b15a5df244e1b15a5dac64519035c786c56977c9914640c71e1b15a5df26449302dc786a5df26451924c0901a03b8e8b86ccf1553ee3a2e1b15bca9762f17b826ee3ace88d7b8e889bb8e809bb8e778635ee386d30d7a2e189b86d3345c5513b8e8b86c3d13b8e1b15c2d13b8e1b15b9d13a2e1b15b0d13b8e1b1535e1b15b0ea1a5d4fb8e8b86c568d53ee3a2c5697a014fb8e1b15a5e5253ee386c56979254fb8e8b15a5e3253e8b86c54d786c56e7a5e1553e8b86c5697819f26440580) 0xe1b15a5df2645190540680 [] (bq 6 0x315a5df2645190841e71e1a977c99146493075c786c56977c99124d8b15a5df2644930781b71e1b15a5df26451962c56977c9914641e0600680)))
noncomputable def U_29 : BT := (ns (bq 32 0xe1b15a5df26451f62e1b33c54d786c56f2a5d1386c569c35e885f8d17e1b15a5cd786a5e647c91386c56976b19153e1b15a5df25551962e1b15a5df26450862e1b15a5df2644e962e1b15a5df2464bc62e1b15a5d91464a962e1b157c9554649362e1b157c9914645f085c7a2c569735c5697978d715a5e327c9914658bb8c56977c99153ccf1526c56f2a5cd715a5df235c56976b19144e1b1526c56977c8d7157c9915551953c56977c9914214f15a5df2644e953c56977c9913549362c56977c9914647d62c56977c9914646f0780680) 0xee386c56977c9910840680 [] (bq 9 0xe1b157c9554649362e1b157c9914645f62e1a977c9914644f0e1c786a5df26451924c3471e1b15a5df26451962e1b15a5df2644e90c5c786c55f25551924c3071e1b15a5d914649362e1a976451924c4f0a80680))
noncomputable def U_30 : BT := (ns (bq 32 0x386ccc9b86bca9735e1a977c8d786a5dac6451386c549b86a5df25551953e1a977c9914214f86a5df2644e953e1a97645192a49362e1a977c9914646f13dc786a5df26451924c4c71e1b15a5d914649312dc786c56977c9914644471e1b15a5df264519109c786c56977c9914644171e8b15a5df26451962e1b157c95546493101c7b8e1b15a5df26458b86ccf1535e1b15bca9744e1b15a5e1044e885f9d17e1b15a5cd786a5e647c91386c56976b19153e1b15a5df244e1b157c9915551962e1b15a5df26450862e1b15a5df2644e962e1b15a5df2644d562e1b15a5df2464bc0e00680) 0xee386a5df26449313c0680 [] (bq 9 0xe1b157c9192f09362e1b157c9914647d62e1b157c9914646f17dc786c55f26451924c5871e1b15a5d914649314dc7a2e189ba2c569735e1a97979f26451962e1a977c991464a213c0680))
noncomputable def U_31 : BT := (ns (bq 32 0xe1b15a5df2644e962e1b15a5df2644d562e1b15a5df2464bc62e1b15a5d91464a962e1b33a5d9144e1b157c955464931bdc786c569735e1a97991f2645191b9c786c56977c9914658b86c56977c9192f06c71e1b15a5df26451919dc786a5df26451924c6371e8b86c54d7a2c569735e1b15979f26451962e1b157c991464b362ee386c55f26454f86c55f26453053e1b157c9a644e1b33c54d786c56f235e1b158c0d7c5e189b86c749ba217e1b1526e1a647c8d786c55ac6451386c55f25551953e1b157c9914214f867c991464f753e1b157c9913a49317c0680) 0xe1a977c991464f71bc0680 [] (bq 9 0x3a217e805f86c569735e1a97991f244e1b15a5dac6454f86a5df26456453e1b15a5df244e1b157c9915551962e1b15a5df2645081bc0680))
noncomputable def U_32 : BT := (ns (bq 32 0xe8b15a5df26451962e1b157c95546493225c786c56977c9914648871e1b15a5df264519205c786c56977c9914648071ee386c56977c99162e1b33c54d786c56f235e1b15b8a9744f178626e885f9f17e1b15a5cd786a5e647c91386c56976b19153e1b15a5df25551962e1b15a5df26450862e1a977c991464f762e1b15a5df2644e962e1b15a5df2464bc62e1b15a5d91464a962e1b157c955464931f5c786ccf15a5d1386c56977c9914647871ee386c56977c99162e1b15a5e5c7c94f86ccf1535e1b15bc8d786c56d9a5d1386c569935f178626e1b50a5df2645191bc0680) 0xe1b15a5df2645192280680 [] (bq 9 0xe1b15a5d913a4a962e1b15a5d914649d62e1b157c9554649324dc786c56977c9914649271f178626e1b15a5df264519245c786c56977c9914649071ee386c56977c99162e1b15a5df26451923c0680))
noncomputable def U_33 : BT := (ns (bq 32 0x386c55f25551953e1a977c9913dcd562e1b15a5df2644cd62e1b15a5df2644c662e1b15a5df244e1b157c99144e1b157c955464c462ee386c56977c94f86c56977c94f53e1b33c54d786c56f2a5d1386c56af35f178626e1b15a5cd786a5e647c91386c56976b11386c55f25551953e1b15a5df24214f86a5df2464f753e1b15a5df23a54f86c56977c8d52f18b86c56977c9192d58b86c5697645192d18b86c5697645192b58bb8e1b15a5d9153f178626e1b15a5cd786a5e646451386c569735e1b157c8d786c55915551953e1b15a5d91420a924c0680) 0xe1b157c991554d524c0680 [] (bq 9 0xe1b33c54d786c56f2a5d13c5e189b86cf49ba217e1b15a5cd786a5e647c91386c56976b19153e1b15a5df2554d524c0680))
noncomputable def U_34 : BT := (ns (bq 32 0x386bca9735e1a977f8d786a5df235e1a976b19144e1b157c9554654f86a5df2645083dd8b86c56978619153e1b157c9554654f86a5df2644f73cd8b86c56977c9913b98b86ccf1535e1b15bca9744e1b79c54d786c570235e1b15b18d786c56a535ecc5fa217e1b15a5cd786c56807c91386c56976b19153e1b15a5df244e1b157c9915554f86c55f25551953e1a977c9913dce962e1b15a5df26454f86c56977c91386c55f26455553e1b157c955464e662e1a977c991464e462e1b15a5df2644e162e1a977c991464db24c0680) 0xe1b33a5d91464f724c0680 [] (bq 9 0x386c56977c9914198b86c55f2555194098b86c56977c9914058b86c56977c9913fd8b86ccf15a5d1386c56977c9913e98bb8e189b86d2a977c99153e1a977c991514f724c0680))
noncomputable def U_35 : BT := (ns (bq 32 0xe1b157c98344e1b157c98044e1b157c96744e1b157c96444e1b157c9555554f86c55f25555353e1b157c9555494f86c55f25555153e1b157c9555154f86a5df26453b53e1b157c9554651962e1b15a5df26451862e1a977c9914651562e1b15a5df26451462e1b15a5df26451262e1b15a5df26451062e1b15a5df26450f62e1b6bc569744e1b15a5e5e44e1b15a5e247c94f86c56977c99d53e1b33c54d786c56f2a5d13c5e189ba217e1b15a5cd786a5e647c91386c56976b19153e1b15a5df260d4f86c56977c91386c55f26455553e1b157c9554650824c0680) 0xe1b156b1915551924c0680 [] (bq 9 0xe1b157c9df44e1b157c9d344e1b15a5cd786c55f26b11386c55f26751386ccf1535e1b15bc8d7a217e1b157c9915551924c0680))
noncomputable def U_36 : BT := (ns (bq 32 0x386c56f2a5d13c517f005fb817eb05faa17e885f9617e1b8626e1b7926e1b6b26e1b6026e1b5026e1b4a26e1b3326e1b15c54d786c570735e1b15c08d786c56f235e1b15b3cd786c56c635e1b15a94d7a217e1b15a5cd786c568035e1b15990d786c565e35e1b15924d786c563235e1b15890d786c561d35e1b15861f25551924c0680) 0xe1b33c56975551924c0680 [] (bq 9 0xe1b15a5dac6454f86c56977c98c53e1b15a5df26294f86c56977c97e53e1b15a5df25ed4f86c56977c97853e1a977c9915954f86c56977c95f53e1b157c9915651924c0680))
noncomputable def U_37 : BT := (ns (bq 32 0x37317d8b1526e1b1226e1b0f26c56ff26e1ad326e1ab226e1ab1a5cd7c5e189b86c549b86a5e9235e1b15a34d786c568735e1b15a04d786c567835e1a97994d786a5e6435e1a97930d786c564335c56978c5f244e1b15a5ded44e1b15a5deb44e1b15a5de444e1b15a5dde44e1b15a5dd944e1a977c9d644e1a977c9d544e1b33a5dd344e1b15a5dca44e1b15a5dc544e1b157c9bc44e1b15a5db06451924c0680) 0xe1b15a5df26451924c0680 [] (bq 9 0xe1b1d26e1b1c26ecc5fa217e805f9f17e745f9917e3715a5df26451924c0680))
noncomputable def U_38 : BT := (ns (bq 32 0xe1b15bc8d786c56e635e1b15b88d786c56dc35e1b15b669744e1b15a5e7544e1b15a5e7044e1b15a5e6944e1b3326e1adca5e6444e1b15a5e3044e1b15a5e1f44e1b15a5e1144e1b15a5e1044e1b15a5e0d44e1b15a5dfe44e1b15a5dfb44e1b76c54d786c570135e1b15abcd786c569c35e1b15a64d7c517efc5fb517e238626e1b7826e1b6a26e1b4f26e1b4e26e1b4726e1b3da5df26451924c0680) 0xe8b15bca976451924c0680 [] (bq 9 0x386c56977c9a653f178626e1b6bcccd786db49b86d649ba217e1b3326e1b2526e1b23c56976451924c0680))
noncomputable def U_39 : BT := (ns (bq 32 0xe1b15a5e3244e8b15a5df26451962e1b15a5d91464ad2a5c786c56977c991464a271ee386ccf1544ee386c56f2a5d4fb8e889bb817ecc5fa817e2f8626e1b45c54d7b8e1b0f35e1b15b0e9744ee386c54d786c5697a351386c56978551386c5697819f253ee386c56977ad4fb8e1b15a5dac53e1b15a5df26699162ee386c56977c94f86c56977c9916298bb8e1b15a5df253ee386c55f26455562e1b15a5df26454f62e1b15a5df26454362e1b15a5df26453062e1b15a5df26451f62e1b65c569744e1b15a5e5c44e1b15a5e537c91924c0680) 0xe1b15a5e5e645192a40680 [] (bq 9 0x386c56978c9f26458ba2c56977c9914658b86c56977c991374d571e8b86c569744e1b15a5e5e7c94fa2c56977c991464bc71e1b15a5df2645192cdc786c56977c991464ad71e8b86c5697645192a40680))
noncomputable def U_40 : BT := (ns (bq 32 0x386c56978c9f253e8b86c54d7a2c569735e1b15978d786c564935e1b158c9f26455562e8b15a5df26454562e1b15a5df26454262e1b15a5df26454062e8b15a5df264519465c786c5697979f26458b86c56977c9914650f71e8b86c569744e1b15a5e5e44e1b15a5e327c99162e1b15a5df26454262e1b15a5e5e7c94fa2c56977c9914650871e885f86c56977c9914650571e8b15a5df264519409c7a2c569735e1a97978d786a5e327c991464f771e1b15a5df2645193d1c7a2c56977c991464f371e8b86c569744e1b15a5e5e44e1b15a5e327c99162e8b15a5df2645193a5c786c56977c991464dd71e8b86c56977c9913540680) 0xe1b15a5e497c9554640680 [] (bq 9 0x3a2c56977c9916458ba2c56977c9916198ba2c56977c99160d8b86c56977c9915a18b86c5697979f253e8b15a5df26456762e8b15a5df26456462e8b86c569744e1b15a5e5e7c9554640680))
noncomputable def U_41 : BT := (ns (bq 32 0xe1b15a5e5a44e1b15a5e5244e1b15a5e4f44e1b15a5e4e44e1b15a5cd786a5e5e9311386c56979251386c569735e1b1597a4344e1b15a5e3b44e1b15a5e3a44e1b15a5e3544f178626e885f86c56978c91315a5e328c51386c56978a113a2c569789113a2c569786113a2c56977c9f253e885f86c56977c9e153e8b15a5df277d4f86c56978c9d953e8b15a5df274d4f86c56977c9b153e8b86c569744e1b15a5e5e44e1b15a5e3244e8b15a5df26b14fa2c56977c99d53e1b15a5df2661914640680) 0xe1b15a5e5c7c9914640680 [] (bq 9 0x3a217e1b15a5e8344e8b15a5e8044e8b8626e8b15a5e6444f178626e885f86c569735e1a979925e7c9914640680))
noncomputable def U_42 : BT := (ns (bq 32 0xee05fb117eb05fa617e8ba226e8b9626ec45fa217e805f9f17e745f9717e378626e1b8226e8b7926e8b6b26e8b5026e1b4c26e8b4a26e1b3c26e8b3326e8b15c54d7a217e1b15c2cd7a2c570735e8b15c08d7a2c56f235e1b15b9cd7a2c56cf35e8b15b18d7a2c56a535e1b15a86977c9914640680) 0xef7a2c56977c9914640680 [] (bq 9 0xe8b86c56f2a5d4f86ccf1535e1b15bca979794f86ccf1535e1b15bca978c94fc617f145fc117f03a2c56977c9914640680))
noncomputable def U_43 : BT := (bq 31 0x3a2e1b15a5d1386c56979791386c56978c9f26451971ee386c56977c99162e1b33c54d786c56f2a5d13c5e189ba217e1b15a5cd786a5e647c91386c56976b19153e1b15a5df244e1b157c9915551962e1b15a5df26450862e1a977c991464f762e1b15a5df2644e962e1b15a5df2644d562e1b15a5df2464bc62e1b15a5d91464a924dc786c56977c9914647d71e1b15a5df2645191bdc786c55f26451924c5f71e1a977c9914649313dc786c56977c9914643871e1b15a5df264519085c715a5df26451924c1e01e03b8e8b86c569753ee386c56979794fb8e1b15a5e327c99171eb38626e1b6bc5697979f24640680)
noncomputable def U_44 : BT := (ns (ns (bq 32 0xe1b15a5df25551924dcb86c56977c9914646f72e1b15a5df2645190e01e81e1b15a5df26451924c1d81e1b15a5df26451924c1c81e1b15a5df26451924dcb86c56977c99124c1e06e0786c56977c9914649306a0786c56977c991464930660786c56977c9914649372e1b15a5df2645190781881e1b15a5df2645193ddcb86c56977c9914649372e1b15a5df2645191bdcb86c56977c991464380560786c56977c9914649372e1b15a5df2645191bc1481e8b86c56977c991465cb86c56977c9914649304a0786c56977c991464930460786c56977c991464930420786c56977c9914649303e0786c56977c91786c56976b1914649372e1b15a5df2645190e00d81e1b15a5df26451924dcb86c56977c9914646f03207b8e1b15a5df26458f86c56977c9914649302e0786c56977c9914649302a0786c56977c991464930260786c56977c991464930000690) 0x386c56976b191464930780690 [] (bq 32 0xe1b15a5df2645190e03581e1b15a5df26451924c3481e1b15a5df26451924dcb86c56977c991464380ce0786c56977c9914649372e1b15a5df2645190e03181e1b15a5df26455386c56977c955464930c20786c56977c991464930be0786c56977c991464930ba0786c56977c991464930b60786c56977c9914649372e1b15a5d914649313c2a81e1b15a5df26451924c2781e1b15a5df26451924c2481e8b86c56977c991465cbb8e1b15a5df26458f86c56977c99147d8f86ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6455386c56977c9554649372e1b15a5df2645191bdcb86c56977c991464380860786c56977c991464930820786c56977c9914649307e07a2e1b15a5df26451972ee386c56977c99163e1b33c54db86c56f2a5d1786c56977c991464930780690)) 0x386c56977c991464930d40690 [] (ns (bq 32 0xe1b15a5df26615386c56977c9916458f86c56977c99160d8f86c56977c99159d8f86c56977c9915918f86c56977c9915558f86c56977c9915158f86c56977c9914651972e1b15a5df264519421cb86c56977c9914650272e1b15a5df2645193ddcb86c56977c991464f372e1b15a5df2645193a5cb86c56977c991464d572e1b15a5df2645192f1cb86c56977c991464a972ee386c56977c99163e1b33c54db86c56f2a5d1786c56978411786c56977c91786c56976b19154e1b15a5df25551963e1b15a5df26450863e1b15a5df2644e924dcb86c56977c9914648972e1b15a5df2645191f5cb86c56977c9914646f72e1b15a5df26451917dcb86c56977c9914644f72e1b15a5df264519101cb86c56977c991464380e00690) 0x386c56977c99d645190e00690 [] (bq 6 0xe1b15a5e1845e1b15a5e1045e1b15a5df27c95386c56977c9df54e1b15a5df274d5386c56977c9ac645190e00690)))
noncomputable def U_45 : BT := (ns (ns (bq 32 0xe1b15a5df2645191bc4081e1b15a5df26451924c3f81e1b15a5df26451924c3e81e1b15a5df26451924c3b81f1463c018ee063ac18e88639d18e586386e189f86de49f86dac9f86d409f86d289f86d209f86cf09f86ccc9f86c571536e1b15c1cdb86c570236e1b15bc8db86c56cf36e1b15b18db86c56a536e1b15a7cdb86c5697a5d1786c5697a011786c56979911786c56979791786c56978c9f2645190e00690) 0x386c56977c955464931000690 [] (bq 32 0xe1b15a5df26451924c5481e1b15bca9745e1b15a5df26451924c5381e1b15a5df26451924c5281e1b15a5df26451924c5181e8b86c56977c991465cb86c56977c991464a272ee386c56977c99163e1b33c54db86c56f2a5d1786c56977c91786c56976b19154e1b15a5df25551924dcb86c56977c9914646f13e0786c56977c9914649313a0786c56977c991464931320786ccf15a5d1786c56977c9914649312e0786c56977c991464931260786c56977c9914649311e0786c56977c99d6451972e1b15a5df26451924c4481e1b15a5df26451924c4281e1b15a5e187c991465cb86c56977c9914649310607a2e1b15a5df26451972ee386c56977c99163e1b33c54db86c56f2a5d1786c56978451786c56977c91786c56976b191464931000690)) 0x386c56977c991464931540690 [] (ns (bq 32 0x386c56977c9914648972e1b15a5df2645191f5cb86c56977c9914646f1be0786c56977c9914649372e1b15a5df2645191bc6e81e1b15a5df2645192f1cb86c56977c991464931b20786c56977c9914649372e1b15a5df2645191bc6a81e1b15a5df26451924c6781e1b15a5df26451924c6481e1b15a5df26451924c6381e1b15a5df26451924c6281e8b86c56977c991465cbb8e1b15a5df26458f86c56977c9914c18f86c56977c9a654e1b33c54db86c56f2a5d1786c56978c11786c56977c91786c56976b19154e1b15a5df25551963e1b15a5df26450863e1b15a5df2644e924dcb86c56977c9914646f17e0786c56977c9914649317a0786c56977c991464931760786c56977c9914649316e0786c56977c991464931660786c56977c991464931620786c56977c991464931580690) 0x386c56977c955464931bc0690 [] (bq 6 0xe1b33c54db86c56f236e1b15b669745e1b15a64db86c56977c91786c56976b191464931bc0690)))
noncomputable def U_46 : BT := (ns (ns (bq 32 0xe1b15a64db86c5697a5d1786c5697a011786c56979911786c56979791786c56979711786c56978e91786c56978c91786c56978911786c56978611786c56977c9f254e1b15a5df277d5386c56977c9d354e1b15a5df26b15386c56977c99d54e1b15a5df26459163e1b15a5df26458363e1b15a5df26456763e1b15a5df26456463e1b15a5df26455563e1b15a5df26454563e1b15a5df26453e63e1b15a5df264519465cb86c56977c9914650872e1b15a5df264519409cb86c56977c991464f772e1b15a5df2645193cdcb86c56977c991464e972e1b15a5df264519355cb86c56977c991464bc72e1b15a5df2645192a5cbb8e1b15a5df2644931bc0690) 0x386c56a5a5df2645191bc0690 [] (bq 32 0xee386c56977c99163e1b33c54db86c56f236e1b15b8a9745e1b15a5df245e1b15a5dac6455386c56977c955464931f60786c56977c991464931f20786ccf15a5df26451972e1b33c569745e1b15a5df26451924c7881e1b15a5df26451924c7281f1463c018ee063ac18e8863a018e586386e189f86de49f86dac9f86d409f86d289f86ccc9f86c571536e1b15c1cdb86c570236e1b15bc8db86c56d936e1b15b3cdb86c56c6a5df2645191bc0690)) 0x3a2e1b15a5df2645191f40690 [] (ns (bq 32 0xe1b33c54db86c56f2a5d1786c56977c91786c56976b19154e1b15a5df25551924c9381e1b6bc56977c991465cb86c56977c9914649324a07c5e1b15a5df26451972e1b15a5df26451924c9181e1b15a5df26451924c9081ee386c56977c991465cbb8e1b15a5df26458f86c56977c9914649323e0786c56977c991464932360786c56977c9914649322a07a2e1b15a5df26451972ee386c56977c99163e1b15a5df26454363e1b15a5e537c95386ccf1536e1b15bc8db86c56e6a5d1786c56977c91786c56976b19154e1b15a5df25551924c8981e1b4ac54db86c56c6a5df26451972e1b15a5df26451924c8881e1b15a5df26451924c8381e1b15a5df26451924c8181e1b79c56977c991465cb86c56977c991464932000690) 0x3b8e1b15a5df26449324c0690 [] (bq 6 0xe1b15a5df264519299cb86c56977c991464a572e1b15a5df26451928dcb86c56977c991464a272e1b15a5df264519275cb86c56977c9914649724c0690)))
noncomputable def U_47 : BT := (ns (ns (bq 32 0x386c56977c955464c472e1b15a5df26451930dcb86c56977c991464c272e1b15a5df264519305cb86c56977c991464be72ee386c56977c99163e1b15a5df26454f63e1b33c54db86c56f2a5d1786c56af36e1b15a5df245e1b15a5dac6455386c56977c91786c55f2645554658f86c56977c9914218f86c56977c9913a4bc72e1b15a5df2645192e9cb86c56977c991464b972e1b15a5df2645192d9cb86c56977c991464b572e1b15a5df245e1b15a5dac645192d1cb86c56977c991464b372e1b15a5df2645192b9cb86c56977c991464ad72e1b15a5df2645192a9cbb8e1b15a5df26458f86ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6455386c56977c955464a924c0690) 0x386c56977c991464c424c0690 [] (bq 32 0x386ccf1536e1b15bca9745e1b79c54db86c569736e1b15a01f245e1b15a5dac6455386c56977c9554658f86c56977c9913dce972e1b15a5df26455386c56977c955464e672e1b15a5df264519395cb86c56977c991464e472e1b15a5df245e1b15a5dac6451938dcb86c56977c991464e172e1b15a5df26451937dcb86c56977c991464dd72e1b15a5df26451936dcb86c56977c991464d972e1b15a5df26451935dcbb8e1b15a5df26458f86ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6455386c56977c955464d572e1b15a5df264519351cb86c56977c991464d172e1b15a5df264519335cb86c56977c991464cb72e1b15a5df264519321cb86c56977c991464c624c0690)) 0x386c5697861f2644e924c0690 [] (ns (bq 32 0xe1b33c569745e1b15a5df2645193e9cbb8e189f86d2b15a5df26458f86c56977c9915158f86ccf1536e1b15bca9745e1b15a5dfe45e1b1527e1b07a5df245e1b15a5dac6455386c56977c9554658f86c56977c991420f772e1b15a5df2645193d9cb86c56977c991464f472ee386c569745e1b15a5e187c99163e1b33c54db86c56f2a5d1786c56978911786c56978611786c56977c91786c569777d1786c56976b19154e1b15a5df25551963e1b15a5df2644f73cdcb86c56977c991464f272e1b15a5df2645193c5cb86c56977c991464f072e1b15a96977c99163e1b15a5df2645193b9cbb8e1b15a5df2644e924c0690) 0x386ccf15a5df2644fa24c0690 [] (bq 6 0x386c56976b19154e1b15a5df255519409cb86de715a5df26458f86c56977c9914650172e1b15a5df2645193fdcb86c56977c991464fc24c0690)))
noncomputable def U_48 : BT := (ns (ns (bq 32 0xe1b15a5df245e1b15a5dac6455386c56977c9554651972e1b6bc56977c99163e1b15a5df264519461cb86c56977c9914651672e1b15a5df264519455cb86c56977c9914651472e1b15a5df264519449cb86c56977c9914651072e1b15a5e5e7c99163e1b15a5df26451943dcbb8e1b15a5d1786c5697861f26458f86daf15a5d1786c56979791786c5697891f254e1b15a5df26755386ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6455386c56977c98354e1b15a5df255519421cb86c56f2a5d1786c56977c9914650672e1b15a5df264519415cb86c56977c9914650372ee386c56977c99163e1b33c54db86c56f2a5d1786c5697835914650224c0690) 0x386c56f2a5d914651924c0690 [] (bq 32 0xe1b15a5df25555563e1b15a5df26455386c56977c95554d8f86c56977c99154e1b15a5df25555263e1b15a5df245e1b15a5dac6455386c56977c9555458f86c56977c99153d8f86c56977c9915218f86ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6455386c56977c9555158f86c56977c9915118f86c56977c99150d8f86c56977c9915098f86c56977c9915058f86c56977c9915018f86c56977c9914fd8f86c56977c9914f98f86c56977c9914ed8f86c56977c9914e18f86c56977c9914d58f86c56977c9914c18f86c56977c99149d8f86c56977c9914818f86c56977c99147d8f86c56977c9914758f86c56977c9914718f86ccf15a5d914651924c0690)) 0x386c56977c9645551924c0690 [] (ns (bq 32 0x386c570736e1b15c08db86c56f236e1b15b3cdb86c56c636e1b15a94db86c5697a5d1786c5697a011786c56979911786c56979791786c56979251786c56978c91786c56978911786c56978751786c56978611786c56977c9f254e1b15a5df277d5386c56977c9d354e1b15a5df26b15386c56977c99d54e1b33c54db86c56f2a5d1786de71536e1b15b18db86c569736e1b15a00db86c56327c91786c569736e1b157c9ac6455386c56977c98354e1b15a5df26015386c56977c9675551924c0690) 0x386c5715a5df25551924c0690 [] (bq 6 0x386de49f86dac9f86d809f86d409f86d289f86ccf15a5df25551924c0690)))
noncomputable def U_49 : BT := (ns (ns (bq 32 0x386c56977c9915b18f86ccf15a5d1786c56977c9915a98f86c56977c9915a58f86c56977c9915a18f86c5697979f254e1b33c54db86c56f2a5d1786c56978911786c56978611786c56977c91786c569777d1786c56976b19159d8f86c56977c9915998f86c56977c9915958f86ccf1536e1b15bca9745e1b15a5dfb45e1b15a5df245e1b15a5dac6456463e1b15a5df26456363e1b15a5df26456263e1b15a96977c95386c56977c99157d8f86c56977c9915658fc518f0063b818eb063aa18e886396e1b15a5df25551924c0690) 0x386c56977c9915bd1924c0690 [] (bq 32 0x386c56977c99854e1b15a5df26595386ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6459163e1b15a5df26458d63f0386c56977c95386c56977c9916318fb8e1b15a5df254e1b15a5df26458a63e1b15a5df26458663e1b15a5df26458463eb386c56977c95386ccf1536e1b15bca9745e1b15a5e1f45e1b15a5df245e1b15a5dac6458363e1b15a5df26458063e1b15b1a977c95386c56977c9915f98f86c5702a5df254e1b15a5df26457b63e1b79c56977c95386c56977c9915e18f86c56977c9915d98f86c56977c9915d18f86c56977c9915cd8f86c56f2a5d1786c56977c9915c98f86c56977c9915c51924c0690)) 0x386c56977c9996451924c0690 [] (ns (bq 32 0x386c56f236e1b15b3cdb86c56c636e1b15a94db86c5697a5d1786c5697a011786c56979d51786c56979911786c56979791786c56978c91786c56978911786c56978611786c56977c91786c569777d1786c569774d1786c56977451786c56977391786c56976b1ac54e1b15a5df245e1b15a5dac6a15386c56977c91786c56976b1a754e1b15a5df26995386c56977c99f54e1b15a5df26795386ccf1536e1b15bca9745e1b15a5df245e1b15a5dac6755386c56977c99c54e1b15a5df266d5386c56977c99a6451924c0690) 0x386c5702a5dac6451924c0690 [] (bq 6 0xe1b5027e1b4a27e1b3327e1b2327e1b15c54db86c5707a5dac6451924c0690)))
noncomputable def U_50 : BT := (ns (ns (bq 32 0xe1b15a5e3245e1b15a5df27655386c56977c9d854e1b15a5df275d5386c56977c9d654e1b15a5df27555386c56977c9d454e1b33c54db86c56f2a5d1786c56977c9d354e1b15a5df27495386c56977c9d154e1b15a5df27395386c56cfa5d1786c56977c9ca54e1b15b1a9745e1b15a5df27155386c569736e1b15891f26f15386c56977c9b554e1b15a5df26c55386c56a5a5d1786c56977c9b054f1463c018ee063ac18e88639618e506386e189f86de715a5dac6451924c0690) 0x386c56977c9de6451924c0690 [] (bq 32 0x386c56978911786c56978851786c569787d1786c56978791786c56978751786c56978691786c56978611786c56978551786c569784d1786c56978451786c56978411786c56978351786c56978311786c569782d1786c56978191786c56978051786c56977f91786c56977ed1786c56977c9f254e1b15a5df27bd53c0e1b15a5d1786c56977c9ed54ee386c569745e1b15a5df27ad53ace1b15a5d1786c56977c9e454e1b15a5df27855396e189f86ccf1536e1b15bca9745e1b15a5df277d5386de715a5dde6451924c0690)) 0x386c5697899f26451924c0690 [] (ns (bq 32 0x386c56979c11786c56979b91786c56979b11786c56979ad1786c56979a51786c56979951786c56979911786c56979891786c56979851786c56979811786c56979791786c56979711786c56979691786c569794d1786c56979491786c56979411786c569793d1786c56979391786c56979311786c56979251786c569790d1786c56978ed1786c56978e91786c56978e51786c56978d51786c56978d11786c56978cd1786c56978c91786c56978c51786c56978c11786c56978a11786c569789df26451924c0690) 0x386c56979d5f26451924c0690 [] (bq 6 0x386c5697a0517c0e1b1536e1b15a94db86c549f15c1e97a011786c56979e1f26451924c0690)))
noncomputable def U_51 : BT := (ns (ns (bq 32 0x386c56ca36e1b15b24db86c56c636e1b15b14db86c56c436e1b15b0cdb86c56c136e1b15b00db86c56bf36e1b15af8db86c56bc36e1b15adcdb86c56b236e1b15ac4db86c56b036e1b15abcdb86c56a836e1b15a98db86c56a536e1b15a90db86c56a136e1b15a80db86c569f36e1b15a70db86c569b36e1b15a64db86c5697a5d1786c5697a4917b8e1b1536e1b15a5e8d45eb386c54db86c5697a1df26451924c0690) 0x386c56cca5df26451924c0690 [] (bq 32 0x386c689f86c649f86c571536e1b15c48dbb8e189f86c570f36e1b15c30db86c570b36e1b15c20db86c570736e1b15c18db86c570536e1b15c08db86c570136e1b15c00db86c56ff36e1b15bf8db86c56fc36e1b15bd8db86c56f236e1b15b9cdb86c56e636e1b15b94db86c56e236e1b15b7cdb86c56dc36e1b15b64db86c56d336e1b15b48db86c56d036e1b15b3cdb86c56cea5df26451924c0690)) 0x386c6f15a5df26451924c0690 [] (ns (bq 32 0x386d889f86d809f86d689f86d649f86d449f86d409f86d3c9f86d389f86d309f86d2c9f86d289f86d249f86d209f86d1c9f86d149f86d089f86d049f86d009f86cf49f86cf09f86cec9f86ce49f86ce09f86cd89f86cd49f86ccc9f86cc09f86c949f86c909f86c8c9f86c749f86c7315a5df26451924c0690) 0x386d9715a5df26451924c0690 [] (bq 6 0x379dcc9f86dc89f86db49f86db09f86dac9f86dab15a5df26451924c0690)))
noncomputable def U_52 : BT := (ns (ns (bq 32 0xeb463ac18eac63aa18ea063a618e9463a218e80639f18e74639918e5c639618e54639418e4c639218e40638d18e2c638a18e206386e189f86e149f86e089f86e009f86df49f86dec9f86de49f86de09f86ddb15a5df26451924c0690) 0x3b1e1b15a5df26451924c0690 [] (bq 32 0x386ccf1536e1b15bca979795386ccf1536e1b15bca978c95396e189f86ccf1536e1b15bca978915396e189f86ccf1536e1b15bca9786153c0e1b79c551786ddb15c1d1786de715a9517ca18f2463c818f1c63c618f1463c418f0c63c218f0463c018efc63be18ef463bb18ee063b518ecc63b2e1b15a5df26451924c0690)) 0x386c56dca5e646451924c0690 [] (ns (bq 32 0x3a218e586386e189f86de49f86dac9f86d649f86d409f86d289f86ccc9f86c571536e1b15c1cdb86c570536e1b15c08db86c56fc36e1b15bd8db86c56f2bc91786c56f2b951786c56f2b491786ccf1536e1b15bcacf45e1b33c54db86c56f2b191786ccf1536e1b15bcaa545e1b33c54db86c56f2a5e9754e1b33c54db86c56f2a5e8054e1b15bca979c15386ccf15a5e6954e1b33c54db86c56f2a5e646451924c0690) 0x3a6e1b15bca976451924c0690 [] (bq 6 0xe1b25c570745e1b33c570245f1463c018ee063ace1b15bca976451924c0690)))
noncomputable def U_53 : BT := (ns (ns (bq 32 0x3b8e1b15a5df26456772ee386c56977c991591cbb8e1b15a5df26455572ee386c569745e1b15a5e187c991515cbace1b6bc551786d9715c1e9754eb38627e1b6bc569797953ace1b15a5e247c98f86c5697885f277d8face1b15a5df26758f86d675036f1c63c518f0063b818eb063a218e586386e189f86df49f86de49f86dc89f86dac9f86d689f86d649f86d409f86d289f86ccf3336e1b33c90db86ccf15c56976451924c0690) 0x386c56977c99a6458324c0690 [] (bq 32 0xee386d28dbb8e1b3336ee386c571545ee386c570f45ee38627e1b45c570745ee386c570245ee386c56f245ee386c56cf45ee386c56c645ee386c56a545ee386c5697a5d53b8e1b15a5e8d54ee386c54db86c56c3a5e8054ee386c569799153b8e1b15a5e5e54ee386c56978c953b8e1b15a5e2454ee38627e1b4ac569786153b8e1b15a5df27c98fb8e1b15a5df27ad8fb8e1b15a5d1786c5697855f277d8fb8e1b15a5d1786c5697819f274d8fb8e1b15a5df26b18fb8e1b15a5df26758fb8e1b15a5df26459172ee386c56977c991629cbb8e1b15a5df26458324c0690)) 0x3b8e1b50c56977c99124c0690 [] (ns (bq 32 0xe8b86c56977c991591cba2e1b15a5d1786c5697925f26455572e8b86c56977c991515cba2e1b15a5df26451946607a2e1b15a5df26451942207a2e1b15a5df26451941607a2e1b15a5df26458f86c56977c9915011940a07a2e1b15a5df2645193de07a2e1b15a5df2645193ce07a2e1b15a5df2645193a607a2e1b15a5df26451972e1b15a5df264519374d581e8b86c569745e1b15a5e5e7c991464bc81e8b86c569745e1b15a5e5e7c991464a981f2463c518f1063c018ef863bd18eec63b8ee09fb8eb09fb8e889fb8e589fb8e1b8636ee386de4dbb8e1b6bc56977c99124c0690) 0x3a2e1b15a5df2645674640690 [] (bq 6 0x3a2e1b15a5df26b18fa2e1b15a5df26758fa2e1b15a5df26459172e8b86c56977c991619cba2e1b15a5d1786c5697949f2645834640690)))
noncomputable def U_54 : BT := (ns (bq 32 0x3a618e8ba227e8b9627e8b86e18dba2e1b7936e8b86dacdba2e1b5036e8b86d28dba2e1b3336e8b86c571545e8b86c570b45e8b8627e1b4cc570745e8b86c570245e8b86c56f245e8b86c56cf45e8b86c56c645e8b86c56a545e8b86c5697a5d53a2e1b15a5e8354e8b86c54db86c56a1a5e8054e8b86c569799153a2e1b1536e1b15a969797953a2e1b15a5e3254e8b86c569789153a2e1b15a5e1854e8b86c56977c9f263e8b86c56977c9e163e8b86c54db86c56e7a5df277d914640690) 0x3ace8b86c56977c9914640690 [] (bq 27 0x386c56977c9915158f86c56977c9914651972e1b15a5df264519421cb86c56977c9914650272e1b15a5df2645193ddcb86c56977c991464f372e1b15a5df2645193a5cb86c56977c991464d572e1b15a5df2645192f1cb86c56977c991464a972e1b15a5df26451924c9381e1b15a5df26451924c8981e1b15a5df26451924c7d81e1b15a5df26451924c6f81e1b15a5df26451924c5f81e1b15a5df26451924c4f81e1b15a5df26451924c4081e1b15a5df26451924c3881e1b15a5df26451924c2181e1b15a5df26451924c1e01e43c618f1463c118f0063bd18ee063b1e8b86c56977c9914640690))
noncomputable def U_55 : BT := (bq 32 0xeb063a218e586386e189f86de49f86dac9f86d409f86d289f86ccc9f86c571536e1b15c1cdb86c570236e1b15bc8db86c56cf36e1b15b18db86c56a536e1b15a5e9745e1b15a5e8045e1b15a5e6445e1b15a5e5e45e1b15a5e3245e1b15a5e2445e1b15a5e1845e1b15a5df27c95386c56977c9df54e1b15a5df274d5386c56977c9ac54e1b15a5df26755386c56977c9916458f86c56977c99160d8f86c56977c99159d8f86c56977c9915911924c0790)
noncomputable def U_56 : BT := (bq 2 0xf1463c0e1b15a5df26451924c0790)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0xe8b157c99a5540460 [] (ns U_1 0x386c55ac5551824c0470 [] U_2)) 0x386cb70fa359124c0470 [] (ns (ns U_3 0x386d8333a5e494640470 [] U_4) 0x3a2c55f2644e917c0570 [] (ns U_5 0x386c5555464b424c0570 [] U_6))) 0x386c569787d0824c0570 [] (ns (ns U_7 0x386c97155551924c0570 [] (ns U_8 0x386c56867c99124c0570 [] U_9)) 0x38dc56977c9913a40570 [] (ns (ns U_10 0x3a2c56977c9914500570 [] U_11) 0x39fc56976b1914640570 [] (ns U_12 0x3a2d1e977c9914640570 [] U_13)))) 0x3b8e1b158c9f25540570 [] (ns (ns (ns U_14 0x386c56497c9554640670 [] (ns U_15 0xe1b15a5df2675080e00580 [] U_16)) 0xe1b15a5d91464931680580 [] (ns (ns U_17 0xe1b15a5df26451f1bc0580 [] U_18) 0xe1b157c955398bc24c0580 [] (ns U_19 0xe1b157c95553d1924c0580 [] U_20))) 0xe1b15a5e705551924c0580 [] (ns (ns U_21 0xe1b15a5ddc6451924c0580 [] (ns U_22 0xe1b33c567e6451924c0580 [] U_23)) 0xe1b76d97157c91924c0580 [] (ns (ns U_24 0xee386c56977159124c0580 [] U_25) 0xee386c5697971f224c0580 [] (ns U_26 0xe8b86ccf15a5d554640580 [] U_27))))) 0xe1b15bca97949914640580 [] (ns (ns (ns (ns U_28 0xc56977c991464380780680 [] (ns U_29 0xe1b15a5d91464a90e00680 [] U_30)) 0xe1b157c9913549317c0680 [] (ns (ns U_31 0xe1b33a5df2645191bc0680 [] U_32) 0xe1a97645193dca924c0680 [] (ns U_33 0xe1b15a5df2644d724c0680 [] U_34))) 0xe1b15bca976450624c0680 [] (ns (ns U_35 0xe1b157c9f25551924c0680 [] (ns U_36 0xe8b15a5dac6451924c0680 [] U_37)) 0xe1b30a5df26451924c0680 [] (ns (ns U_38 0xe1b15a5e217c91924c0680 [] U_39) 0xe1b15a5e5e7c9913540680 [] (ns U_40 0xe1b15a5df2659914640680 [] U_41)))) 0xe8b15a5e977c9914640680 [] (ns (ns (ns U_42 0xe8b86ccf15a5d914640680 [] (ns U_43 0xe1b15a5df26451924c0880 [] U_44)) 0x386c5697891f2645190e00690 [] (ns (ns U_45 0x386c5697971f2464931bc0690 [] U_46) 0x386c56977c991464a824c0690 [] (ns U_47 0x386c56977c9914650224c0690 [] U_48))) 0x386e1b15a5df25551924c0690 [] (ns (ns (ns U_49 0x386daf15a5dac6451924c0690 [] U_50) 0x386c5697a0df26451924c0690 [] (ns U_51 0x386dcf15a5df26451924c0690 [] U_52)) 0x386ccf15c1e976451924c0690 [] (ns (ns U_53 0x3a2e1b15a5df274d914640690 [] U_54) 0x386c56977c9915551924c0790 [] (ns U_55 0x3b8e1b15a5df26451924c0790 [] U_56))))))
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
theorem s_0 : P_ (up (sk 0xe8b157c99a5540460)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x386c55ac5551824c0470)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x386cb70fa359124c0470)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x386d8333a5e494640470)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x3a2c55f2644e917c0570)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x386c5555464b424c0570)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x386c569787d0824c0570)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0x386c97155551924c0570)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0x386c56867c99124c0570)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0x38dc56977c9913a40570)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0x3a2c56977c9914500570)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0x39fc56976b1914640570)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0x3a2d1e977c9914640570)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0x3b8e1b158c9f25540570)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0x386c56497c9554640670)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0xe1b15a5df2675080e00580)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0xe1b15a5d91464931680580)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0xe1b15a5df26451f1bc0580)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0xe1b157c955398bc24c0580)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xe1b157c95553d1924c0580)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xe1b15a5e705551924c0580)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0xe1b15a5ddc6451924c0580)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0xe1b33c567e6451924c0580)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0xe1b76d97157c91924c0580)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0xee386c56977159124c0580)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0xee386c5697971f224c0580)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0xe8b86ccf15a5d554640580)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0xe1b15bca97949914640580)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0xc56977c991464380780680)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0xe1b15a5d91464a90e00680)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0xe1b157c9913549317c0680)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0xe1b33a5df2645191bc0680)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0xe1a97645193dca924c0680)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0xe1b15a5df2644d724c0680)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0xe1b15bca976450624c0680)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0xe1b157c9f25551924c0680)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0xe8b15a5dac6451924c0680)) [] = true := by decide +kernel
theorem s_37 : P_ (up (sk 0xe1b30a5df26451924c0680)) [] = true := by decide +kernel
theorem s_38 : P_ (up (sk 0xe1b15a5e217c91924c0680)) [] = true := by decide +kernel
theorem s_39 : P_ (up (sk 0xe1b15a5e5e7c9913540680)) [] = true := by decide +kernel
theorem s_40 : P_ (up (sk 0xe1b15a5df2659914640680)) [] = true := by decide +kernel
theorem s_41 : P_ (up (sk 0xe8b15a5e977c9914640680)) [] = true := by decide +kernel
theorem s_42 : P_ (up (sk 0xe8b86ccf15a5d914640680)) [] = true := by decide +kernel
theorem s_43 : P_ (up (sk 0xe1b15a5df26451924c0880)) [] = true := by decide +kernel
theorem s_44 : P_ (up (sk 0x386c5697891f2645190e00690)) [] = true := by decide +kernel
theorem s_45 : P_ (up (sk 0x386c5697971f2464931bc0690)) [] = true := by decide +kernel
theorem s_46 : P_ (up (sk 0x386c56977c991464a824c0690)) [] = true := by decide +kernel
theorem s_47 : P_ (up (sk 0x386c56977c9914650224c0690)) [] = true := by decide +kernel
theorem s_48 : P_ (up (sk 0x386e1b15a5df25551924c0690)) [] = true := by decide +kernel
theorem s_49 : P_ (up (sk 0x386daf15a5dac6451924c0690)) [] = true := by decide +kernel
theorem s_50 : P_ (up (sk 0x386c5697a0df26451924c0690)) [] = true := by decide +kernel
theorem s_51 : P_ (up (sk 0x386dcf15a5df26451924c0690)) [] = true := by decide +kernel
theorem s_52 : P_ (up (sk 0x386ccf15c1e976451924c0690)) [] = true := by decide +kernel
theorem s_53 : P_ (up (sk 0x3a2e1b15a5df274d914640690)) [] = true := by decide +kernel
theorem s_54 : P_ (up (sk 0x386c56977c9915551924c0790)) [] = true := by decide +kernel
theorem s_55 : P_ (up (sk 0x3b8e1b15a5df26451924c0790)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 (allB_nd c_1 s_1 c_2)) s_2 (allB_nd (allB_nd c_3 s_3 c_4) s_4 (allB_nd c_5 s_5 c_6))) s_6 (allB_nd (allB_nd c_7 s_7 (allB_nd c_8 s_8 c_9)) s_9 (allB_nd (allB_nd c_10 s_10 c_11) s_11 (allB_nd c_12 s_12 c_13)))) s_13 (allB_nd (allB_nd (allB_nd c_14 s_14 (allB_nd c_15 s_15 c_16)) s_16 (allB_nd (allB_nd c_17 s_17 c_18) s_18 (allB_nd c_19 s_19 c_20))) s_20 (allB_nd (allB_nd c_21 s_21 (allB_nd c_22 s_22 c_23)) s_23 (allB_nd (allB_nd c_24 s_24 c_25) s_25 (allB_nd c_26 s_26 c_27))))) s_27 (allB_nd (allB_nd (allB_nd (allB_nd c_28 s_28 (allB_nd c_29 s_29 c_30)) s_30 (allB_nd (allB_nd c_31 s_31 c_32) s_32 (allB_nd c_33 s_33 c_34))) s_34 (allB_nd (allB_nd c_35 s_35 (allB_nd c_36 s_36 c_37)) s_37 (allB_nd (allB_nd c_38 s_38 c_39) s_39 (allB_nd c_40 s_40 c_41)))) s_41 (allB_nd (allB_nd (allB_nd c_42 s_42 (allB_nd c_43 s_43 c_44)) s_44 (allB_nd (allB_nd c_45 s_45 c_46) s_46 (allB_nd c_47 s_47 c_48))) s_48 (allB_nd (allB_nd (allB_nd c_49 s_49 c_50) s_50 (allB_nd c_51 s_51 c_52)) s_52 (allB_nd (allB_nd c_53 s_53 c_54) s_54 (allB_nd c_55 s_55 c_56))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919383784877508932314784071680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.and, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [13, 15]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919383784877508932314784071680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_108731__k10_aux

theorem PEqualNP.Outside.V_meta_108731__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919383784877508932314784071680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919383784877508932314784071680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108731__k10_aux.upper, PEqualNP.Outside.V_meta_108731__k10_aux.lower⟩
