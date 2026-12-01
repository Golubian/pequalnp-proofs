import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119921

theorem wires_nil (C : PEqualNP.CircuitLowerBounds.Circuit) (h : C.gates = []) (x : List Bool) :
    C.eval x = x.getD C.output false := by
  simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, h]

theorem no_wire : ∀ o : ℕ, ¬ ((PEqualNP.Represents.oneEach (0 : Fin 4) (0 : Fin 5)).getD o false = true ∧
    (PEqualNP.Represents.oneEach (1 : Fin 4) (1 : Fin 5)).getD o false = true) := by
  intro o
  by_cases ho : o < 9
  · have key : ∀ i : Fin 9, ¬ ((PEqualNP.Represents.oneEach (0 : Fin 4) (0 : Fin 5)).getD i.val false = true ∧
        (PEqualNP.Represents.oneEach (1 : Fin 4) (1 : Fin 5)).getD i.val false = true) := by decide
    exact key ⟨o, ho⟩
  · have hl : ∀ u : Fin 4, ∀ v : Fin 5, (PEqualNP.Represents.oneEach u v).length = 9 := by
      intro u v; simp [PEqualNP.Represents.oneEach]
    rw [List.getD_eq_default _ _ (by rw [hl]; omega)]
    simp

end PEqualNP.Outside.L_meta_119921

theorem PEqualNP.Outside.L_meta_119921 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (1048575 : ℕ).testBit (5 * u.val + v.val)) 0) := by
  rintro ⟨C, _, hs, hr⟩
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (by
    have : C.size = C.gates.length := rfl
    omega)
  have h1 := hr 0 0
  have h2 := hr 1 1
  simp only [PEqualNP.Outside.L_meta_119921.wires_nil C hg] at h1 h2
  exact PEqualNP.Outside.L_meta_119921.no_wire C.output ⟨h1.trans (by decide), h2.trans (by decide)⟩
