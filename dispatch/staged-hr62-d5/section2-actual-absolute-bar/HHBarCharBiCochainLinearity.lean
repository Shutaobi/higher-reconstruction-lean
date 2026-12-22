import HigherReconstruction.HHBarCharBiCochainEvalDefect

/-! Linearity in the middle cochain on the actual two-sided bar.
Only the two-end word space is used, with no truncation in arity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

theorem algebraicCoeval_add (D : RawDG k g) (p : ℤ) (x y : Op k A)
    {v : V k A} (hv : v ∈ AtLeast k A 2) :
    algebraicCoeval D p (x+y) v =
      algebraicCoeval D p x v + algebraicCoeval D p y v := by
  apply on_cells (P:=fun w => algebraicCoeval D p (x+y) w =
    algebraicCoeval D p x w + algebraicCoeval D p y w) v hv
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv]
    abel
  · intro r u hu
    simp only [map_smul,hu,smul_add]
  · intro a w b
    simp only [algebraicCoeval,eval_cell,algebraicSymbol,LinearMap.comp_apply,
      LinearMap.add_apply,map_add]

theorem algebraicCoeval_smul (D : RawDG k g) (p : ℤ) (r : k) (z : Op k A)
    {v : V k A} (hv : v ∈ AtLeast k A 2) :
    algebraicCoeval D p (r • z) v = r • algebraicCoeval D p z v := by
  apply on_cells (P:=fun w => algebraicCoeval D p (r • z) w =
    r • algebraicCoeval D p z w) v hv
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv,smul_add]
  · intro t u hu
    simp only [map_smul,hu,smul_comm t r]
  · intro a w b
    simp only [algebraicCoeval,eval_cell,algebraicSymbol,LinearMap.comp_apply,
      LinearMap.smul_apply,map_smul]

#print axioms algebraicCoeval_add
#print axioms algebraicCoeval_smul
end HigherReconstruction.Characteristic.DiagonalBar
