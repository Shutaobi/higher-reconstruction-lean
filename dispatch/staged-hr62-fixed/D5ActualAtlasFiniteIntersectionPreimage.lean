import D5ActualAtlasFiniteIntersectionCore

/-! Split 1782 principal chart source. All opens and maps are the literal originals. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

theorem nativeAtlasFiniteIntersection_preimage {X Y : Scheme.{u}} {I : Type v}
    (j : Y ⟶ X) (U : I → X.Opens) (s : Finset I) :
    j ⁻¹ᵁ (nativeAtlasFiniteIntersection U s) =
      nativeAtlasFiniteIntersection (fun i => j ⁻¹ᵁ (U i)) s :=
  Finset.comp_inf_eq_inf_comp (s:=s) (f:=U) (fun V : X.Opens => j ⁻¹ᵁ V)
    (fun _ _ => rfl) rfl


#print axioms nativeAtlasFiniteIntersection_preimage
end HigherReconstruction.D5ActualAffine
end
