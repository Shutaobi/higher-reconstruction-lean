import D5ActualMeetMorphismInsideOriginalSections

/-! Evaluation of actual meet sheaf morphisms on the original
sections below W is additive, preserves identities and reads the
actual composition. The inside equivalences are the same ones as in
the restriction square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M T N : X.Modules} {W V : X.Opens}

def nativeActualMeetMorphismInsideAddHom (h : V ≤ W) :
    (nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W T) →+
      (chartSections V M →ₗ[chartRing V] chartSections V T) where
  toFun q := nativeActualMeetMorphismInside q h
  map_zero' := by
    apply LinearMap.ext
    intro x
    change (nativeActualMeetSectionsInsideEquiv W V h T).symm 0 = 0
    exact map_zero (nativeActualMeetSectionsInsideEquiv W V h T).symm
  map_add' q p := by
    apply LinearMap.ext
    intro x
    let e := nativeActualMeetSectionsInsideEquiv W V h T
    let z := nativeActualMeetSectionsInsideEquiv W V h M x
    change e.symm (q.val.app (op V) z + p.val.app (op V) z) =
      e.symm (q.val.app (op V) z) + e.symm (p.val.app (op V) z)
    exact e.symm.map_add _ _

theorem nativeActualMeetMorphismInside_id_apply (h : V ≤ W) (x : chartSections V T) :
    nativeActualMeetMorphismInside (𝟙 (nativeActualMeetCoefficientSheaf W T)) h x = x := by
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  change e.symm (e x) = x
  exact e.symm_apply_apply x

theorem nativeActualMeetMorphismInside_comp_apply
    (q : nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W T)
    (p : nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W N)
    (h : V ≤ W) (x : chartSections V M) :
    nativeActualMeetMorphismInside (q ≫ p) h x =
      nativeActualMeetMorphismInside p h (nativeActualMeetMorphismInside q h x) := by
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  let a := (nativeActualMeetSectionsInsideEquiv W V h N).symm
  let z := q.val.app (op V) (nativeActualMeetSectionsInsideEquiv W V h M x)
  change a (p.val.app (op V) z) = a (p.val.app (op V) (e (e.symm z)))
  rw [e.apply_symm_apply]

#print axioms nativeActualMeetMorphismInsideAddHom
#print axioms nativeActualMeetMorphismInside_id_apply
#print axioms nativeActualMeetMorphismInside_comp_apply
end HigherReconstruction.D5ActualAffine
end
