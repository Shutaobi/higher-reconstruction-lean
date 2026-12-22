import D5ActualCechMarkedScalarCorner

/-! Read the actual global marked Γ(O) corner in End(T), not just its
restrictions to selected charts. The corner element is the scalar
endomorphism of this same T multiplied by the projector it received. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem actualMarkedGlobalCornerLift_scalar_eq
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) (r : chartRing (⊤ : X.Opens)) :
    actualMarkedGlobalCornerLift j p (nativeActualGlobalEnd_scalar (nativeStructureModule X) r) =
      (nativeActualGlobalEnd_scalar T r : End T) * e₀ := by
  apply nativeActualGlobalEnd_ext T
  intro W x
  let a : chartRing W := nativeActualOpenRingRestriction ⊤ W le_top r
  change j.val.app (op W) (evalLinear W (nativeStructureModule X)
    (nativeActualGlobalEnd_scalar (nativeStructureModule X) r) (p.val.app (op W) x)) =
    a • evalLinear W T e₀ x
  rw [nativeActualGlobalEnd_scalar_reads]
  have read := congrArg (fun f : T ⟶ T => evalLinear W T f x) mark
  change j.val.app (op W) (p.val.app (op W) x) = evalLinear W T e₀ x at read
  exact ((j.val.app (op W)).hom.map_smul a (p.val.app (op W) x)).trans
    (congrArg (fun z : chartSections W T => a • z) read)

theorem originalCechGlobalScalarCorner_global_read
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀)
    (r : chartRing (⊤ : X.Opens)) :
    (originalCechGlobalScalarCorner j p split e₀ mark r).val =
      (nativeActualGlobalEnd_scalar T r : End T) * e₀ :=
  actualMarkedGlobalCornerLift_scalar_eq j p e₀ mark r

#print axioms actualMarkedGlobalCornerLift_scalar_eq
#print axioms originalCechGlobalScalarCorner_global_read
end HigherReconstruction.D5ActualAffine
end
