import D5ActualMarkedGlobalEndCorner
import D5ActualGlobalStructureEndScalar
import D5ActualCechZeroOriginalEntry

/-! Γ(O) appears in the actual marked e₀ corner of H⁰ by inserting
its multiplier between the original global j and p of the same T.
No trivialization or comparison with the contracted base is chosen. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {T : X.Modules}
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)

def originalCechGlobalScalarCorner
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) :
    chartRing (⊤ : X.Opens) ≃ {f : End T // e₀ ≫ f ≫ e₀ = f} :=
  (nativeActualGlobalStructureEndRingEquiv X).toEquiv.trans (actualMarkedGlobalCornerEquiv j p split e₀ mark)

theorem originalCechGlobalScalarCorner_one
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) :
    (originalCechGlobalScalarCorner j p split e₀ mark (1 : chartRing (⊤ : X.Opens))).val = e₀ := by
  change actualMarkedGlobalCornerLift j p ((nativeActualGlobalStructureEndRingEquiv X) 1) = e₀
  rw [map_one]
  exact actualMarkedGlobalCornerLift_id j p e₀ mark

theorem originalCechGlobalScalarCorner_slot_read
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀)
    {m : ℕ} (U : Fin m → X.Opens) (r : chartRing (⊤ : X.Opens)) (s : Intersection m 0)
    (x : chartSections (nativeActualCechZeroOpen U s) T) :
    (NativeActualCechLocalizedFaces.originalEntry (U:=U)
      (originalCechGlobalScalarCorner j p split e₀ mark r).val s) x =
      (nativeActualOpenRingRestriction ⊤ (nativeActualCechZeroOpen U s) le_top r) •
        (evalLinear (nativeActualCechZeroOpen U s) T e₀ x) := by
  let V := nativeActualCechZeroOpen U s
  let a : chartRing V := nativeActualOpenRingRestriction ⊤ V le_top r
  change j.val.app (op V) (evalLinear V (nativeStructureModule X)
    (nativeActualGlobalEnd_scalar (nativeStructureModule X) r) (p.val.app (op V) x)) =
    a • (evalLinear V T e₀ x)
  rw [nativeActualGlobalEnd_scalar_reads]
  have read := congrArg (fun f : T ⟶ T => evalLinear V T f x) mark
  change j.val.app (op V) (p.val.app (op V) x) = evalLinear V T e₀ x at read
  exact ((j.val.app (op V)).hom.map_smul a (p.val.app (op V) x)).trans
    (congrArg (fun z : chartSections V T => a • z) read)

#print axioms originalCechGlobalScalarCorner
#print axioms originalCechGlobalScalarCorner_one
#print axioms originalCechGlobalScalarCorner_slot_read
end HigherReconstruction.D5ActualAffine
end
