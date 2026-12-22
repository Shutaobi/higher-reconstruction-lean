import HigherReconstruction.DiagonalRestrictedSource
import HigherReconstruction.DiagonalFieldResolution
import HigherReconstruction.DiagonalActionAbsolute

/-! # Realization over B of a source cocycle over a smaller enveloping algebra -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)



open DiagonalAction
variable (W : Resolution (diagonalModule hb)) {A : DiagonalDGA.Algebra.{u,max u v} k}
    (α : Morphism (RingHom.id k) A (absoluteAlgebra b)) (hα : Quasi α.f)
    {P : ModuleR A.source} {n : ℤ}

def restrictedBarValue (z : cycles (maps P (α.res (diagonalModule hb))) n)
    (u : cycles (P.c ()) 0) : cycles (ordinaryK b) n :=
  onCycles (unbase b) n (Morphism.forgetCycle (RingHom.id k) ((diagonalModule hb).c ())
    (onCycles (test (α.res (diagonalModule hb)) (M:=P) (X:=()) u) n z))

theorem restrictedBarValue_eq (z : cycles (maps P (α.res (diagonalModule hb))) n)
    (u : cycles (P.c ()) 0) :
    (restrictedBarValue hb α z u).val = z.val.val () 0 n ⟨add_zero n⟩ u.val := rfl

include hα in
theorem characteristic_of_restricted_resolution (β : Natural P (α.res (diagonalModule hb)))
    (hβ : β.QuasiIso) (z : cycles (maps P (α.res (diagonalModule hb))) n)
    (u : cycles (P.c ()) 0) (hu : (β.atObj ()).app 0 u.val = unitB b) :
    ∃ f : HH hb W n,
      characteristic hb W n f = cls (ordinaryK b) n (restrictedBarValue hb α z u) := by
  let U := fieldResolution A (α.res W.J)
  let y : cycles ((diagonalModule hb).c ()) 0 :=
    reduceCycle (constantMap k I) (bUnit hb)
  have h := α.sourceClass_eval W U hα β hβ z u y hu
  refine ⟨α.sourceClass W U hα β hβ (cls (maps P (α.res (diagonalModule hb))) n z),?_⟩
  exact congrArg (onH (unbase b) n) h

#print axioms restrictedBarValue_eq
#print axioms characteristic_of_restricted_resolution
#check characteristic_of_restricted_resolution
end
end HigherReconstruction.DiagonalOrdinary
