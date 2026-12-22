import HigherReconstruction.DiagonalSourceResolution
import HigherReconstruction.DiagonalActionAbsolute

/-! # Characteristic on a strict bar-type source via the genuine absolute module -/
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
variable (W : Resolution (diagonalModule hb)) {P : ModuleR (absoluteAlgebra b).source}
    {n : ℤ}

def barValue (z : cycles (maps P (diagonalModule hb)) n) (u : cycles (P.c ()) 0) :
    cycles (ordinaryK b) n :=
  onCycles (unbase b) n (onCycles (test (diagonalModule hb) (M:=P) (X:=()) u) n z)

theorem barValue_eq (z : cycles (maps P (diagonalModule hb)) n) (u : cycles (P.c ()) 0) :
    (barValue hb z u).val = z.val.val () 0 n ⟨add_zero n⟩ u.val := rfl

variable (β : Natural P (diagonalModule hb)) (hβ : β.QuasiIso)

include hβ in
theorem characteristic_resolveClass (z : cycles (maps P (diagonalModule hb)) n)
    (u : cycles (P.c ()) 0) (hu : (β.atObj ()).app 0 u.val = unitB b) :
    characteristic hb W n (resolveClass W β hβ n (cls (maps P (diagonalModule hb)) n z)) =
      cls (ordinaryK b) n (barValue hb z u) := by
  have e : reduceCycle (constantMap k I) (bUnit hb) = onCycles (β.atObj ()) 0 u :=
    Subtype.ext hu.symm
  change onH (unbase b) n (act W (X:=()) (reduceCycle (constantMap k I) (bUnit hb)) n
    (resolveClass W β hβ n (cls (maps P (diagonalModule hb)) n z))) = _
  rw [e,resolveClass_eval,onH_cls]
  rfl

include hβ in
theorem characteristic_of_resolution (z : cycles (maps P (diagonalModule hb)) n)
    (u : cycles (P.c ()) 0) (hu : (β.atObj ()).app 0 u.val = unitB b) :
    ∃ f : HH hb W n, characteristic hb W n f = cls (ordinaryK b) n (barValue hb z u) :=
  ⟨_,characteristic_resolveClass hb W β hβ z u hu⟩

#print axioms characteristic_resolveClass
#print axioms characteristic_of_resolution
#check characteristic_of_resolution
end
end HigherReconstruction.DiagonalOrdinary
