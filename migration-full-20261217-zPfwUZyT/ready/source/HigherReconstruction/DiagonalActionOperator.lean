import HigherReconstruction.DiagonalActionArrowBasics

/-! # Acting by the right regular arrow on actual cycles -/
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
variable {n : ℤ}

variable {m t : ℤ}


omit [CharZero k] in
theorem flat_ext {x y : cycles (flatB b) n} (h : x.val.val = y.val.val) :
    x = y := Subtype.ext (Subtype.ext h)

omit [CharZero k] in
theorem ordinary_ext {x y : cycles (ordinaryK b) n} (h : x.val.val = y.val.val) :
    x = y := Subtype.ext (Subtype.ext h)

theorem cycles_app {Λ : Type*} [CommRing Λ] {D E : Cochain.{_,v} Λ}
    (f : Chain D E) (s : ℤ) (x : cycles D s) :
    (onCycles f s x).val = f.app s x.val := rfl

omit [CharZero k] in
theorem unbase_op (x : cycles (flatB b) n) :
    (onCycles (unbase b) n x).val.val = x.val.val := by
  rw [cycles_app]
  exact Eq.refl x.val.val

theorem cycleMul_val {Λ : Type*} [CommRing Λ] (A : DiagonalDGA.Algebra.{_,v} Λ)
    (s : n+m=t) (x : cycles A.c n) (y : cycles A.c m) :
    (A.cycleMul s x y).val = A.m s x.val y.val := rfl

omit [CharZero k] in
theorem cmul_op (x : cycles (ordinaryK b) n) (y : cycles (ordinaryK b) m) :
    (cmul b (n:=n) (m:=m) x y).val.val = x.val.val * y.val.val := by
  unfold cmul
  rw [cycleMul_val]
  exact ordinaryMul_apply b rfl x.val y.val

theorem u_op :
    (reduceCycle (constantMap k I) (bUnit hb)).val.val = (1 : ordinary k I) :=
  Eq.refl (1 : ordinary k I)

#print axioms unbase_op
#print axioms cmul_op
#print axioms u_op
end
end HigherReconstruction.DiagonalOrdinary
