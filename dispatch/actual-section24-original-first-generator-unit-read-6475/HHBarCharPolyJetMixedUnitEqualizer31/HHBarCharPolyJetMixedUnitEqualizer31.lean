import HigherReconstruction.HHBarCharPolyJetMixedUnits31

/-! The original source-unit restrictions of a mixed Yoneda Hom family.
This is the concrete unit equalizer on the actual graded Hom terms,
not an all-functions quotient or a relative cohomology comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (N : ℕ) (n : ℤ)

abbrev literalPolyJetYonedaFamily31 :=
  ∀ (a : Bool) (p : ℤ), M.literalPolyJetHomTerm31 S h a i N p →ₗ[RelativeJetRing k N]
    M.literalPolyJetHomTerm31 S h a j N (n + p)

/-- Write the coefficient in the literal degree of its unit read, n + 0. -/
def literalPolyJetLeftMulFamily31 (x : M.literalPolyJetHomTerm31 S h i j N (n + 0)) :
    M.literalPolyJetYonedaFamily31 S h i j N n :=
  fun a p => M.literalPolyJetPMul31 S h a i j N (show (n + 0) + p = n + p by rw [add_zero]) x

def literalPolyJetUnitEqualized31 (F : M.literalPolyJetYonedaFamily31 S h i j N n) : Prop :=
  ∀ (a : Bool) (p : ℤ) (z : M.literalPolyJetHomTerm31 S h a i N p),
    F a p (M.literalPolyJetPMul31 S h a i i N (zero_add p) (M.literalPolyJetUnit31 S h i N) z) =
      M.literalPolyJetLeftMulFamily31 S h i j N n (F i 0 (M.literalPolyJetUnit31 S h i N)) a p z

theorem literalPolyJetLeftMul_at_unit31 (x : M.literalPolyJetHomTerm31 S h i j N (n + 0)) :
    M.literalPolyJetLeftMulFamily31 S h i j N n x i 0 (M.literalPolyJetUnit31 S h i N) = x :=
  (M.literalPolyJetPMul_unit31 S h i j N (n + 0) x).2

theorem literalPolyJetUnitEqualized_iff31 (F : M.literalPolyJetYonedaFamily31 S h i j N n) :
    M.literalPolyJetUnitEqualized31 S h i j N n F ↔
      F = M.literalPolyJetLeftMulFamily31 S h i j N n (F i 0 (M.literalPolyJetUnit31 S h i N)) := by
  constructor
  · intro e
    funext a p
    apply LinearMap.ext
    intro z
    exact (congrArg (F a p) (M.literalPolyJetPMul_unit31 S h a i N p z).1).symm.trans (e a p z)
  · intro e a p z
    exact (congrArg (F a p) (M.literalPolyJetPMul_unit31 S h a i N p z).1).trans
      (DFunLike.congr_fun (congrFun (congrFun e a) p) z)

theorem literalPolyJetUnitEqualized_leftMul31 (x : M.literalPolyJetHomTerm31 S h i j N (n + 0)) :
    M.literalPolyJetUnitEqualized31 S h i j N n (M.literalPolyJetLeftMulFamily31 S h i j N n x) := by
  apply (M.literalPolyJetUnitEqualized_iff31 S h i j N n _).mpr
  rw [M.literalPolyJetLeftMul_at_unit31 S h i j N n x]

theorem literalPolyJetLeftMul_reduce31 (a : Bool) (p : ℤ)
    (x : (M.morphisms i j S h).X (n + 0)) (y : (M.morphisms a i S h).X p) :
    M.literalPolyJetLeftMulFamily31 S h i j N n
      (M.literalPolyJetReduce31 S h i j N (n + 0) x) a p (M.literalPolyJetReduce31 S h a i N p y) =
    M.literalPolyJetReduce31 S h a j N (n + p)
      (pmul S (show (n + 0) + p = n + p by rw [add_zero]) x y) :=
  M.literalPolyJetPMul_mk31 S h a i j N (show (n + 0) + p = n + p by rw [add_zero]) x y

theorem literalPolyJetUnitEqualized_exists_poly31 (F : M.literalPolyJetYonedaFamily31 S h i j N n)
    (e : M.literalPolyJetUnitEqualized31 S h i j N n F) :
    ∃ x : (M.morphisms i j S h).X (n + 0),
      F = M.literalPolyJetLeftMulFamily31 S h i j N n (M.literalPolyJetReduce31 S h i j N (n + 0) x) := by
  obtain ⟨x, hx⟩ := (principalScalarSub31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N)
    (n + 0)).mkQ_surjective (F i 0 (M.literalPolyJetUnit31 S h i N))
  exact ⟨x, ((M.literalPolyJetUnitEqualized_iff31 S h i j N n F).mp e).trans
    (congrArg (M.literalPolyJetLeftMulFamily31 S h i j N n) hx.symm)⟩

#print axioms literalPolyJetLeftMul_at_unit31
#print axioms literalPolyJetUnitEqualized_iff31
#print axioms literalPolyJetUnitEqualized_leftMul31
#print axioms literalPolyJetLeftMul_reduce31
#print axioms literalPolyJetUnitEqualized_exists_poly31
end HigherReconstruction.Characteristic.K.Axis.Omission
