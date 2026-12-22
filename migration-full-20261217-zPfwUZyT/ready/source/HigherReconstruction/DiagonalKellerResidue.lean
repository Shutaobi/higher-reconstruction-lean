import HigherReconstruction.DiagonalStrictLemma23
import HigherReconstruction.DiagonalKellerPair

/-!
# Realization of degree-zero endomorphisms by the actual primitive matrices
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open GeneratorAction
universe c d a
namespace Keller
variable {C : Type c} [CategoryTheory.Category.{d} C] [CategoryTheory.Preadditive C]
    {D : Triangles C} {X Y : C}
variable {A : Ambient k D} (M : Restriction A b X) (hM : Keller46 M)
  {J : Type v} [Fintype J] [DecidableEq J] {f : J → P k J} (N : Restriction A f Y)
  (hN : Keller46 N) (hc : Clean T b)

def reduce (hc : Clean T b) (p : ℤ) :
    DiagonalClasses.H (ordinaryK b) p →+ End k I where
  toFun := Quotient.lift (fun x => small k I x.val.val)
    (fun x y h => same_small hc x y (Quotient.sound h))
  map_zero' := map_zero (small k I)
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact map_add (small k I) x.val.val y.val.val

omit [CharZero k] in
theorem reduce_cycle (x : cycles (ordinaryK b) p) :
    reduce hc p (cls (ordinaryK b) p x) = small k I x.val.val := rfl

omit [CharZero k] in
theorem reduce_mul (x y : cycles (ordinaryK b) 0) :
    reduce hc 0 (cls (ordinaryK b) 0 (cmul b (n:=0) (m:=0) x y)) =
      reduce hc 0 (cls (ordinaryK b) 0 x) * reduce hc 0 (cls (ordinaryK b) 0 y) := by
  rw [reduce_cycle,reduce_cycle,reduce_cycle,cmul_op,map_mul]

theorem reduce_point (x : (source ad).bar.H p) :
    reduce hc (p+1) (pointIso ad p x) = atOrigin ad hc p x := rfl

namespace Restriction

def matrix : CategoryTheory.End X →+ End k I :=
  (reduce hc 0).comp M.identify.symm.toAddMonoidHom

theorem matrix_eq (x : DiagonalClasses.H (ordinaryK b) 0) :
    M.matrix hc (M.identify x) = reduce hc 0 x := by
  change reduce hc 0 (M.identify.symm (M.identify x)) = _
  rw [AddEquiv.symm_apply_apply]

theorem matrix_mul (x y : CategoryTheory.End X) :
    M.matrix hc (x*y) = M.matrix hc x * M.matrix hc y := by
  obtain ⟨x,rfl⟩ := M.identify.surjective x
  obtain ⟨y,rfl⟩ := M.identify.surjective y
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  change M.matrix hc (M.identify (cls (ordinaryK b) 0 x) * M.identify (cls (ordinaryK b) 0 y)) = _
  rw [← M.product,M.matrix_eq,M.matrix_eq,M.matrix_eq]
  exact reduce_mul hc x y

theorem matrix_pow (x : CategoryTheory.End X) (n : ℕ) :
    M.matrix hc (x^(n+1)) = M.matrix hc x ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,M.matrix_mul,ih,← pow_succ]

theorem matrix_nil {x : CategoryTheory.End X} (h : IsNilpotent x) :
    IsNilpotent (M.matrix hc x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [← M.matrix_pow,pow_succ,hn,zero_mul,map_zero]⟩

#print axioms reduce_mul
#print axioms matrix_mul
#print axioms matrix_nil
end Restriction
end Keller
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
