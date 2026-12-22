import HigherReconstruction.HHBarCharLineY
import HigherReconstruction.HHBarCharRepresentation

/-! Vacuum component and commutations in the curved diagonal, on each
actual normal line through the point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial


section Arbitrary
variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

theorem aug_d (a : Module.Dual A V) (v : V) (x : Ext A V) :
    aug (factorization a v x) = aug (contract a x) := by
  rw [factorization,LinearMap.add_apply,wedge_apply,map_add,map_mul,aug_ι,zero_mul,add_zero]

theorem d_take (a d : Module.Dual A V) (v : V) (x : Ext A V) :
    factorization a v (contract d x) =
       -contract d (factorization a v x) + d v • x := by
  rw [factorization,LinearMap.add_apply,LinearMap.add_apply,wedge_apply,wedge_apply,
      map_add,CliffordAlgebra.contractLeft_comm a d,CliffordAlgebra.contractLeft_ι_mul]
  abel
end Arbitrary

omit [CharZero k] in
theorem line_vacuum (F : P k I) (i : Option I)
    (x : Ext (S k I) (SourceVectors k I)) :
    line k i (aug (DDelta (embedPotential F) x)) =
       line k i (aTuple i) * line k i (aug (Residual.take (S k I) i x)) := by
  rw [DDelta,aug_d]
  have r : Agree (line k i) (aDot (k:=k) (I:=I))
      ((aTuple i : S k I) • LinearMap.proj i) :=
    Agree.one_row aTuple i (aTuple i) (line_a i)
  have e := r.post (contract (R:=S k I) (V:=SourceVectors k I))
  rw [map_smul] at e
  have h := e.post (LinearMap.applyₗ (R:=S k I)
    (M₂:=Ext (S k I) (SourceVectors k I)) x) aug.toLinearMap
  change line k i (aug (contract aDot x)) =
    line k i (aug (((aTuple i : S k I) • Residual.take (S k I) i) x)) at h
  rw [LinearMap.smul_apply,map_smul aug,smul_eq_mul,map_mul] at h
  exact h

def Switch (F : P k I) (T : Finset I) (A B : SourceEnd k I) : Prop :=
  ∀ i, freeAxis T i → ∀ x, Agree (line k i) (DDelta (embedPotential F) (A x))
    (B (DDelta (embedPotential F) x))

namespace Switch
variable {A B C E : SourceEnd k I}

omit [CharZero k] in
theorem one : Switch F T 1 1 := fun _ _ _ => Agree.refl _ _

omit [CharZero k] in
theorem add (a : Switch F T A B) (b : Switch F T C E) : Switch F T (A+C) (B+E) := by
  intro i hi x
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add]
  exact (a i hi x).add (b i hi x)

omit [CharZero k] in
theorem smul (a : Switch F T A B) (r : S k I) : Switch F T (r • A) (r • B) := by
  intro i hi x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  exact (a i hi x).smul r

omit [CharZero k] in
theorem neg (a : Switch F T A B) : Switch F T (-A) (-B) := by
  intro i hi x
  rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
  exact (a i hi x).neg

theorem prepend (a : Switch F T A B) (hf : constantCoeff F = 0) (hm : Flow.Maximal T F)
    (j : Option I) (hj : freeAxis T j) :
    Switch F T (Residual.take (S k I) j * A) (-(Residual.take (S k I) j * B)) := by
  intro i hi x
  have h := ((a i hi x).post (Residual.take (S k I) j)).neg.add
    (Agree.zero_scalar (line_b hf hm i j hj) (A x))
  rw [add_zero] at h
  rw [Module.End.mul_apply,LinearMap.neg_apply,Module.End.mul_apply,DDelta,Residual.take,d_take]
  exact h

end Switch

#print axioms line_vacuum
#print axioms Switch.prepend
end HigherReconstruction.Characteristic.K
