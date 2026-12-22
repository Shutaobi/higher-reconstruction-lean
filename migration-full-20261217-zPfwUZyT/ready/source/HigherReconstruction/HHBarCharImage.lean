import HigherReconstruction.HHBarCharUpper
import HigherReconstruction.HHBarCharGenerators
import HigherReconstruction.HHBarCharCovered
import HigherReconstruction.DiagonalMinimalSplit
import HigherReconstruction.DiagonalKunnethAbsolute

/-! Lemma 2.3, characteristic image of the actual absolute algebra
B=End(K). An arbitrary homogeneous closed representative belongs to the
image precisely when its reduction is in the Laurent algebra generated
by the omitted contractions. No characteristic-image, one-cycle,
multiplicativity or Koszul-comparison hypothesis is needed at image_actual. -/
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

variable (hb : Splits F b)
    (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))

theorem direction_hit (a : KoszulResult hb R U) (hm : Flow.Maximal T F)
    (hc : Clean T b) (j : I) (hj : j ∈ T) :
    Hit hb (hochschildResolution hb R U) 1 (Residual.take (Periodic k) j) := by
  obtain ⟨y, hy⟩ := lift_unit hb
  exact ⟨_,_,characteristic_koszul hb R U a (letter hm j hj) y hy,
    letter_value hb y hy hm hc j hj⟩

theorem monomial_hit (a : KoszulResult hb R U) (q : ℤ) (c : k) :
    Hit hb (hochschildResolution hb R U) (2*q)
      (scalar (AddMonoidAlgebra.single q c : Periodic k)) := by
  obtain ⟨y, hy⟩ := lift_unit hb
  exact ⟨_,_,characteristic_koszul hb R U a (monomialCycle F q c) y hy,
    monomial_value hb y hy q c⟩

theorem lower (a : KoszulResult hb R U) (hm : Flow.Maximal T F)
    (hc : Clean T b) (x : cycles (ordinaryK b) n)
    (hx : small k I x.val.val ∈ central k T) :
    ∃ u, characteristic hb (hochschildResolution hb R U) n u = cls (ordinaryK b) n x := by
  have e := Covered.generated (monomial_hit hb R U a) (direction_hit hb R U a hm hc) hx
  exact (e.homogeneous (small_wt x.val.property)).lift x rfl

omit [CharZero k] in
theorem same_small (hc : Clean T b) (x y : cycles (ordinaryK b) n)
    (h : cls (ordinaryK b) n x = cls (ordinaryK b) n y) :
    small k I x.val.val = small k I y.val.val := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [cls_eq,boundary_at] at h
  obtain ⟨u,hu⟩ := h
  have e : delta (DiagonalOrdinary.D b) u.val = x.val.val-y.val.val := congrArg Subtype.val hu
  apply sub_eq_zero.mp
  rw [← map_sub,← e,small_boundary hc.2]

theorem image (a : KoszulResult hb R U) (hm : Flow.Maximal T F)
    (hc : Clean T b) (x : cycles (ordinaryK b) n) :
    (∃ u, characteristic hb (hochschildResolution hb R U) n u = cls (ordinaryK b) n x) ↔
      small k I x.val.val ∈ central k T := by
  refine ⟨?_,lower hb R U a hm hc x⟩
  rintro ⟨u,hu⟩
  obtain ⟨X,w,hX,hw,e⟩ := upper hb R U a hm hc u
  rw [same_small hc x w (hu.symm.trans e),hw,section_C]
  exact hX

theorem image_actual (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extH : RHomHocolim (L (embed_split hb)))
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I))
    (hm : Flow.Maximal T F) (ha : Adapted T b) (x : cycles (ordinaryK b) n) :
    (∃ u, characteristic hb (hochschildResolution hb R U) n u = cls (ordinaryK b) n x) ↔
      small k I x.val.val ∈ central k T :=
  image hb R U (absoluteKoszulField hb R U h extY extH extR) hm ⟨ha,minimal_split hb h⟩ x

#print axioms lower
#print axioms same_small
#print axioms image_actual
#check image_actual
end HigherReconstruction.Characteristic.K
