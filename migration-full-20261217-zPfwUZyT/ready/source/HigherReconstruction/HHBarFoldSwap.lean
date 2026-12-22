import HigherReconstruction.HHBarFoldChange
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! Assemble the exchanges over all coordinates, then flip parity once
more. This last flip implements Smith's *overall* minus, not a sign on h. -/
namespace AxisSwap
open Change

theorem partial_change (R : Type*) [CommRing R] (s : Finset I) :
    ∃ S : Change R I,
      (∀ j, S.equiv (Wg R j) = if j∈s then Ct R j else Wg R j) ∧
      (∀ j, S.equiv (Ct R j) = if j∈s then Wg R j else Ct R j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨initial R I,fun j => by simp [initial_eq],fun j => by simp [initial_eq]⟩
  | @insert i s hi ih =>
    obtain ⟨S,w,c⟩ := ih
    refine ⟨S.thenDo (reflect R i),?_,?_⟩
    · intro j
      rw [then_eq,w]
      by_cases e : i=j
      · subst j
        simp [hi,reflect_Wg]
      · simp only [Finset.mem_insert,Ne.symm e,false_or]
        split
        · rw [reflect_Ct,if_neg e]
        · rw [reflect_Wg,if_neg e]
    · intro j
      rw [then_eq,c]
      by_cases e : i=j
      · subst j
        simp [hi,reflect_Ct]
      · simp only [Finset.mem_insert,Ne.symm e,false_or]
        split
        · rw [reflect_Wg,if_neg e]
        · rw [reflect_Ct,if_neg e]

def unsigned (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] : Change R I :=
  (partial_change R (Finset.univ : Finset I)).choose

def signed (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] : Change R I :=
  (unsigned R I).thenDo (overall R I)

theorem unsigned_Wg (i : I) : (unsigned R I).equiv (Wg R i) = Ct R i := by
  simpa [unsigned] using (partial_change R (Finset.univ : Finset I)).choose_spec.1 i

theorem unsigned_Ct (i : I) : (unsigned R I).equiv (Ct R i) = Wg R i := by
  simpa [unsigned] using (partial_change R (Finset.univ : Finset I)).choose_spec.2 i

theorem signed_Wg (i : I) : (signed R I).equiv (Wg R i) = -Ct R i := by
  rw [signed,then_eq,unsigned_Wg,overall_eq,Ct,parity_contract]

theorem signed_Ct (i : I) : (signed R I).equiv (Ct R i) = -Wg R i := by
  rw [signed,then_eq,unsigned_Ct,overall_eq,Wg,parity_wedge]

theorem decomp_W (v : I → R) : wedge (R:=R) v = ∑ i, v i • Wg R i := by
  have hv : (∑ i, v i • (Pi.single i 1 : I → R)) = v := by
    funext a
    rw [Finset.sum_apply,Finset.sum_eq_single a]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · intro i _ hi; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
    · simp
  conv => lhs; rw [← hv,map_sum]
  simp only [map_smul,Wg]

theorem decomp_C (v : I → R) : contract (rowAll v) = ∑ i, v i • Ct R i := by
  simp only [rowAll,map_sum,map_smul,Ct]

theorem signed_W (v : I → R) :
    (signed R I).equiv (wedge (R:=R) v) = -contract (rowAll v) := by
  rw [decomp_W,decomp_C,map_sum]
  simp only [map_smul,signed_Wg,smul_neg,Finset.sum_neg_distrib]

theorem signed_C (v : I → R) :
    (signed R I).equiv (contract (rowAll v)) = -wedge (R:=R) v := by
  rw [decomp_W,decomp_C,map_sum]
  simp only [map_smul,signed_Ct,smul_neg,Finset.sum_neg_distrib]

#print axioms signed_Wg
#print axioms signed_Ct
#print axioms signed_W
#print axioms signed_C
end AxisSwap
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
