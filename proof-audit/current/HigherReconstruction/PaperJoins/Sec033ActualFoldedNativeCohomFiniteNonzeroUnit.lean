import HigherReconstruction.PaperJoins.Sec033ActualFoldedPacketNativeRowSemantics

/-! The actual native folded cohomology has finite dimension in both
degrees and a nonzero class of its literal unit. These are the
ordinary field-minimal-model hypotheses; they are not taken from
CF over the original field, nor from any marked comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalPoint
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable (b : I→P k I) (e : Bool)
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

theorem actualFoldedCohomFinite33 (h : HExt.Deep b) (n : ℤ) :
    FiniteDimensional k (H (HExt.model b e).c n) :=
  FiniteDimensional.of_injective (coords h.clean e n).toLinearMap (coords h.clean e n).injective

private def unitAddress33 (I : Type v) [Fintype I] : Address I 0 :=
  ⟨floorIdx I,0,by simp [Side.shift_first,floorIdx,len,vacuum_weight]⟩

private theorem unitIdentitySample33 :
    Side.sample Side.first (1:ordinary k I) (floorIdx I) 0=1 := by
  have hc : coeffs (1:ordinary k I) (floorIdx I) (floorIdx I)=1 := by
    change (exteriorPiBasis (Target k I) I).repr ((exteriorPiBasis (Target k I) I) (floorIdx I)) (floorIdx I)=1
    simp
  change (origin k I (coeffs (1:ordinary k I) (floorIdx I) (floorIdx I))) 0=1
  rw [hc,map_one]
  change (Finsupp.single (0:ℤ) (1:k)) 0=1
  simp

theorem actualFoldedUnitClassNonzero33 (h : HExt.Deep b) :
    cls (HExt.model b e).c 0 ⟨(HExt.model b e).u,(HExt.model b e).du⟩ ≠ 0 := by
  intro hz
  cases e with
  | false =>
    let i : Coord I false 0 := unitAddress33 I
    have hc : coords h.clean false 0
        (cls (HExt.model b false).c 0 ⟨(HExt.model b false).u,(HExt.model b false).du⟩) = 0 := by
      rw [hz, map_zero]
    rw [coords_cls,into_unit] at hc
    have hz' := congrFun hc i
    change Side.sample Side.first (1:ordinary k I) (floorIdx I) 0=0 at hz'
    exact one_ne_zero ((unitIdentitySample33 (k:=k) (I:=I)).symm.trans hz')
  | true =>
    let i : Coord I true 0 := Sum.inl (unitAddress33 I)
    have hc : coords h.clean true 0
        (cls (HExt.model b true).c 0 ⟨(HExt.model b true).u,(HExt.model b true).du⟩) = 0 := by
      rw [hz, map_zero]
    rw [coords_cls,into_unit] at hc
    have hz' := congrFun hc i
    change Side.sample Side.first (1:ordinary k I) (floorIdx I) 0=0 at hz'
    exact one_ne_zero ((unitIdentitySample33 (k:=k) (I:=I)).symm.trans hz')

#print axioms actualFoldedCohomFinite33
#print axioms actualFoldedUnitClassNonzero33
end HigherReconstruction.ContactDescent.Small
