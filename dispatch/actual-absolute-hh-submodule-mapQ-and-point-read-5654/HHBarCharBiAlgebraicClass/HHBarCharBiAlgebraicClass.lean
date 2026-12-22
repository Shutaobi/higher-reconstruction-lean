import HigherReconstruction.HHBarCharBiAlgebraicCycles

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (markedTest algebraicCoeval algebraicCoeval_add algebraicCoeval_smul)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)


theorem algebraicCycleMap_boundary {p : ℤ} (z : (source ad).bar.cycles p)
    (hz : z ∈ (source ad).bar.boundaries p) :
    algebraicCycleMap ad hb p z ∈ exacts (algebraicHomComplex ad hb) (p+1) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, p=n+1 := ⟨p-1,by omega⟩
  have hz0 : (source ad).bar.cls (n+1) z = 0 := by
    have hsub : z - (0 : (source ad).bar.cycles (n+1)) = z := sub_zero z
    have hmem : z - (0 : (source ad).bar.cycles (n+1)) ∈
        (source ad).bar.boundaries (n+1) := hsub.symm ▸ hz
    exact (((source ad).bar.cls_eq z 0).mpr hmem).trans (map_zero _)
  obtain ⟨x,hx,he⟩ := ((source ad).bar.cls_zero z).mp hz0
  rw [show n+1-1=n by omega] at hx he
  have hcycle : (source ad).bar.diff n x ∈ (source ad).bar.cycles (n+1) :=
    ⟨(source ad).bar.diff_form hx,(source ad).bar.diff_square n x⟩
  let w : (source ad).bar.cycles (n+1) := ⟨_,hcycle⟩
  have ew : w = z := Subtype.ext he
  change (algebraicCycleMap ad hb (n+1) z).val ∈ boundaries (algebraicHomComplex ad hb) ((n+1)+1)
  refine (boundary_at _).mpr ⟨-algebraicMap ad hb hx,?_⟩
  calc
    _ = -((algebraicHomComplex ad hb).d (n+1) (algebraicMap ad hb hx)) := map_neg _ _
    _ = algebraicMap ad hb ((source ad).bar.diff_form hx) := by rw [algebraicMap_d,neg_neg]
    _ = (algebraicCycleMap ad hb (n+1) w).val := (algebraicCycleMap_app ad hb w).symm
    _ = _ := congrArg (fun v => (algebraicCycleMap ad hb (n+1) v).val) ew

theorem algebraicCycleMap_killed {p : ℤ} (z : (source ad).bar.cycles p)
    (hz : z ∈ (source ad).bar.boundaries p) :
    cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact algebraicCycleMap_boundary ad hb z hz

def algebraicToBimodule (p : ℤ) :
    (source ad).bar.HH p →ₗ[k] H (algebraicHomComplex ad hb) (p+1) :=
  ((source ad).bar.boundaries p).mapQ (exacts (algebraicHomComplex ad hb) (p+1))
    (algebraicCycleMap ad hb p) (fun z hz => algebraicCycleMap_boundary ad hb z hz)

theorem algebraicToBimodule_cls {p : ℤ} (z : (source ad).bar.cycles p) :
    algebraicToBimodule ad hb p ((source ad).bar.cls p z) =
      cls (algebraicHomComplex ad hb) (p+1)
        ((toTarget ad (markedTest z)).asCycle hb (incl_inj ad)) := by
  change cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) = _
  rw [algebraicCycleMap_old]

#print axioms algebraicCycleMap_boundary
#print axioms algebraicToBimodule
#print axioms algebraicToBimodule_cls
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
