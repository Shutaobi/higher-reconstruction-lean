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

section PlainQuotientTransport

variable {R C E : Type*} [Ring R]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

private def pinBothQuotients (P : Submodule R C) (Q : Submodule R E)
    (f : C →ₗ[R] E) (h : P ≤ Q.comap f) : (C ⧸ P) →ₗ[R] E ⧸ Q :=
  P.mapQ Q f h

private theorem pinBothQuotients_mk (P : Submodule R C) (Q : Submodule R E)
    (f : C →ₗ[R] E) (h : P ≤ Q.comap f) (z : C) :
    pinBothQuotients P Q f h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (f z) :=
  Submodule.mapQ_apply P Q f z

end PlainQuotientTransport

private theorem algebraicCycleMap_le_comap (p : ℤ) :
    (source ad).bar.boundaries p ≤
      (exacts (algebraicHomComplex ad hb) (p+1)).comap (algebraicCycleMap ad hb p) := by
  intro z hz
  exact algebraicCycleMap_boundary ad hb z hz

def algebraicToBimodule (p : ℤ) :=
  pinBothQuotients (R := k) (C := ↥((source ad).bar.cycles p))
    (E := ↥(cycles (algebraicHomComplex ad hb) (p+1)))
    ((source ad).bar.boundaries p) (exacts (algebraicHomComplex ad hb) (p+1))
    (algebraicCycleMap ad hb p) (algebraicCycleMap_le_comap ad hb p)

theorem algebraicToBimodule_cls {p : ℤ} (z : (source ad).bar.cycles p) :
    algebraicToBimodule ad hb p ((source ad).bar.cls p z) =
      cls (algebraicHomComplex ad hb) (p+1)
        ((toTarget ad (markedTest z)).asCycle hb (incl_inj ad)) := by
  have hread := pinBothQuotients_mk (R := k) (C := ↥((source ad).bar.cycles p))
    (E := ↥(cycles (algebraicHomComplex ad hb) (p+1)))
    ((source ad).bar.boundaries p) (exacts (algebraicHomComplex ad hb) (p+1))
    (algebraicCycleMap ad hb p) (algebraicCycleMap_le_comap ad hb p) z
  calc
    _ = cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) := hread
    _ = _ := congrArg (cls (algebraicHomComplex ad hb) (p+1)) (algebraicCycleMap_old ad hb z)

#print axioms algebraicCycleMap_boundary
#print axioms algebraicToBimodule
#print axioms algebraicToBimodule_cls
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
