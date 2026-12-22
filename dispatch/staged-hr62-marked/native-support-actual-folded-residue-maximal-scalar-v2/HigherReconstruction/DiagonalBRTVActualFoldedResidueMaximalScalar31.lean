import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroLinear31

/-! The exact folded original point has an actual PV arrow to R/m.
A maximal-ideal scalar annihilates that arrow by original R-linearity.
Its identity class is therefore annihilated in the very same native
SY model, by cancellation of the checked invertible PV. Nothing
here asserts that the identity class is nonzero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : Splits F b)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
local notation "X" => s.entryCok (Z2.fold (point hb))
local notation "V" => actualSYReferenceSingularity31 k (R:=R)

theorem foldedPVEntry_comp_maximalScalar31 {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (s.foldedPVEntryArrow31 h hb).comp (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 := by
  ext x
  change (s.foldedPVEntryArrow31 h hb) (r • x) = 0
  rw [map_smul]
  let J := IsLocalRing.maximalIdeal R
  let z : R ⧸ J := (s.foldedPVEntryArrow31 h hb) x
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective z
  change r • z = 0
  rw [← hw]
  change Ideal.Quotient.mk J (r*w) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right w hr)

include h in
theorem actualSYReferenceFoldedPV_maximalScalarZero31 (hF : F ≠ 0)
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (V).coh.fromMap (M:=X) (N:=X) (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 := by
  let U : OriginalCohCat31 R := ⟨X⟩
  let K : OriginalCohCat31 R := ⟨Coh.residue R⟩
  let G := OriginalCohCat31.projectionFunctor31 (V)
  let a : U ⟶ K := s.foldedPVEntryArrow31 h hb
  let e : U ⟶ U := r • (LinearMap.id : (X).M →ₗ[R] (X).M)
  let U₀ : Table.OriginalHZeroObj31 (V).model.dg := ⟨(V).coh.atModule X⟩
  let K₀ : Table.OriginalHZeroObj31 (V).model.dg := ⟨(V).coh.atModule (Coh.residue R)⟩
  let p : U₀ ⟶ K₀ := G.map a
  let g : U₀ ⟶ U₀ := G.map e
  letI : IsIso p := (Table.originalHZero_isIso_iff31 ((V).model.dg) _).mpr
    (actualSYReferenceFoldedPV_invertible31 k s h hb hF)
  have hz : g ≫ p = (0 : U₀ ⟶ K₀) := by
    change G.map e ≫ G.map a = (0 : U₀ ⟶ K₀)
    rw [← G.map_comp]
    change (V).coh.fromMap (M:=X) (N:=Coh.residue R)
      ((s.foldedPVEntryArrow31 h hb).comp (r • (LinearMap.id : (X).M →ₗ[R] (X).M))) = 0
    rw [foldedPVEntry_comp_maximalScalar31 k s h hb hr, map_zero]
  change g = (0 : U₀ ⟶ U₀)
  apply (cancel_mono p).mp
  rw [zero_comp]
  exact hz

#print axioms foldedPVEntry_comp_maximalScalar31
#print axioms actualSYReferenceFoldedPV_maximalScalarZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
