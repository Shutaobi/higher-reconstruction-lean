import HROriginalKMD5CentralThreeAmbientEquiv
import HROriginalKMActualD5CentralTargetQuotient

/-! The exact t=0 section of the completed contraction target is
the classical three-variable D5 hypersurface ring. The coordinate
called Chart.Axis.u here is the image of the original y. This does
not assert anything about the resolution fibre or about a general
hyperplane criterion for cDV. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (X)
universe u
variable (K : Type u) [Field K]

def originalD5DuValEquation : Chart.Ring3 K :=
  (X Chart.Axis.x)^2 + X Chart.Axis.u * (X Chart.Axis.z)^2 + (X Chart.Axis.u)^4

def originalD5DuValIdeal : Ideal (Chart.Ring3 K) := Ideal.span {originalD5DuValEquation K}
abbrev OriginalD5DuValRing := Chart.Ring3 K ⧸ originalD5DuValIdeal K

theorem originalD5CentralAmbientThreeEquiv_reads_DuValEquation :
    originalD5CentralAmbientThreeEquiv K
        (Ideal.Quotient.mk (originalD5TimeIdeal K) (canonicalD5CentralEquation (K := K))) =
      originalD5DuValEquation K := by
  rw [originalD5CentralAmbientThreeEquiv_read]
  simp only [canonicalD5CentralEquation, originalD5DuValEquation, map_add, map_mul, map_pow,
    d5centralCut_X, d5centralVars]

private theorem originalD5CentralAmbientThreeEquiv_maps_equation :
    originalD5DuValIdeal K =
      Ideal.map (originalD5CentralAmbientThreeEquiv K).toRingHom
        (originalD5CentralAmbientEquationIdeal K) := by
  rw [originalD5DuValIdeal, originalD5CentralAmbientEquationIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {originalD5DuValEquation K} =
    Ideal.span {originalD5CentralAmbientThreeEquiv K
      (Ideal.Quotient.mk (originalD5TimeIdeal K) (canonicalD5CentralEquation (K := K)))}
  rw [originalD5CentralAmbientThreeEquiv_reads_DuValEquation]

variable [CharZero K] (c : K)

def originalD5TargetCentralDuValEquiv :
    (Local.BaseRing c ⧸ originalD5TargetTimeIdeal c) ≃+* OriginalD5DuValRing K :=
  (originalD5CentralTargetEquiv c).trans
    (Ideal.quotientEquiv (originalD5CentralAmbientEquationIdeal K) (originalD5DuValIdeal K)
      (originalD5CentralAmbientThreeEquiv K) (originalD5CentralAmbientThreeEquiv_maps_equation K))

theorem originalD5TargetCentralDuValEquiv_read (f : S K) :
    originalD5TargetCentralDuValEquiv K c
      (Ideal.Quotient.mk (originalD5TargetTimeIdeal c) (Ideal.Quotient.mk (Local.equation c) f)) =
      Ideal.Quotient.mk (originalD5DuValIdeal K) (d5centralCut K f) := by
  unfold originalD5TargetCentralDuValEquiv
  rw [RingEquiv.trans_apply, originalD5CentralTargetEquiv_read, Ideal.quotientEquiv_mk,
    originalD5CentralAmbientThreeEquiv_read]

theorem originalD5TargetCentralDuValEquiv_read_C (a : K) :
    originalD5TargetCentralDuValEquiv K c
      (Ideal.Quotient.mk (originalD5TargetTimeIdeal c)
        (Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C a))) =
      Ideal.Quotient.mk (originalD5DuValIdeal K) (MvPowerSeries.C a) := by
  rw [originalD5TargetCentralDuValEquiv_read]
  exact congrArg (Ideal.Quotient.mk (originalD5DuValIdeal K)) ((d5centralCut K).commutes a)

#print axioms originalD5CentralAmbientThreeEquiv_reads_DuValEquation
#print axioms originalD5TargetCentralDuValEquiv
#print axioms originalD5TargetCentralDuValEquiv_read
#print axioms originalD5TargetCentralDuValEquiv_read_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
