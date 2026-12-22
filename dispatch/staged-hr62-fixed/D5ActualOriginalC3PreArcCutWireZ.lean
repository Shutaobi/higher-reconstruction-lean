import D5ActualOriginalResidualFibreWireZ
import HROriginalKMOriginalArcPivotPolynomialReads

/-! Keep all five old Cartan roots while cutting q₂=2 in the original
middle residual chart. The actual Wire Z read is quadratic in the
uncut variable p₂, with leading coefficient 4. This is the relation
for the finiteness of the original cut, not a new fibre equation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalResidualOffWireReads
open HROriginalSecondChartOriginalSurface HROriginalKMPivotArcPolynomial
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

abbrev OriginalC3PreArcCutRing := Polynomial (OriginalResidualBase K)

local instance originalC3PreArcCutCartanAlgebra :
    Algebra (OriginalResidualBase K) (EAt K (2 : Fin 5)) := (originalResidualBScalar K 2).toAlgebra

private def originalC3PreArcCutEval : OriginalResidualPolynomial K →+* OriginalC3PreArcCutRing K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun b : Bool => if b then 2 else Polynomial.X)

def originalC3PreArcCutRead : EAt K (2 : Fin 5) →+* OriginalC3PreArcCutRing K :=
  (originalC3PreArcCutEval K).comp (originalResidualPolynomialEquiv K 2).toRingHom

def originalC3PreArcCutWireMap : HROriginalWireBase.Surface K →+* OriginalC3PreArcCutRing K :=
  (originalC3PreArcCutRead K).comp (originalPivotSurfaceScalar K 2)

theorem originalC3PreArcCutRead_p :
    originalC3PreArcCutRead K (pAt K 2) = Polynomial.X := by
  change originalC3PreArcCutEval K
    (originalResidualPolynomialEquiv K 2 (eAtMk K 2 (MvPolynomial.X false))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ]
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalC3PreArcCutRead_q :
    originalC3PreArcCutRead K (qAt K 2) = 2 := by
  change originalC3PreArcCutEval K
    (originalResidualPolynomialEquiv K 2 (eAtMk K 2 (MvPolynomial.X true))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ]
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalC3PreArcCutRead_Cartan (b : OriginalResidualBase K) :
    originalC3PreArcCutRead K (originalResidualBScalar K 2 b) = Polynomial.C b := by
  change originalC3PreArcCutEval K
    (originalResidualPolynomialEquiv K 2 (originalResidualBScalar K 2 b)) = _
  rw [(originalResidualPolynomialEquiv K 2).commutes b]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem originalC3PreArcCutWireMap_Cartan (b : OriginalParameters K) :
    originalC3PreArcCutWireMap K (originalBToSurface K b) = Polynomial.C b := by
  have h := DFunLike.congr_fun (originalPivotSurfaceScalar_Cartan K (2 : Fin 5)) b
  change originalC3PreArcCutRead K (originalPivotSurfaceScalar K 2 (originalBToSurface K b)) = _
  exact (congrArg (originalC3PreArcCutRead K) h).trans (originalC3PreArcCutRead_Cartan K b)

abbrev originalC3PreArcCutB (j : Fin 5) : OriginalC3PreArcCutRing K :=
  Polynomial.C (MvPolynomial.X j)

private theorem originalC3PreArcCutRead_b (j : Fin 5) :
    originalC3PreArcCutRead K (eAtCoeff K 2 (MvPolynomial.X (some j))) = originalC3PreArcCutB K j := by
  have h : originalResidualBScalar K 2 (MvPolynomial.X j) = eAtCoeff K 2 (MvPolynomial.X (some j)) := by
    change eAtCoeff K 2 (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) = _
    rw [MvPolynomial.rename_X]
  rw [← h, originalC3PreArcCutRead_Cartan]

def originalC3PreArcCutV : OriginalC3PreArcCutRing K :=
  Polynomial.X * 2 - originalC3PreArcCutB K 2

private theorem originalC3PreArcCutRead_none :
    originalC3PreArcCutRead K (eAtCoeff K 2 (MvPolynomial.X none)) = originalC3PreArcCutV K := by
  let f := originalC3PreArcCutRead K
  have h := congrArg f (universal_residual_pq K (2 : Fin 5))
  change f (pAt K 2 * qAt K 2) =
    f (eAtCoeff K 2 (MvPolynomial.X none + MvPolynomial.X (some (2 : Fin 5)))) at h
  rw [map_mul, originalC3PreArcCutRead_p, originalC3PreArcCutRead_q,
    map_add, map_add, originalC3PreArcCutRead_b] at h
  exact eq_sub_iff_add_eq.mpr h.symm

private theorem originalC3PreArcCutRead_ell (j : Fin 5) :
    originalC3PreArcCutRead K (eAtCoeff K 2 (ell K j)) =
      originalC3PreArcCutV K + originalC3PreArcCutB K j := by
  change originalC3PreArcCutRead K (eAtCoeff K 2 (MvPolynomial.X none + MvPolynomial.X (some j))) = _
  rw [map_add, map_add, originalC3PreArcCutRead_none, originalC3PreArcCutRead_b]

private theorem originalC3MiddlePivot_suffix :
    suffixAt K (2 : Fin 5) = ell K (3 : Fin 5) * ell K (4 : Fin 5) := by
  change
    (if (2 : Fin 5) < 0 then ell K 0 else 1) *
    (if (2 : Fin 5) < 1 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 then ell K 2 else 1) *
    (if (2 : Fin 5) < 3 then ell K 3 else 1) *
    (if (2 : Fin 5) < 4 then ell K 4 else 1) = _
  simp only [if_neg (by decide : ¬ (2 : Fin 5) < 0), if_neg (by decide : ¬ (2 : Fin 5) < 1),
    if_neg (by decide : ¬ (2 : Fin 5) < 2), if_pos (by decide : (2 : Fin 5) < 3),
    if_pos (by decide : (2 : Fin 5) < 4), one_mul]

theorem originalC3PreArcCutWireMap_Z :
    originalC3PreArcCutWireMap K (originalWireZMark K) =
      (originalC3PreArcCutV K)^2 +
        2 * (originalC3PreArcCutB K 3 + originalC3PreArcCutB K 4) * originalC3PreArcCutV K +
        2 * originalC3PreArcCutB K 3 * originalC3PreArcCutB K 4 := by
  change originalC3PreArcCutRead K (originalPivotSurfaceScalar K 2 (originalWireZMark K)) = _
  rw [originalResidualFibreWireZ_reads, originalC3MiddlePivot_suffix]
  simp only [map_sub, map_mul, map_pow, originalC3PreArcCutRead_p, originalC3PreArcCutRead_q,
    originalC3PreArcCutRead_ell, originalC3PreArcCutRead_b, originalC3PreArcCutV]
  ring

theorem originalC3PreArcCutWireMap_Z_quadratic :
    originalC3PreArcCutWireMap K (originalWireZMark K) =
      4 * (Polynomial.X : OriginalC3PreArcCutRing K)^2 +
        4 * (originalC3PreArcCutB K 3 + originalC3PreArcCutB K 4 - originalC3PreArcCutB K 2) * Polynomial.X +
        ((originalC3PreArcCutB K 2)^2 -
          2 * (originalC3PreArcCutB K 3 + originalC3PreArcCutB K 4) * originalC3PreArcCutB K 2 +
          2 * originalC3PreArcCutB K 3 * originalC3PreArcCutB K 4) := by
  rw [originalC3PreArcCutWireMap_Z, originalC3PreArcCutV]
  ring

#print axioms originalC3PreArcCutRead_p
#print axioms originalC3PreArcCutRead_q
#print axioms originalC3PreArcCutWireMap_Cartan
#print axioms originalC3PreArcCutWireMap_Z
#print axioms originalC3PreArcCutWireMap_Z_quadratic
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
