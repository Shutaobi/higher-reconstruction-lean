import D5ActualKMSpinPlusWallV2AmbientRead
import D5ActualWallVPlaneAxisMap

/-! The q=1 polynomial axis is the exact previously constructed
V₂ line map after the actual Cartan base change. In particular the
coordinate on the curve remains v, so its original p is v+b₂. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K]

local instance actualKMSpinPlusV2AxisAlgebra :
    Algebra (OriginalResidualBase K) (EAt K 2) :=
  (originalResidualBScalar K 2).toAlgebra

def actualKMSpinPlusWallV2PlaneAxis :
    MvPolynomial Bool (ActualKMSpinPlusWallBase K) →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  actualWallVPlaneAxisMap (actualKMSpinPlusWallRead K (MvPolynomial.X (2 : Fin 5)))

private theorem actualKMSpinPlusWallV2PivotCartan :
    (actualKMSpinPlusWallPivotRead K).comp (originalResidualBScalar K 2) =
      Polynomial.C.comp (actualKMSpinPlusWallRead K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change actualKMSpinPlusWallPivotRead K
      (eAtCoeff K 2 (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C k))) =
        Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.C k))
    rw [MvPolynomial.rename_C, actualKMSpinPlusWallPivotRead_coeff]
    simp only [actualKMSpinPlusWallCoeff, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  · intro j
    change actualKMSpinPlusWallPivotRead K
      (eAtCoeff K 2 (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) =
        Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.X j))
    rw [MvPolynomial.rename_X, actualKMSpinPlusWallPivotRead_coeff]
    exact actualKMSpinPlusWallCoeff_X K (some j)

theorem actualKMSpinPlusWallV2PlaneAxis_reads_original :
    (actualKMSpinPlusWallV2PlaneAxis K).comp (actualKMSpinPlusWallV2AmbientRead K) =
      actualKMSpinPlusWallPivotRead K := by
  let ea := originalResidualPolynomialEquiv K 2
  let e := ea.toRingEquiv
  let f := actualKMSpinPlusWallV2PlaneAxis K
  let a := actualKMSpinPlusWallV2AmbientRead K
  let g := actualKMSpinPlusWallPivotRead K
  have heC (b : OriginalResidualBase K) : e.symm (MvPolynomial.C b) = originalResidualBScalar K 2 b :=
    e.injective ((e.apply_symm_apply _).trans (ea.commutes b).symm)
  have hp : e.symm (MvPolynomial.X false) = pAt K 2 :=
    e.injective ((e.apply_symm_apply _).trans (show e (pAt K 2) = _ from
      HROriginalKMPivotArcPolynomial.originalResidualPolynomialEquiv_reads_PQ K 2 false).symm)
  have hq : e.symm (MvPolynomial.X true) = qAt K 2 :=
    e.injective ((e.apply_symm_apply _).trans (show e (qAt K 2) = _ from
      HROriginalKMPivotArcPolynomial.originalResidualPolynomialEquiv_reads_PQ K 2 true).symm)
  have h : (f.comp a).comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change f (a (e.symm (MvPolynomial.C b))) = g (e.symm (MvPolynomial.C b))
      rw [heC, actualKMSpinPlusWallV2AmbientRead_C]
      exact (actualWallVPlaneAxisMap_C _ _).trans (RingHom.congr_fun (actualKMSpinPlusWallV2PivotCartan K) b).symm
    · intro b
      cases b
      · change f (a (e.symm (MvPolynomial.X false))) = g (e.symm (MvPolynomial.X false))
        rw [hp, actualKMSpinPlusWallV2AmbientRead_p, actualKMSpinPlusWallPivotRead_p,
          actualKMSpinPlusWallCoeff_factor]
        exact actualWallVPlaneAxisMap_p _
      · change f (a (e.symm (MvPolynomial.X true))) = g (e.symm (MvPolynomial.X true))
        rw [hq, actualKMSpinPlusWallV2AmbientRead_q, actualKMSpinPlusWallPivotRead_q]
        exact actualWallVPlaneAxisMap_q _
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  exact RingHom.congr_fun h y

#print axioms actualKMSpinPlusWallV2PivotCartan
#print axioms actualKMSpinPlusWallV2PlaneAxis_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
