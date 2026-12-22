import D5ActualKMChainSimpleWallLaurentReciprocal
import D5ActualKMChainSimpleWallConstantCoefficients

/-! Both actual original adjacent pair legs are the standard
localization and reciprocal polynomial maps on the wall, as ring
maps on the whole original pivots, not just individual generators. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMOriginalAdjacentVPair
universe u v
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem originalVWallPivotHom_ext (r : Fin 5) {S : Type v} [CommRing S]
    (f g : EAt K r →+* S)
    (hC : ∀ a : W4Universal.Cartan K, f (eAtCoeff K r a) = g (eAtCoeff K r a))
    (hP : f (pAt K r) = g (pAt K r)) (hQ : f (qAt K r) = g (qAt K r)) : f = g := by
  have h : f.comp (eAtMk K r) = g.comp (eAtMk K r) := by
    apply MvPolynomial.ringHom_ext
    · exact hC
    · intro a
      cases a
      · exact hP
      · exact hQ
  have hs : Function.Surjective (eAtMk K r) := Ideal.Quotient.mk_surjective
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact DFunLike.congr_fun h y

def actualKMChainSimpleWallRightToLaurent (j : Fin 4) :
    Polynomial (ActualKMChainSimpleWallBase K j) →+* ActualKMChainSimpleWallLaurent K j :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j)).comp Polynomial.C)
    (IsLocalization.Away.invSelf (Polynomial.X : Polynomial (ActualKMChainSimpleWallBase K j)))

theorem actualKMChainSimpleWallPairRead_right (j : Fin 4) (z : EAt K j.succ) :
    actualKMChainSimpleWallPairRead K j (originalAdjacentVPairRight K j z) =
      actualKMChainSimpleWallRightToLaurent K j (actualKMChainSimpleWallPivotRead K j true z) := by
  have h : (actualKMChainSimpleWallPairRead K j).comp (originalAdjacentVPairRight K j) =
      (actualKMChainSimpleWallRightToLaurent K j).comp (actualKMChainSimpleWallPivotRead K j true) := by
    apply originalVWallPivotHom_ext K j.succ
    · intro a
      simp only [RingHom.comp_apply, actualKMChainSimpleWallPairRead_right_coeff]
      have read : actualKMChainSimpleWallPivotRead K j true (eAtCoeff K j.succ a) =
          actualKMChainSimpleWallCoeff K j a :=
        actualKMChainSimpleWallPivotRead_coeff K j true a
      have he := actualKMChainSimpleWallCoeff_congr_constant K j
        (algebraMap (Polynomial (ActualKMChainSimpleWallBase K j)) (ActualKMChainSimpleWallLaurent K j))
        (actualKMChainSimpleWallRightToLaurent K j) (fun x => by
          simp only [actualKMChainSimpleWallRightToLaurent, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RingHom.comp_apply])
      exact (DFunLike.congr_fun he a).trans
        (congrArg (fun x : Polynomial (ActualKMChainSimpleWallBase K j) =>
          actualKMChainSimpleWallRightToLaurent K j x) read.symm)
    · simp only [RingHom.comp_apply, actualKMChainSimpleWallPairRead_right_p_inverse]
      have read : actualKMChainSimpleWallPivotRead K j true (pAt K j.succ) = Polynomial.X :=
        actualKMChainSimpleWallPivotRead_p K j true
      have hx : actualKMChainSimpleWallRightToLaurent K j Polynomial.X =
          IsLocalization.Away.invSelf (Polynomial.X : Polynomial (ActualKMChainSimpleWallBase K j)) := by
        simp only [actualKMChainSimpleWallRightToLaurent, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact hx.symm.trans (congrArg (fun x : Polynomial (ActualKMChainSimpleWallBase K j) =>
        actualKMChainSimpleWallRightToLaurent K j x) read.symm)
    · simp only [RingHom.comp_apply, actualKMChainSimpleWallPairRead_right_q]
      have read : actualKMChainSimpleWallPivotRead K j true (qAt K j.succ) = 0 :=
        actualKMChainSimpleWallPivotRead_q K j true
      exact (map_zero (actualKMChainSimpleWallRightToLaurent K j)).symm.trans
        (congrArg (fun x : Polynomial (ActualKMChainSimpleWallBase K j) =>
          actualKMChainSimpleWallRightToLaurent K j x) read.symm)
  exact DFunLike.congr_fun h z

#print axioms actualKMChainSimpleWallPairRead_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
