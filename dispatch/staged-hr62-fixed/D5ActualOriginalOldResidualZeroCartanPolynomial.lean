import D5ActualOriginalWireZeroCartanPushout
import D5ActualKMUniversalResidualBaseFlat
import D5GeoKMOriginalMvPolynomialPushoutUniverses

/-! The old residual chart EAt at the literal Cartan origin has the
ordinary two-variable polynomial affine scheme as its actual scalar
pushout with the original B and K arrows. It is the checked B-linear
old residual presentation, not a new resolution chart. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual W4Universal HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses

universe u
variable (K : Type u) [Field K]

def originalOldResidualZeroCartanRead (r : Fin 5) : EAt K r →+* MvPolynomial Bool K := by
  letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
  exact (MvPolynomial.map (originalCartanOrigin K)).comp (originalResidualPolynomialEquiv K r).toRingHom

theorem originalOldResidualZeroCartan_isPushout (r : Fin 5) :
    IsPushout
      (CommRingCat.ofHom (originalResidualBScalar K r))
      (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (originalOldResidualZeroCartanRead K r))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial Bool K)) := by
  let B := OriginalParameters K
  letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
  let e : EAt K r ≃ₐ[OriginalResidualBase K] OriginalResidualPolynomial K :=
    originalResidualPolynomialEquiv K r
  have hbase : IsPushout
      (CommRingCat.ofHom (RingHom.id B)) (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (RingHom.id K)) :=
    IsPushout.id_horiz (CommRingCat.ofHom (originalCartanOrigin K))
  have hpoly := originalPolynomialPushout (R := B) (A := B) (B := K) (N := K)
    (f := RingHom.id B) (g := originalCartanOrigin K)
    (p := originalCartanOrigin K) (m := RingHom.id K) Bool hbase
  refine hpoly.of_iso (Iso.refl _) e.toRingEquiv.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change e.symm (MvPolynomial.C b) = originalResidualBScalar K r b
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (e.commutes b).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change MvPolynomial.map (originalCartanOrigin K) a =
      MvPolynomial.map (originalCartanOrigin K) (e (e.symm a))
    rw [AlgEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

#print axioms originalOldResidualZeroCartanRead
#print axioms originalOldResidualZeroCartan_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
