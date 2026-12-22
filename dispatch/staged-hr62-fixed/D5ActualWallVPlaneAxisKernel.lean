import D5ActualWallVPlaneAxisMap
import D5ActualWallPrincipalKernelConjugate
import D5ActualWallMonicPolynomialAxis

/-! In the V plane the original q-axis cut is a genuine closed
principal regular immersion; no base-flat hypothesis of the chosen wall. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {S : Type u} [CommRing S] (b : S)

theorem actualWallVPlaneAxisMap_ker :
    RingHom.ker (actualWallVPlaneAxisMap b) =
      Ideal.span ({MvPolynomial.X true - 1} : Set (MvPolynomial Bool S)) := by
  let e := actualWallBoolIterEquiv S
  let v := Polynomial.evalRingHom (1 : Polynomial S)
  let t := actualWallPolynomialTranslate b
  let f := t.toRingHom.comp v
  have h0 : RingHom.ker f = RingHom.ker v := by
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    change t (v p) = 0 ↔ v p = 0
    constructor
    · intro h
      exact t.injective (h.trans (map_zero t).symm)
    · intro h
      rw [h,map_zero]
  have hh : e (MvPolynomial.X true-1) = Polynomial.X - Polynomial.C (1 : Polynomial S) := by
    rw [map_sub, actualWallBoolIterEquiv_true, map_one, map_one]
  have hf : RingHom.ker f = Ideal.span ({e (MvPolynomial.X true-1)} : Set (Polynomial (Polynomial S))) :=
    (h0.trans (actualWallAxisEval_ker (1 : Polynomial S))).trans
      (congrArg (fun Z : Polynomial (Polynomial S) => Ideal.span ({Z} : Set _)) hh.symm)
  exact actualWallPrincipalKernel_conjugate e f (MvPolynomial.X true-1) hf

theorem actualWallVPlaneAxisMap_surjective : Function.Surjective (actualWallVPlaneAxisMap b) :=
  (actualWallPolynomialTranslate b).surjective.comp
    ((actualWallAxisEval_surjective (1 : Polynomial S)).comp (actualWallBoolIterEquiv S).surjective)

theorem actualWallVPlaneAxis_regular : IsLeftRegular (MvPolynomial.X true - (1 : MvPolynomial Bool S)) := by
  apply actualWallPrincipalRegular_conjugate (actualWallBoolIterEquiv S)
  rw [map_sub, actualWallBoolIterEquiv_true, map_one, ← Polynomial.C_1]
  exact (Polynomial.monic_X_sub_C (1 : Polynomial S)).isRegular.left

#print axioms actualWallVPlaneAxisMap_ker
#print axioms actualWallVPlaneAxisMap_surjective
#print axioms actualWallVPlaneAxis_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
