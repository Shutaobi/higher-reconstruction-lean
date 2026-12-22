import HROriginalKMMarkedP1Native

/-! On any affine test scheme the two actual standard chart maps agree
when their selected coordinates are mutual inverses. The witness is
the map to the literal common principal open. Coefficients stay fixed. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable (read : R →+* S) (x y : S)

def lineRead : LineAffineRing R →+* S :=
  MvPolynomial.eval₂Hom read (fun _ => x)

theorem lineRead_C (t : R) : lineRead read x (MvPolynomial.C t) = read t :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem lineRead_x : lineRead read x (lineX R) = x :=
  MvPolynomial.eval₂Hom_X' _ _ _

def lineTestChart : Spec (CommRingCat.of S) ⟶ lineAffine R :=
  exactSpecMap (lineRead read x)

theorem lineTestChart_toBase :
    lineTestChart read x ≫ lineAffineToBase R = exactSpecMap read := by
  have h : (lineRead read x).comp (MvPolynomial.C : R →+* LineAffineRing R) = read := by
    apply RingHom.ext
    intro t
    exact lineRead_C read x t
  simp only [lineTestChart, lineAffineToBase, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

private theorem lineRead_x_unit (h : x * y = 1) : IsUnit (lineRead read x (lineX R)) := by
  rw [lineRead_x]
  exact isUnit_of_mul_eq_one _ _ h

def lineTestCommonRead (h : x * y = 1) : LineCommonRing R →+* S :=
  IsLocalization.Away.lift (S := LineCommonRing R) (g := lineRead read x)
    (lineX R) (lineRead_x_unit read x y h)

theorem lineTestCommonRead_left (h : x * y = 1) :
    (lineTestCommonRead read x y h).comp (lineCommonRead R) = lineRead read x := by
  apply RingHom.ext
  intro p
  exact IsLocalization.Away.lift_eq (S := LineCommonRing R) (g := lineRead read x)
    (lineX R) (lineRead_x_unit read x y h) p

theorem lineTestCommonRead_inv (h : x * y = 1) :
    lineTestCommonRead read x y h (lineCommonInv R) = y := by
  let q := lineTestCommonRead read x y h
  have hx : q (lineCommonRead R (lineX R)) = x :=
    (DFunLike.congr_fun (lineTestCommonRead_left read x y h) (lineX R)).trans (lineRead_x read x)
  have hq := congrArg q (lineCommon_mul_inv R)
  change q (lineCommonRead R (lineX R) * lineCommonInv R) = q 1 at hq
  rw [map_mul, map_one, hx] at hq
  exact (isUnit_of_mul_eq_one _ _ h).mul_left_cancel (hq.trans h.symm)

theorem lineTestCommonRead_right (h : x * y = 1) :
    (lineTestCommonRead read x y h).comp (lineOtherRead R) = lineRead read y := by
  apply MvPolynomial.ringHom_ext
  · intro t
    change lineTestCommonRead read x y h (lineOtherRead R (MvPolynomial.C t)) = lineRead read y (MvPolynomial.C t)
    rw [lineOtherRead_scalar]
    exact (DFunLike.congr_fun (lineTestCommonRead_left read x y h) (MvPolynomial.C t)).trans
      ((lineRead_C read x t).trans (lineRead_C read y t).symm)
  · intro j
    cases j
    change lineTestCommonRead read x y h (lineOtherRead R (lineX R)) = lineRead read y (lineX R)
    rw [lineOtherRead_x, lineTestCommonRead_inv, lineRead_x]

theorem lineTestChart_agrees_inverse (h : x * y = 1) :
    lineTestChart read x ≫ lineInclude R false = lineTestChart read y ≫ lineInclude R true := by
  let σ := exactSpecMap (lineTestCommonRead read x y h)
  have hf : σ ≫ lineLeft R = lineTestChart read x := by
    change exactSpecMap (lineTestCommonRead read x y h) ≫ exactSpecMap (lineCommonRead R) = exactSpecMap (lineRead read x)
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, lineTestCommonRead_left]
  have hg : σ ≫ lineRight R = lineTestChart read y := by
    change exactSpecMap (lineTestCommonRead read x y h) ≫ exactSpecMap (lineOtherRead R) = exactSpecMap (lineRead read y)
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, lineTestCommonRead_right]
  rw [← hf, ← hg, Category.assoc, Category.assoc, lineOverlap_agrees]

theorem lineTestChart_agrees (a b : Bool)
    (hSame : a = b → x = y) (hDiff : a ≠ b → x * y = 1) :
    lineTestChart read x ≫ lineInclude R a = lineTestChart read y ≫ lineInclude R b := by
  by_cases h : a = b
  · rw [hSame h, h]
  · cases a <;> cases b
    · exact False.elim (h rfl)
    · exact lineTestChart_agrees_inverse read x y (hDiff h)
    · exact (lineTestChart_agrees_inverse read y x ((mul_comm _ _).trans (hDiff h))).symm
    · exact False.elim (h rfl)

#print axioms lineTestChart_toBase
#print axioms lineTestCommonRead_left
#print axioms lineTestCommonRead_right
#print axioms lineTestChart_agrees_inverse
#print axioms lineTestChart_agrees

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
