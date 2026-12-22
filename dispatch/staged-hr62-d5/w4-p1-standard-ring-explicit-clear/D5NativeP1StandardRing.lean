import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
The actual homogeneous-coordinate chart of Proj R[u,v] for either literal
denominator: the degree-zero homogeneous localization is R[t], and t is
the other named coordinate divided by the denominator. This is used over
the original K–M v=1 affine ring. It is not a replacement presentation of
the full resolution, and requires the pinned homogeneous-localization API.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal.P1Coordinates
open scoped BigOperators
universe u
variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev P1Poly := MvPolynomial Bool R
abbrev P1Grade := MvPolynomial.homogeneousSubmodule Bool R
abbrev AffineLinePoly := MvPolynomial Unit R

def den (b : Bool) : P1Poly R := MvPolynomial.X b
abbrev FullAway (b : Bool) := Localization.Away (den R b)
abbrev DegreeZeroAway (b : Bool) := HomogeneousLocalization.Away (P1Grade R) (den R b)

private theorem den_degree (b : Bool) : den R b ∈ P1Grade R 1 :=
  MvPolynomial.isHomogeneous_X R b

def ratio (b : Bool) : DegreeZeroAway R b :=
  HomogeneousLocalization.Away.mk (P1Grade R) (den_degree R b) 1 (den R (!b))
    (den_degree R (!b))

private def coeffAtDegreeZero : R →+* P1Grade R 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C Bool a⟩
  map_zero' := Subtype.ext (map_zero (MvPolynomial.C : R →+* P1Poly R))
  map_one' := Subtype.ext (map_one (MvPolynomial.C : R →+* P1Poly R))
  map_add' x y := Subtype.ext (map_add (MvPolynomial.C : R →+* P1Poly R) x y)
  map_mul' x y := Subtype.ext (map_mul (MvPolynomial.C : R →+* P1Poly R) x y)

def chartConst (b : Bool) : R →+* DegreeZeroAway R b :=
  (HomogeneousLocalization.fromZeroRingHom (P1Grade R) (Submonoid.powers (den R b))).comp
    (coeffAtDegreeZero R)

private def fullChart (b : Bool) : DegreeZeroAway R b →+* FullAway R b := algebraMap _ _

private def polyBase (b : Bool) : P1Poly R →+* FullAway R b := algebraMap _ _

private theorem fullChart_const (b : Bool) (a : R) :
    fullChart R b (chartConst R b a) = polyBase R b (MvPolynomial.C a) := rfl

private theorem fullChart_clear (b : Bool) (n : ℕ) (f : P1Poly R)
    (hf : f ∈ P1Grade R (n • (1 : ℕ))) :
    polyBase R b (den R b) ^ n *
      fullChart R b (HomogeneousLocalization.Away.mk (P1Grade R) (den_degree R b) n f hf) =
        polyBase R b f := by
  rw [← (polyBase R b).map_pow]
  change algebraMap _ _ (den R b ^ n) * (HomogeneousLocalization.Away.mk (P1Grade R)
    (den_degree R b) n f hf).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]

private theorem fullChart_ratio_mul (b : Bool) :
    polyBase R b (den R b) * fullChart R b (ratio R b) = polyBase R b (den R (!b)) := by
  simpa only [pow_one, ratio] using
    fullChart_clear R b 1 (den R (!b)) (den_degree R (!b))

def dehomPolynomial (b : Bool) : P1Poly R →+* AffineLinePoly R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = b then 1 else MvPolynomial.X ())

private theorem dehomPolynomial_C (b : Bool) (a : R) :
    dehomPolynomial R b (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [dehomPolynomial, MvPolynomial.eval₂Hom_C]
private theorem dehomPolynomial_X (b i : Bool) :
    dehomPolynomial R b (MvPolynomial.X i) =
      (if i = b then 1 else MvPolynomial.X ()) := by
  simp only [dehomPolynomial, MvPolynomial.eval₂Hom_X']

private theorem dehomPolynomial_den (b : Bool) :
    dehomPolynomial R b (den R b) = 1 := by
  change dehomPolynomial R b (MvPolynomial.X b) = 1
  rw [dehomPolynomial_X, if_pos rfl]

private theorem dehomPolynomial_denUnit (b : Bool) :
    IsUnit (dehomPolynomial R b (den R b)) := by
  rw [dehomPolynomial_den]
  exact isUnit_one

private def fullDehom (b : Bool) : FullAway R b →+* AffineLinePoly R :=
  IsLocalization.Away.lift (S := FullAway R b) (g := dehomPolynomial R b)
    (den R b) (dehomPolynomial_denUnit R b)

private theorem fullDehom_base (b : Bool) (f : P1Poly R) :
    fullDehom R b (polyBase R b f) = dehomPolynomial R b f :=
  IsLocalization.Away.lift_eq (S := FullAway R b) (g := dehomPolynomial R b)
    (den R b) (dehomPolynomial_denUnit R b) f

def degreeZeroToAffineLine (b : Bool) : DegreeZeroAway R b →+* AffineLinePoly R :=
  (fullDehom R b).comp (fullChart R b)

def affineLineToDegreeZero (b : Bool) : AffineLinePoly R →+* DegreeZeroAway R b :=
  MvPolynomial.eval₂Hom (chartConst R b) (fun _ => ratio R b)

private theorem degreeZeroToAffineLine_mk (b : Bool) (n : ℕ) (f : P1Poly R)
    (hf : f ∈ P1Grade R (n • (1 : ℕ))) :
    degreeZeroToAffineLine R b
      (HomogeneousLocalization.Away.mk (P1Grade R) (den_degree R b) n f hf) =
      dehomPolynomial R b f := by
  have h := congrArg (fullDehom R b) (fullChart_clear R b n f hf)
  rw [(fullDehom R b).map_mul, (fullDehom R b).map_pow, fullDehom_base,
    fullDehom_base, dehomPolynomial_den, one_pow, one_mul] at h
  exact h

theorem degreeZeroToAffineLine_const (b : Bool) (a : R) :
    degreeZeroToAffineLine R b (chartConst R b a) = MvPolynomial.C a := by
  change fullDehom R b (fullChart R b (chartConst R b a)) = _
  rw [fullChart_const, fullDehom_base, dehomPolynomial_C]

theorem degreeZeroToAffineLine_ratio (b : Bool) :
    degreeZeroToAffineLine R b (ratio R b) = MvPolynomial.X () := by
  rw [ratio, degreeZeroToAffineLine_mk]
  change dehomPolynomial R b (MvPolynomial.X (!b)) = _
  rw [dehomPolynomial_X]
  cases b <;> rfl

private theorem affineLineToDegreeZero_C (b : Bool) (a : R) :
    affineLineToDegreeZero R b (MvPolynomial.C a) = chartConst R b a := by
  simp only [affineLineToDegreeZero, MvPolynomial.eval₂Hom_C]
private theorem affineLineToDegreeZero_X (b : Bool) (j : Unit) :
    affineLineToDegreeZero R b (MvPolynomial.X j) = ratio R b := by
  simp only [affineLineToDegreeZero, MvPolynomial.eval₂Hom_X']

private theorem affineLine_inverse (b : Bool) :
    (degreeZeroToAffineLine R b).comp (affineLineToDegreeZero R b) =
      RingHom.id (AffineLinePoly R) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change degreeZeroToAffineLine R b (affineLineToDegreeZero R b (MvPolynomial.C a)) =
      MvPolynomial.C a
    rw [affineLineToDegreeZero_C, degreeZeroToAffineLine_const]
  · intro j
    cases j
    change degreeZeroToAffineLine R b (affineLineToDegreeZero R b (MvPolynomial.X ())) =
      MvPolynomial.X ()
    rw [affineLineToDegreeZero_X, degreeZeroToAffineLine_ratio]

private def scaledValue (b : Bool) (i : Bool) : FullAway R b :=
  if i = b then 1 else fullChart R b (ratio R b)

private theorem scaledValue_clear (b i : Bool) :
    polyBase R b (den R b) * scaledValue R b i = polyBase R b (MvPolynomial.X i) := by
  by_cases h : i = b
  · subst i
    change polyBase R b (den R b) * scaledValue R b b = polyBase R b (den R b)
    rw [scaledValue, if_pos rfl, mul_one]
  · have ei : i = !b := by cases b <;> cases i <;> simp_all
    rw [scaledValue, if_neg h, ei]
    exact fullChart_ratio_mul R b

private theorem liftedDehom_eq (b : Bool) :
    (fullChart R b).comp ((affineLineToDegreeZero R b).comp (dehomPolynomial R b)) =
      MvPolynomial.eval₂Hom ((polyBase R b).comp MvPolynomial.C) (scaledValue R b) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change fullChart R b (affineLineToDegreeZero R b (dehomPolynomial R b (MvPolynomial.C a))) =
      polyBase R b (MvPolynomial.C a)
    rw [dehomPolynomial_C, affineLineToDegreeZero_C, fullChart_const]
  · intro i
    change fullChart R b (affineLineToDegreeZero R b (dehomPolynomial R b (MvPolynomial.X i))) = _
    rw [dehomPolynomial_X, MvPolynomial.eval₂Hom_X']
    by_cases h : i = b
    · rw [if_pos h, scaledValue, if_pos h, map_one, map_one]
    · rw [if_neg h, scaledValue, if_neg h, affineLineToDegreeZero_X]

private theorem homogeneous_eval_scaling {S : Type u} [CommRing S] (c : R →+* S)
    (z : Bool → S) (d : S) (f : P1Poly R) (n : ℕ) (hf : f.IsHomogeneous n) :
    MvPolynomial.eval₂ c (fun i => d * z i) f = d ^ n * MvPolynomial.eval₂ c z f := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a.degree = n := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp ha) (hf.coeff_eq_zero hne)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change c (MvPolynomial.coeff a f) * (d ^ a.degree * ∏ i ∈ a.support, z i ^ a i) =
    d ^ n * (c (MvPolynomial.coeff a f) * ∏ i ∈ a.support, z i ^ a i)
  rw [he]
  ac_rfl

private theorem eval_cleared (b : Bool) (n : ℕ) (f : P1Poly R)
    (hf : f ∈ P1Grade R (n • (1 : ℕ))) :
    polyBase R b (den R b) ^ n *
        fullChart R b (affineLineToDegreeZero R b (dehomPolynomial R b f)) =
      polyBase R b f := by
  have hf' : f.IsHomogeneous n := by
    simpa only [MvPolynomial.mem_homogeneousSubmodule, nsmul_eq_mul, mul_one] using hf
  have h := congrArg (fun φ : P1Poly R →+* FullAway R b => φ f) (liftedDehom_eq R b)
  change fullChart R b (affineLineToDegreeZero R b (dehomPolynomial R b f)) =
    MvPolynomial.eval₂ ((polyBase R b).comp MvPolynomial.C) (scaledValue R b) f at h
  rw [h, ← homogeneous_eval_scaling R _ _ _ _ _ hf']
  have hg : (fun i => polyBase R b (den R b) * scaledValue R b i) =
      fun i => polyBase R b (MvPolynomial.X i) := funext (scaledValue_clear R b)
  rw [hg]
  have he : MvPolynomial.eval₂Hom ((polyBase R b).comp MvPolynomial.C)
      (fun i => polyBase R b (MvPolynomial.X i)) = polyBase R b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
  exact congrArg (fun φ : P1Poly R →+* FullAway R b => φ f) he

private theorem degreeZero_inverse (b : Bool) :
    (affineLineToDegreeZero R b).comp (degreeZeroToAffineLine R b) =
      RingHom.id (DegreeZeroAway R b) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (P1Grade R)
    (den_degree R b) a
  change affineLineToDegreeZero R b (degreeZeroToAffineLine R b
    (HomogeneousLocalization.Away.mk (P1Grade R) (den_degree R b) n f hf)) = _
  rw [degreeZeroToAffineLine_mk]
  apply HomogeneousLocalization.val_injective
  have hu : IsUnit (polyBase R b (den R b) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := FullAway R b) (den R b)).pow n
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv'.mp hu
  have hc := (eval_cleared R b n f hf).trans (fullChart_clear R b n f hf).symm
  have h := congrArg (fun x : FullAway R b => z * x) hc
  simpa only [← mul_assoc, hz, one_mul] using h

/-- The canonical degree-zero standard chart, with a specified homogeneous denominator. -/
def standardP1ChartRing (b : Bool) : DegreeZeroAway R b ≃+* AffineLinePoly R :=
  RingEquiv.ofRingHom (degreeZeroToAffineLine R b) (affineLineToDegreeZero R b)
    (affineLine_inverse R b) (degreeZero_inverse R b)

theorem standardP1ChartRing_ratio (b : Bool) :
    standardP1ChartRing R b (ratio R b) = MvPolynomial.X () :=
  degreeZeroToAffineLine_ratio R b

theorem standardP1ChartRing_const (b : Bool) (a : R) :
    standardP1ChartRing R b (chartConst R b a) = MvPolynomial.C a :=
  degreeZeroToAffineLine_const R b a

#print axioms standardP1ChartRing
#print axioms standardP1ChartRing_ratio
#print axioms standardP1ChartRing_const

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal.P1Coordinates
end
