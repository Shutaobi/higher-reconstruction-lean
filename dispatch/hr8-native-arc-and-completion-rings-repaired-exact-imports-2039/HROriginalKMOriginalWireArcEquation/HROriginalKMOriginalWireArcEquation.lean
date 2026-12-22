import HROriginalKMWireBase
import HROriginalKMFiveRootPolynomial
import HigherReconstruction.D5GeoMarked

/-!
The original first-wire hypersurface at the exact marked D5 arc is
the manuscript's affine contraction target equation, with the
specified sign/coordinate change. The same five roots are used.
No tensor or native affine base-change comparison is an input.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcEquation

open GenericDoubleRoot Weyl Singular HROriginalKMFiveRootPolynomial
open scoped BigOperators
universe u
variable {K : Type u} [Field K]


def wireArcMarks (c : K) (j : Fin 5) : Poly K := MvPolynomial.C (diskArc c j)

def wireArcCoeff (c : K) : KMOverlap.UniversalSixth.HROriginalWireBase.Coeff K →+* Poly K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp PowerSeries.C) (fun
    | none => - MvPolynomial.X Coord.y
    | some j => wireArcMarks c j)

theorem wireArcCoeff_z (c : K) :
    wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.z K) = - MvPolynomial.X Coord.y := MvPolynomial.eval₂Hom_X' _ _ _

theorem wireArcCoeff_root (c : K) (j : Fin 5) :
    wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.root K j) = wireArcMarks c j := MvPolynomial.eval₂Hom_X' _ _ _

theorem wireArcCoeff_sigma (c : K) (n : ℕ) :
    wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.sigma K n) = sigmaFive (wireArcMarks c) n := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.sigma, sigmaFive, map_sum, map_prod, wireArcCoeff_root]

def wireArcI (i : K) : Poly K := MvPolynomial.C (PowerSeries.C i)

def wireArcRaw (c i : K) : KMOverlap.UniversalSixth.HROriginalWireBase.Raw K →+* Poly K :=
  MvPolynomial.eval₂Hom (wireArcCoeff c) (fun
    | false => wireArcI i * MvPolynomial.X Coord.x
    | true => - MvPolynomial.X Coord.z)

theorem wireArcRaw_X (c i : K) :
    wireArcRaw c i (KMOverlap.UniversalSixth.HROriginalWireBase.x K) = wireArcI i * MvPolynomial.X Coord.x :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem wireArcRaw_Y (c i : K) :
    wireArcRaw c i (KMOverlap.UniversalSixth.HROriginalWireBase.y K) = - MvPolynomial.X Coord.z :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem wireArcRaw_C (c i : K) (a : KMOverlap.UniversalSixth.HROriginalWireBase.Coeff K) :
    wireArcRaw c i (MvPolynomial.C a) = wireArcCoeff c a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem wireArcCoeff_p (c : K) :
    wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.p K) =
      (MvPolynomial.X Coord.y : Poly K) ^ 2 +
        sigmaFive (wireArcMarks c) 2 * MvPolynomial.X Coord.y + sigmaFive (wireArcMarks c) 4 := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.p, map_add, map_sub, map_pow, map_mul, wireArcCoeff_z, wireArcCoeff_sigma]
  ring

private theorem wireArcCoeff_s (c : K) :
    wireArcCoeff c (KMOverlap.UniversalSixth.HROriginalWireBase.s K) =
      -(sigmaFive (wireArcMarks c) 1 * MvPolynomial.X Coord.y + sigmaFive (wireArcMarks c) 3) := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.s, map_sub, map_mul, wireArcCoeff_z, wireArcCoeff_sigma]
  ring

private theorem wireArcI_squared {i : K} (hi : i ^ 2 = -1) :
    wireArcI i ^ 2 = (-1 : Poly K) := by
  let f : K →+* Poly K := MvPolynomial.C.comp PowerSeries.C
  change f i ^ 2 = -1
  rw [← map_pow, hi, map_neg, map_one]

theorem wireArcRaw_equation (c i : K) (hi : i ^ 2 = -1) :
    wireArcRaw c i (KMOverlap.UniversalSixth.HROriginalWireBase.equation K) = - (relation c) := by
  let x : Poly K := MvPolynomial.X Coord.x
  let y : Poly K := MvPolynomial.X Coord.y
  let z : Poly K := MvPolynomial.X Coord.z
  let b := wireArcMarks c
  let p := y ^ 2 + sigmaFive b 2 * y + sigmaFive b 4
  let q := sigmaFive b 1 * y + sigmaFive b 3
  let e := sigmaFive b 5
  have hy : y ≠ 0 := MvPolynomial.X_ne_zero Coord.y
  have hsx : (wireArcI i * x) ^ 2 = -x ^ 2 := by
    rw [mul_pow, wireArcI_squared hi]
    ring
  have hg : (familyG b).eval y = p ^ 2 - y * q ^ 2 - 2 * e * q :=
    exactFiveRoot_divided b y hy
  have hRelation : relation c = x ^ 2 + y * z ^ 2 + 2 * e * z + (p ^ 2 - y * q ^ 2 - 2 * e * q) := by
    change familyH b x y z = _
    unfold familyH
    rw [hg, ← sigmaFive_product]
  rw [hRelation]
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.equation, map_add, map_sub, map_mul, wireArcRaw_X, wireArcRaw_Y, wireArcRaw_C,
    wireArcCoeff_p, wireArcCoeff_s, wireArcCoeff_z, wireArcCoeff_sigma, map_ofNat]
  change (wireArcI i * x - p) * (wireArcI i * x + p) +
      (-z - -q) * ((-y) * (-z + -q) + 2 * e) = _
  calc
    _ = (wireArcI i * x) ^ 2 - p ^ 2 + (-z - -q) * ((-y) * (-z + -q) + 2 * e) := by ring
    _ = _ := by rw [hsx]; ring

noncomputable def wireToAffineArc (c i : K) (hi : i ^ 2 = -1) : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* Surface c :=
  Ideal.Quotient.lift (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)
    ((Ideal.Quotient.mk (equation c)).comp (wireArcRaw c i)) (by
      have h : KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K ≤ RingHom.ker
          ((Ideal.Quotient.mk (equation c)).comp (wireArcRaw c i)) := by
        apply Ideal.span_le.mpr
        intro a ha
        have he : a = KMOverlap.UniversalSixth.HROriginalWireBase.equation K := Set.mem_singleton_iff.mp ha
        rw [he]
        apply RingHom.mem_ker.mpr
        rw [RingHom.comp_apply, wireArcRaw_equation c i hi, map_neg]
        have hzero : Ideal.Quotient.mk (equation c) (relation c) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hzero, neg_zero]
      exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem wireToAffineArc_mk (c i : K) (hi : i ^ 2 = -1) (a : KMOverlap.UniversalSixth.HROriginalWireBase.Raw K) :
    wireToAffineArc c i hi (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) a) =
      Ideal.Quotient.mk (equation c) (wireArcRaw c i a) := by
  simp only [wireToAffineArc, Ideal.Quotient.lift_mk, RingHom.comp_apply]

#print axioms wireArcCoeff_sigma
#print axioms wireArcRaw_equation
#print axioms wireToAffineArc_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcEquation
