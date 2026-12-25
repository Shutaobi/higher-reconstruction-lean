import HROriginalKMOriginalWireArcEquation
import HigherReconstruction.PaperJoins.Sec081KMSignedProjectionFiveLiteralWireFunctions81

/-! The signed scalar normalization of the literal printed hypersurface.
The actual KM wire formula uses unsquared elementary symmetric sums in
its factorized AC+BD presentation. We therefore first read that very
equation by the already established exact five-root identity, then
compute the transformation on the genuine familyF/familyG/familyH.
No isomorphism between different-chamber resolutions is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
open Weyl
open KMOverlap.UniversalSixth.HROriginalWireBase
open scoped BigOperators
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R]

def actualD5SignedScaleRoots81 (b : Fin 5 → R) (s : R)
    (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) : Fin 5 → R :=
  fun i => s*(e i:R)*b (f i)

def actualD5SignProduct81 (e : Fin 5 → ℤ) : R :=
  ∏ i : Fin 5,(e i:R)

private theorem actualD5SignSquared81 (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (i : Fin 5) : (e i:R)^2=1 := by
  rcases hs i with h|h <;> simp [h]

theorem actualD5SignProductSquared81 (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) : (actualD5SignProduct81 (R:=R) e)^2=1 := by
  unfold actualD5SignProduct81
  rw [Fin.prod_univ_five]
  simp only [mul_pow,actualD5SignSquared81 e hs,mul_one]

/-- The published product of the five marked roots, in exactly the
same finite Cartan family, transforms by the common scalar and one sign. -/
theorem actualD5OrbitProductOfSignedScaling81
    (b : Fin 5 → R) (s : R) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) :
    orbitProduct (actualD5SignedScaleRoots81 b s f e) =
      s^5 * actualD5SignProduct81 (R:=R) e * orbitProduct b := by
  unfold orbitProduct actualD5SignProduct81 actualD5SignedScaleRoots81
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Fintype.prod_equiv f (fun i => b (f i)) b (fun _ => rfl)]
  rw [Fin.prod_univ_five]
  ring

theorem actualD5FamilyFOfSignedScaling81
    (b : Fin 5 → R) (s : R) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (y : R) :
    (familyF (actualD5SignedScaleRoots81 b s f e)).eval (s^2*y) =
      s^10 * (familyF b).eval y := by
  unfold familyF
  rw [Polynomial.eval_prod,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  calc
    _ = ∏ i : Fin 5,s^2*(y-b (f i)^2) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [actualD5SignedScaleRoots81,mul_pow,mul_pow,actualD5SignSquared81 e hs,mul_one]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib,
        Fintype.prod_equiv f (fun i => y-b (f i)^2) (fun i => y-b i^2) (fun _ => rfl)]
      rw [Fin.prod_univ_five]
      ring

/-- Read the numerator identity from the exact familyG division; the
nonzero y hypothesis will be applied to the genuine polynomial
coordinate of the raw family, not to exclude its singular fibres. -/
theorem actualD5FamilyGOfSignedScaling81 [IsDomain R]
    (b : Fin 5 → R) (s : R) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (hn : s≠0) (y : R) (hy : y≠0) :
    (familyG (actualD5SignedScaleRoots81 b s f e)).eval (s^2*y) =
      s^8 * (familyG b).eval y := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hn) hy)
  have h0 := actualD5FamilyFOfSignedScaling81 b s f e hs (0:R)
  simp only [mul_zero] at h0
  calc
    _ = (familyF (actualD5SignedScaleRoots81 b s f e)).eval (s^2*y) -
          (familyF (actualD5SignedScaleRoots81 b s f e)).eval 0 := by rw [family_eval]
    _ = s^10*((familyF b).eval y-(familyF b).eval 0) := by
      rw [actualD5FamilyFOfSignedScaling81 b s f e hs y,h0]
      ring
    _ = _ := by
      rw [← family_eval]
      ring

theorem actualD5FamilyHOfSignedScaling81 [IsDomain R]
    (b : Fin 5 → R) (s : R) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (hn : s≠0) (x y z : R) (hy : y≠0) :
    familyH (actualD5SignedScaleRoots81 b s f e)
      (s^4*x) (s^2*y) (actualD5SignProduct81 (R:=R) e*s^3*z) =
      s^8*familyH b x y z := by
  have hh : (actualD5SignProduct81 (R:=R) e*s^3*z)^2=s^6*z^2 := by
    rw [mul_pow,mul_pow,actualD5SignProductSquared81 e hs,one_mul]
    ring
  have hp : (s^5*actualD5SignProduct81 (R:=R) e*orbitProduct b)*
      (actualD5SignProduct81 (R:=R) e*s^3*z) = s^8*orbitProduct b*z := by
    calc
      _ = (actualD5SignProduct81 (R:=R) e)^2*(s^8*orbitProduct b*z) := by ring
      _ = _ := by rw [actualD5SignProductSquared81 e hs,one_mul]
  unfold familyH
  rw [actualD5FamilyGOfSignedScaling81 b s f e hs hn y hy,
    actualD5OrbitProductOfSignedScaling81 b s f e,hh]
  calc
    _ = (s^4*x)^2+(s^2*y)*(s^6*z^2)+
      2*((s^5*actualD5SignProduct81 (R:=R) e*orbitProduct b)*
        (actualD5SignProduct81 (R:=R) e*s^3*z))+s^8*(familyG b).eval y := by ring
    _ = _ := by rw [hp]; ring

section Wire
variable (K : Type v) [Field K] [Algebra K R]

def actualD5LiteralWireCoeffRead81 (b : Fin 5 → R) (y : R) : Coeff K →+* R :=
  MvPolynomial.eval₂Hom (algebraMap K R) (fun
    | none => -y
    | some j => b j)

def actualD5LiteralWireRead81 (b : Fin 5 → R) (x y z ι : R) : Raw K →+* R :=
  MvPolynomial.eval₂Hom (actualD5LiteralWireCoeffRead81 K b y) (fun
    | false => ι*x
    | true => -z)

private theorem actualD5LiteralWireSigmaRead81 (b : Fin 5 → R) (y : R) (n : ℕ) :
    actualD5LiteralWireCoeffRead81 K b y (sigma K n) = sigmaFive b n := by
  have hr (j : Fin 5) : actualD5LiteralWireCoeffRead81 K b y (root K j)=b j :=
    MvPolynomial.eval₂Hom_X' _ _ _
  simp only [sigma,sigmaFive,map_sum,map_prod,hr]

private theorem actualD5LiteralWirePRead81 (b : Fin 5 → R) (y : R) :
    actualD5LiteralWireCoeffRead81 K b y (p K) =
      y^2+sigmaFive b 2*y+sigmaFive b 4 := by
  simp only [p,map_add,map_sub,map_mul,map_pow,actualD5LiteralWireSigmaRead81]
  have hy : actualD5LiteralWireCoeffRead81 K b y
      (KMOverlap.UniversalSixth.HROriginalWireBase.z K)=-y :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [hy]
  ring
private theorem actualD5LiteralWireSRead81 (b : Fin 5 → R) (y : R) :
    actualD5LiteralWireCoeffRead81 K b y (KMOverlap.UniversalSixth.HROriginalWireBase.s K) =
      -(sigmaFive b 1*y+sigmaFive b 3) := by
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.s,map_sub,map_mul,actualD5LiteralWireSigmaRead81]
  have hy : actualD5LiteralWireCoeffRead81 K b y
      (KMOverlap.UniversalSixth.HROriginalWireBase.z K)=-y :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [hy]
  ring

/-- On the exact Raw K equation AC+BD, read the literal normalized signs
already used by wireArcRaw. The universal version, not just the special
arc, justifies the signed Cartan reparametrization. -/
theorem actualD5LiteralWireFamilyRead81 [IsDomain R] (b : Fin 5 → R) (X Y Z ι : R)
    (hi : ι^2=-1) (hy : Y≠0) :
    actualD5LiteralWireRead81 K b X Y Z ι (KMOverlap.UniversalSixth.HROriginalWireBase.equation K) = -familyH b X Y Z := by
  have hx : actualD5LiteralWireRead81 K b X Y Z ι
      (KMOverlap.UniversalSixth.HROriginalWireBase.x K)=ι*X :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hy' : actualD5LiteralWireRead81 K b X Y Z ι
      (KMOverlap.UniversalSixth.HROriginalWireBase.y K)= -Z :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hc (a : Coeff K) : actualD5LiteralWireRead81 K b X Y Z ι (MvPolynomial.C a) =
      actualD5LiteralWireCoeffRead81 K b Y a :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hz : actualD5LiteralWireCoeffRead81 K b Y
      (KMOverlap.UniversalSixth.HROriginalWireBase.z K)=-Y :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hu : (ι*X)^2 = -X^2 := by rw [mul_pow,hi]; ring
  unfold familyH
  rw [exactFiveRoot_divided b Y hy,← sigmaFive_product]
  simp only [KMOverlap.UniversalSixth.HROriginalWireBase.equation,map_add,map_sub,map_mul,hx,hy',hc,
    actualD5LiteralWirePRead81,actualD5LiteralWireSRead81,
    actualD5LiteralWireSigmaRead81,hz,map_ofNat]
  let P := Y^2+sigmaFive b 2*Y+sigmaFive b 4
  let Q := sigmaFive b 1*Y+sigmaFive b 3
  let E := sigmaFive b 5
  change (ι*X-P)*(ι*X+P)+(-Z- -Q)*((-Y)*(-Z+ -Q)+2*E)=_
  calc
    _ = (ι*X)^2-P^2+(-Z- -Q)*((-Y)*(-Z+ -Q)+2*E) := by ring
    _ = _ := by rw [hu]; ring

theorem actualD5LiteralWireEquationSignedMarking81 [IsDomain R]
    (b : Fin 5 → R) (s : R) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (hn : s≠0) (X Y Z ι : R)
    (hi : ι^2=-1) (hy : Y≠0) :
    actualD5LiteralWireRead81 K (actualD5SignedScaleRoots81 b s f e)
      (s^4*X) (s^2*Y) (actualD5SignProduct81 (R:=R) e*s^3*Z) ι (KMOverlap.UniversalSixth.HROriginalWireBase.equation K) =
      s^8 * actualD5LiteralWireRead81 K b X Y Z ι (KMOverlap.UniversalSixth.HROriginalWireBase.equation K) := by
  rw [actualD5LiteralWireFamilyRead81 K _ _ _ _ ι hi (mul_ne_zero (pow_ne_zero _ hn) hy),
    actualD5LiteralWireFamilyRead81 K b X Y Z ι hi hy,
    actualD5FamilyHOfSignedScaling81 b s f e hs hn X Y Z hy]
  ring

#print axioms actualD5LiteralWireFamilyRead81
#print axioms actualD5LiteralWireEquationSignedMarking81
end Wire

#print axioms actualD5SignProductSquared81
#print axioms actualD5OrbitProductOfSignedScaling81
#print axioms actualD5FamilyFOfSignedScaling81
#print axioms actualD5FamilyGOfSignedScaling81
#print axioms actualD5FamilyHOfSignedScaling81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
end
