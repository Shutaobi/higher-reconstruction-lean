import HROriginalKMClosedVNilActualOverlapCoefficients

/-! Surjectivity of the degree-zero Čech boundary onto the two
surviving nil-ideal entries of the actual closed fibre. The shared
middle section is a single polynomial on the actual middle chart,
not two unrelated sections on its axes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilBoundaryChart (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance closedVNilBoundaryPair (j : Fin 4) : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

private def closedVNilMul {A : Type u} [CommRing A] (e x : A) : A := e*x

private theorem closedVNilMul_sq {A : Type u} [CommRing A] (e x : A) (he : e^2=0) :
    IsNilpotent (closedVNilMul e x) := by
  refine ⟨2, ?_⟩
  rw [closedVNilMul, mul_pow, he, zero_mul]

private theorem closedVNilMul_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (e x : A) : f (closedVNilMul e x) = f e * f x :=
  f.map_mul _ _

def closedVNilZeroSection (r : Fin 5) (P : ClosedVPivotPoly K) : ClosedVField K c i hi r :=
  @closedVNilMul (ClosedVField K c i hi r) (closedVNilBoundaryChart K c i hi r)
    (originalClosedVNilGenerator K c i hi r) (closedVActualPolynomialRead K c i hi r P)

theorem closedVNilZeroSection_nil (r : Fin 5) (P : ClosedVPivotPoly K) :
    IsNilpotent (closedVNilZeroSection K c i hi r P) :=
  @closedVNilMul_sq (ClosedVField K c i hi r) (closedVNilBoundaryChart K c i hi r) _ _
    (originalClosedVNilGenerator_square K c i hi r)

theorem closedVNilZeroSection_fst (j : Fin 4) (P : ClosedVPivotPoly K) :
    closedVAdjFst K c i hi j (closedVNilZeroSection K c i hi j.castSucc P) =
      closedVAdjNilFst K c i hi j * closedVAdjPolyFst K c i hi j P :=
  closedVNilMul_map (closedVAdjFst K c i hi j) _ _

theorem closedVNilZeroSection_snd (j : Fin 4) (P : ClosedVPivotPoly K) :
    closedVAdjSnd K c i hi j (closedVNilZeroSection K c i hi j.succ P) =
      closedVAdjNilSnd K c i hi j * closedVAdjPolySnd K c i hi j P :=
  closedVNilMul_map (closedVAdjSnd K c i hi j) _ _

private theorem first_boundary_formula (a : Polynomial K) (M : ClosedVPivotPoly K) :
    closedVAdjSnd K c i hi 1 (closedVNilZeroSection K c i hi 2 M) -
      closedVAdjFst K c i hi 1 (closedVNilZeroSection K c i hi 1 (closedVAxisRestore K false a)) =
    closedVAdjNilFst K c i hi 1 * closedVNilLaurentFirst K c i hi
      (closedVReferenceRead K (closedVAxisRead K true 0 M) - closedVReferenceNegative K a) := by
  let f := closedVNilLaurentFirst K c i hi
  have h₀ := closedVNilZeroSection_snd K c i hi 1 M
  have h₁ := closedVNilZeroSection_fst K c i hi 1 (closedVAxisRestore K false a)
  have hm := closedVAxisMultiply K true (closedVAdjPolySnd K c i hi 1)
    (closedVAdjNilSnd K c i hi 1) (closedVAdjNilSnd_one_kills_q K c i hi) M
  change (closedVAdjSnd K c i hi 1 (closedVNilZeroSection K c i hi (Fin.succ 1) M)) -
    (closedVAdjFst K c i hi 1 (closedVNilZeroSection K c i hi (Fin.castSucc 1) (closedVAxisRestore K false a))) = _
  rw [h₀, h₁, hm, ← closedVNilLaurentFirst_snd, ← closedVNilLaurentFirst_fst,
    ← closedVAdjNil_first, f.map_sub, mul_sub]

private theorem second_snd_generator :
    closedVAdjNilSnd K c i hi 2 = closedVAdjNilFst K c i hi 2 *
      closedVNilLaurentSecond K c i hi (closedVReferenceInv K) := by
  let q := closedVAdjPolyFst K c i hi 2 (closedVq K)
  let ρ := closedVNilLaurentSecond K c i hi (closedVReferenceInv K)
  let z := closedVAdjNilSnd K c i hi 2
  have h : q*ρ = 1 := closedVNilLaurentSecond_invDen K c i hi
  change z = closedVAdjNilFst K c i hi 2 * ρ
  calc
    z = (z*q)*ρ := by rw [mul_assoc z, h, mul_one]
    _ = _ := congrArg (fun x : OriginalClosedAdjacentPairRing K c i hi 2 => x*ρ)
      (closedVAdjNil_second K c i hi)

private theorem second_boundary_formula (a : Polynomial K) (M : ClosedVPivotPoly K) :
    closedVAdjSnd K c i hi 2 (closedVNilZeroSection K c i hi 3 (closedVAxisRestore K true a)) -
      closedVAdjFst K c i hi 2 (closedVNilZeroSection K c i hi 2 M) =
    closedVAdjNilFst K c i hi 2 * closedVNilLaurentSecond K c i hi
      (closedVReferenceInv K * closedVReferenceNegative K a - closedVReferenceRead K (closedVAxisRead K false 0 M)) := by
  let f := closedVNilLaurentSecond K c i hi
  have h₀ := closedVNilZeroSection_snd K c i hi 2 (closedVAxisRestore K true a)
  have h₁ := closedVNilZeroSection_fst K c i hi 2 M
  have hm := closedVAxisMultiply K false (closedVAdjPolyFst K c i hi 2)
    (closedVAdjNilFst K c i hi 2) (closedVAdjNilFst_two_kills_p K c i hi) M
  change (closedVAdjSnd K c i hi 2 (closedVNilZeroSection K c i hi (Fin.succ 2) (closedVAxisRestore K true a))) -
    (closedVAdjFst K c i hi 2 (closedVNilZeroSection K c i hi (Fin.castSucc 2) M)) = _
  rw [h₀, h₁, hm, ← closedVNilLaurentSecond_snd, ← closedVNilLaurentSecond_fst,
    second_snd_generator, f.map_sub, f.map_mul, mul_sub, mul_assoc]

theorem closedVNilActualCechDifference_surjective
    (a : OriginalClosedAdjacentPairRing K c i hi 1) (ha : a ∈ Ideal.span {closedVAdjNilFst K c i hi 1})
    (b : OriginalClosedAdjacentPairRing K c i hi 2) (hb : b ∈ Ideal.span {closedVAdjNilFst K c i hi 2}) :
    ∃ L M R : ClosedVPivotPoly K,
      closedVAdjSnd K c i hi 1 (closedVNilZeroSection K c i hi 2 M) -
        closedVAdjFst K c i hi 1 (closedVNilZeroSection K c i hi 1 L) = a ∧
      closedVAdjSnd K c i hi 2 (closedVNilZeroSection K c i hi 3 R) -
        closedVAdjFst K c i hi 2 (closedVNilZeroSection K c i hi 2 M) = b := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨α,hα⟩ := closedVNilActualFirstOverlapCoefficient K c i hi z
  obtain ⟨β,hβ⟩ := closedVNilActualSecondOverlapCoefficient K c i hi w
  obtain ⟨l,A,B,r,h₀,hL,hR⟩ := closedNilLaurentPolynomial_product_surjective K α β
  obtain ⟨M,hA,hB⟩ := closedVNode_polynomial_pair_lift K A B h₀
  refine ⟨closedVAxisRestore K false l,M,closedVAxisRestore K true r,?_⟩
  constructor
  · rw [first_boundary_formula, hA, hL, ← hα, hz]
  · rw [second_boundary_formula, hB, hR, ← hβ, hw]

#print axioms closedVNilZeroSection_nil
#print axioms closedVNilActualCechDifference_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
