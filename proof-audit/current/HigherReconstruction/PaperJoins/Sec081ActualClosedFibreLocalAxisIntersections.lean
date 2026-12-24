import HROriginalKMClosedVBranchRingSurjections
import HROriginalKMClosedFirstRatioTorusNormalize
import HROriginalKMClosedFirstRatioTorusChartMap
import HigherReconstruction.PaperJoins.Sec081ActualMarkedAffineLinePointUnique

/-! Exact intersections of the original closed-fibre axis charts.
Opposite axes meet only at their literal scalar test points;
parallel distinct axes are disjoint; an axis at zero does not
meet the actual first-ratio torus. All maps are the original
polynomial reads into the same published closed fibre. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme HROriginalKMClosedSixthMixedLaurent HROriginalKMClosedVPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedIntersectionRing81 (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

abbrev ActualAxisKills81 (r : Fin 5) (b : Bool) (a : K) : Prop :=
  closedVAxisRead K b a (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0

def actualAxisChartRead81 (r : Fin 5) (b : Bool) (a : K) (h : ActualAxisKills81 K r b a) :
    ClosedVField K c i hi r →+* LineAffineRing K :=
  (closedOrdinaryPolynomialToLine K).comp
    (closedVActualBranchRead K c i hi r (closedVAxisRead K b a) h)

theorem actualAxisChartRead_selected81 (r : Fin 5) (b : Bool) (a : K) (h : ActualAxisKills81 K r b a) :
    actualAxisChartRead81 K c i hi r b a h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b)) = MvPolynomial.C a := by
  change closedOrdinaryPolynomialToLine K (closedVActualBranchRead K c i hi r (closedVAxisRead K b a) h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b))) = _
  rw [closedVActualBranchRead_poly,closedVAxisRead_selected,closedOrdinaryPolynomialToLine_C]

theorem actualAxisChartRead_other81 (r : Fin 5) (b : Bool) (a : K) (h : ActualAxisKills81 K r b a) :
    actualAxisChartRead81 K c i hi r b a h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b))) = lineX K := by
  change closedOrdinaryPolynomialToLine K (closedVActualBranchRead K c i hi r (closedVAxisRead K b a) h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b)))) = _
  rw [closedVActualBranchRead_poly,closedVAxisRead_other,closedOrdinaryPolynomialToLine_X]

theorem actualAxisChartRead_C81 (r : Fin 5) (b : Bool) (a : K) (h : ActualAxisKills81 K r b a) (z : K) :
    actualAxisChartRead81 K c i hi r b a h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.C z)) = MvPolynomial.C z := by
  change closedOrdinaryPolynomialToLine K (closedVActualBranchRead K c i hi r (closedVAxisRead K b a) h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.C z))) = _
  rw [closedVActualBranchRead_poly,closedVAxisRead_C,closedOrdinaryPolynomialToLine_C]

private theorem actualAxisSelectedMinus81 (r : Fin 5) (b : Bool) (a d : K) (h : ActualAxisKills81 K r b a) :
    actualAxisChartRead81 K c i hi r b a h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C d)) =
        MvPolynomial.C (a-d) := by
  rw [map_sub,map_sub,actualAxisChartRead_selected81,actualAxisChartRead_C81,map_sub]

private theorem actualAxisOtherMinus81 (r : Fin 5) (b : Bool) (a d : K) (h : ActualAxisKills81 K r b a) :
    actualAxisChartRead81 K c i hi r b a h
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b) - MvPolynomial.C d)) =
        lineX K - MvPolynomial.C d := by
  rw [map_sub,map_sub,actualAxisChartRead_other81,actualAxisChartRead_C81]

theorem originalActualOppositeAxisPointReads81 (r : Fin 5) (b : Bool) (a d : K)
    (ha : ActualAxisKills81 K r b a) (hd : ActualAxisKills81 K r (!b) d)
    (p q : PrimeSpectrum (LineAffineRing K))
    (h : (exactSpecMap (actualAxisChartRead81 K c i hi r b a ha)).base p =
      (exactSpecMap (actualAxisChartRead81 K c i hi r (!b) d hd)).base q) :
    p = (lineTestChart (RingHom.id K) d).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∧
    q = (lineTestChart (RingHom.id K) a).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  let F := actualAxisChartRead81 K c i hi r b a ha
  let G := actualAxisChartRead81 K c i hi r (!b) d hd
  let z := closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b) - MvPolynomial.C d)
  have hz : z ∈ ((exactSpecMap G).base q).asIdeal := by
    change G z ∈ q.asIdeal
    change actualAxisChartRead81 K c i hi r (!b) d hd
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b) - MvPolynomial.C d)) ∈ q.asIdeal
    rw [actualAxisSelectedMinus81,sub_self,map_zero]
    exact q.asIdeal.zero_mem
  have hp : z ∈ ((exactSpecMap F).base p).asIdeal := by
    change z ∈ ((exactSpecMap (actualAxisChartRead81 K c i hi r b a ha)).base p).asIdeal
    rw [h]
    exact hz
  change F z ∈ p.asIdeal at hp
  change actualAxisChartRead81 K c i hi r b a ha
    (closedVActualPolynomialRead K c i hi r (MvPolynomial.X (!b) - MvPolynomial.C d)) ∈ p.asIdeal at hp
  rw [actualAxisOtherMinus81] at hp
  refine ⟨originalActualMarkedLinePointUnique81 K d p hp,?_⟩
  let w := closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)
  have hw : w ∈ ((exactSpecMap F).base p).asIdeal := by
    change F w ∈ p.asIdeal
    change actualAxisChartRead81 K c i hi r b a ha
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)) ∈ p.asIdeal
    rw [actualAxisSelectedMinus81,sub_self,map_zero]
    exact p.asIdeal.zero_mem
  have hq : w ∈ ((exactSpecMap G).base q).asIdeal := by
    change w ∈ ((exactSpecMap (actualAxisChartRead81 K c i hi r (!b) d hd)).base q).asIdeal
    rw [← h]
    exact hw
  change G w ∈ q.asIdeal at hq
  have he : G w = lineX K - MvPolynomial.C a := by
    change actualAxisChartRead81 K c i hi r (!b) d hd
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)) = _
    have he' := actualAxisOtherMinus81 K c i hi r (!b) d a hd
    simpa only [Bool.not_not] using he'
  rw [he] at hq
  exact originalActualMarkedLinePointUnique81 K a q hq

private theorem properPrimeUnitNotMem81 {A : Type u} [CommRing A] (p : PrimeSpectrum A)
    (x : A) (h : IsUnit x) : x ∉ p.asIdeal := by
  intro hx
  obtain ⟨v,hv⟩ := h
  rw [← hv] at hx
  have ho : (1 : A) ∈ p.asIdeal := by
    have hm := p.asIdeal.mul_mem_left (↑v⁻¹ : A) hx
    simpa using hm
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr ho)

theorem originalActualParallelAxesDisjoint81 (r : Fin 5) (b : Bool) (a d : K)
    (ha : ActualAxisKills81 K r b a) (hd : ActualAxisKills81 K r b d)
    (had : a ≠ d)
    (p q : PrimeSpectrum (LineAffineRing K)) :
    (exactSpecMap (actualAxisChartRead81 K c i hi r b a ha)).base p ≠
      (exactSpecMap (actualAxisChartRead81 K c i hi r b d hd)).base q := by
  intro h
  let z := closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)
  have hz : z ∈ ((exactSpecMap (actualAxisChartRead81 K c i hi r b a ha)).base p).asIdeal := by
    change actualAxisChartRead81 K c i hi r b a ha z ∈ p.asIdeal
    change actualAxisChartRead81 K c i hi r b a ha
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)) ∈ p.asIdeal
    rw [actualAxisSelectedMinus81,sub_self,map_zero]
    exact p.asIdeal.zero_mem
  rw [h] at hz
  change actualAxisChartRead81 K c i hi r b d hd
      (closedVActualPolynomialRead K c i hi r (MvPolynomial.X b - MvPolynomial.C a)) ∈ q.asIdeal at hz
  rw [actualAxisSelectedMinus81] at hz
  exact properPrimeUnitNotMem81 q _ ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr had.symm)).map MvPolynomial.C) hz

private theorem actualAxisZeroTorusKilled81 (r : Fin 5) (b : Bool) (ha : ActualAxisKills81 K r b 0) :
    actualAxisChartRead81 K c i hi r b 0 ha
      (closedVActualPolynomialRead K c i hi r (closedVv K)) = 0 := by
  change actualAxisChartRead81 K c i hi r b 0 ha
    (closedVActualPolynomialRead K c i hi r (MvPolynomial.X false * MvPolynomial.X true)) = 0
  rw [map_mul,map_mul]
  cases b
  · rw [actualAxisChartRead_selected81,map_zero,zero_mul]
  · rw [actualAxisChartRead_selected81,map_zero,mul_zero]

private theorem actualFirstRatioTorusUnit81 (r : Fin 5) :
    IsUnit (closedFirstRatioTorusChartRead K c i hi r
      (closedVActualPolynomialRead K c i hi r (closedVv K))) := by
  change IsUnit (closedOrdinaryLaurentToLine K
    (closedFirstRatioFromV K c i hi r (closedVActualPolynomialRead K c i hi r (closedVv K))))
  rw [closedFirstRatioFromV_poly,closedVToTorusPoly_v]
  have h : IsUnit (closedVReferenceCoord K) :=
    IsLocalization.Away.algebraMap_isUnit (S := ClosedVReferenceTorus K) (Polynomial.X : Polynomial K)
  exact (h.map (closedVReferenceInvert K)).map (closedOrdinaryLaurentToLine K)

theorem originalActualZeroAxisDisjointFromFirstRatioTorus81 (r : Fin 5) (b : Bool)
    (ha : ActualAxisKills81 K r b 0)
    (p : PrimeSpectrum (LineAffineRing K)) (q : PrimeSpectrum (LineCommonRing K)) :
    (exactSpecMap (actualAxisChartRead81 K c i hi r b 0 ha)).base p ≠
      (closedFirstRatioTorusMap K c i hi r).base q := by
  intro h
  let z := closedVActualPolynomialRead K c i hi r (closedVv K)
  have hz : z ∈ ((exactSpecMap (actualAxisChartRead81 K c i hi r b 0 ha)).base p).asIdeal := by
    change actualAxisChartRead81 K c i hi r b 0 ha z ∈ p.asIdeal
    change actualAxisChartRead81 K c i hi r b 0 ha
      (closedVActualPolynomialRead K c i hi r (closedVv K)) ∈ p.asIdeal
    rw [actualAxisZeroTorusKilled81]
    exact p.asIdeal.zero_mem
  rw [h] at hz
  change closedFirstRatioTorusChartRead K c i hi r
    (closedVActualPolynomialRead K c i hi r (closedVv K)) ∈ q.asIdeal at hz
  exact properPrimeUnitNotMem81 q _ (actualFirstRatioTorusUnit81 K c i hi r) hz

#print axioms actualAxisChartRead_C81
#print axioms actualAxisChartRead_selected81
#print axioms actualAxisChartRead_other81
#print axioms originalActualOppositeAxisPointReads81
#print axioms originalActualParallelAxesDisjoint81
#print axioms originalActualZeroAxisDisjointFromFirstRatioTorus81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
