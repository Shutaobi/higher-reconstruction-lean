import HROriginalKMClosedVNilActualCechDifference
import HROriginalKMClosedVNilPairSupport

/-! Exactness through degree one of the normalized Čech complex
of the nil ideal for the true six original affine opens. This
packages all fifteen strictly ordered pairs, with sixth last.
Every coefficient is in the extension of that original nil
ideal along the actual pair's first arrow. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance allClosedVNilChartRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance allClosedVNilPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

structure ClosedVNilCechOne where
  vv : ∀ r s : Fin 5, r < s → originalSixFieldPair K c i hi (residue c) (some r) (some s)
  sixth : ∀ r : Fin 5, originalSixFieldPair K c i hi (residue c) (some r) none
  vv_mem : ∀ r s h, vv r s h ∈ Ideal.span
    {originalSixFieldPairFst K c i hi (residue c) (some r) (some s) (originalClosedVNilGenerator K c i hi r)}
  -- The same quasi-coherent nil ideal restricts from either named chart.
  vv_mem_snd : ∀ r s h, vv r s h ∈ Ideal.span
    {originalSixFieldPairSnd K c i hi (residue c) (some r) (some s) (originalClosedVNilGenerator K c i hi s)}
  sixth_mem : ∀ r, sixth r ∈ Ideal.span
    {originalSixFieldPairFst K c i hi (residue c) (some r) none (originalClosedVNilGenerator K c i hi r)}

theorem closedVNilSection_map_zero {B : Type u} [CommRing B] (r : Fin 5)
    (f : ClosedVField K c i hi r →+* B) (h : f (originalClosedVNilGenerator K c i hi r) = 0)
    (P : ClosedVPivotPoly K) : f (closedVNilZeroSection K c i hi r P) = 0 := by
  have hm : f (closedVNilZeroSection K c i hi r P) =
      f (originalClosedVNilGenerator K c i hi r) * f (closedVActualPolynomialRead K c i hi r P) :=
    f.map_mul (originalClosedVNilGenerator K c i hi r) (closedVActualPolynomialRead K c i hi r P)
  rw [hm, h, zero_mul]

theorem vanish_span_generator {R : Type u} [CommRing R] (x g : R)
    (hx : x ∈ Ideal.span {g}) (hg : g = 0) : x = 0 := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hx
  rw [hz, hg, zero_mul]

def closedNilChartRepresentative (L M R : ClosedVPivotPoly K) (r : Fin 5) : ClosedVPivotPoly K :=
  match r.val with
  | 1 => L
  | 2 => M
  | 3 => R
  | _ => 0

private theorem nil_mul_zero_input {A : Type u} [CommRing A] (g x : A) (hx : x=0) :
    g*x=0 := by rw [hx,mul_zero]

private theorem nil_map_zero_input {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x : A) (hx : x=0) : f x=0 := by rw [hx,f.map_zero]

private theorem closedVNilZeroSection_zeroInput (r : Fin 5) :
    closedVNilZeroSection K c i hi r 0 = 0 :=
  nil_mul_zero_input (originalClosedVNilGenerator K c i hi r : ClosedVField K c i hi r)
    (closedVActualPolynomialRead K c i hi r 0) (closedVActualPolynomialRead K c i hi r).map_zero

theorem closedVNilCechOne_adjacent (C : ClosedVNilCechOne K c i hi) (L M R : ClosedVPivotPoly K)
    (h1 : closedVAdjSnd K c i hi 1 (closedVNilZeroSection K c i hi 2 M) -
      closedVAdjFst K c i hi 1 (closedVNilZeroSection K c i hi 1 L) = C.vv 1 2 (by decide))
    (h2 : closedVAdjSnd K c i hi 2 (closedVNilZeroSection K c i hi 3 R) -
      closedVAdjFst K c i hi 2 (closedVNilZeroSection K c i hi 2 M) = C.vv 2 3 (by decide))
    (j : Fin 4) (hj : j.castSucc < j.succ) :
    closedVAdjSnd K c i hi j (closedVNilZeroSection K c i hi j.succ
        (closedNilChartRepresentative K L M R j.succ)) -
      closedVAdjFst K c i hi j (closedVNilZeroSection K c i hi j.castSucc
        (closedNilChartRepresentative K L M R j.castSucc)) = C.vv j.castSucc j.succ hj := by
  fin_cases j
  · let f := closedVAdjFst K c i hi 0
    let g := closedVAdjSnd K c i hi 0
    have hL : f (closedVNilZeroSection K c i hi 0 0) = 0 :=
      nil_map_zero_input f _ (closedVNilZeroSection_zeroInput K c i hi 0)
    have hR : g (originalClosedVNilGenerator K c i hi 1) = 0 := closedVNil_pair_outer_left K c i hi
    change g (closedVNilZeroSection K c i hi 1 L) - f (closedVNilZeroSection K c i hi 0 0) = C.vv 0 1 (by decide)
    have hz : g (closedVNilZeroSection K c i hi 1 L) = 0 :=
      closedVNilSection_map_zero K c i hi 1 g hR L
    rw [hz, hL, sub_zero]
    exact (vanish_span_generator _ _ (C.vv_mem_snd 0 1 (by decide)) hR).symm
  · exact h1
  · exact h2
  · let f := closedVAdjFst K c i hi 3
    let g := closedVAdjSnd K c i hi 3
    have hL : f (originalClosedVNilGenerator K c i hi 3) = 0 := closedVNil_pair_outer_right K c i hi
    have hR : g (closedVNilZeroSection K c i hi 4 0) = 0 :=
      nil_map_zero_input g _ (closedVNilZeroSection_zeroInput K c i hi 4)
    change g (closedVNilZeroSection K c i hi 4 0) - f (closedVNilZeroSection K c i hi 3 R) = C.vv 3 4 (by decide)
    have hz : f (closedVNilZeroSection K c i hi 3 R) = 0 :=
      closedVNilSection_map_zero K c i hi 3 f hL R
    rw [hR, hz, sub_zero]
    exact (vanish_span_generator _ _ (C.vv_mem 3 4 (by decide)) hL).symm

#print axioms closedVNilCechOne_adjacent

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
