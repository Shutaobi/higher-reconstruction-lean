import HROriginalKMClosedVNilOrderedAdjacents
import HROriginalKMClosedVNilPairLongSnd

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

theorem closedVNilActualAllCechDifference_exact (C : ClosedVNilCechOne K c i hi) :
    ∃ s : ∀ r : Fin 5, ClosedVField K c i hi r,
      (∀ r, IsNilpotent (s r)) ∧
      (∀ (r t : Fin 5) (ht : r < t),
        originalSixFieldPairSnd K c i hi (residue c) (some r) (some t) (s t) -
          originalSixFieldPairFst K c i hi (residue c) (some r) (some t) (s r) = C.vv r t ht) ∧
      (∀ r : Fin 5,
        -originalSixFieldPairFst K c i hi (residue c) (some r) none (s r) = C.sixth r) := by
  obtain ⟨L,M,R,h1,h2⟩ := closedVNilActualCechDifference_surjective K c i hi
    (C.vv 1 2 (by decide)) (C.vv_mem 1 2 (by decide))
    (C.vv 2 3 (by decide)) (C.vv_mem 2 3 (by decide))
  let P := closedNilChartRepresentative K L M R
  refine ⟨fun r => closedVNilZeroSection K c i hi r (P r), fun r => closedVNilZeroSection_nil K c i hi r (P r), ?_, ?_⟩
  · intro r t ht
    by_cases hw : r.val+1 < t.val
    · let f := originalSixFieldPairFst K c i hi (residue c) (some r) (some t)
      let g := originalSixFieldPairSnd K c i hi (residue c) (some r) (some t)
      have hL : f (originalClosedVNilGenerator K c i hi r) = 0 := closedVNil_pair_fst_far K c i hi r t hw
      have hR : g (originalClosedVNilGenerator K c i hi t) = 0 := closedVNil_pair_snd_far K c i hi r t hw
      change g (closedVNilZeroSection K c i hi t (P t)) - f (closedVNilZeroSection K c i hi r (P r)) = C.vv r t ht
      rw [closedVNilSection_map_zero K c i hi t g hR, closedVNilSection_map_zero K c i hi r f hL, sub_zero]
      exact (vanish_span_generator _ _ (C.vv_mem r t ht) hL).symm
    · have ht' : r.val < t.val := ht
      let j : Fin 4 := ⟨r.val, by have hh := t.isLt; omega⟩
      have he₀ : j.castSucc = r := Fin.ext rfl
      have he₁ : j.succ = t := Fin.ext (by change r.val+1=t.val; omega)
      have hj : j.castSucc < j.succ := by rw [he₀,he₁]; exact ht
      have h := closedVNilCechOne_adjacent K c i hi C L M R h1 h2 j hj
      -- Transport the exact two existing restrictions, not a new pair model.
      change originalSixFieldPairSnd K c i hi (residue c) (some j.castSucc) (some j.succ)
          (closedVNilZeroSection K c i hi j.succ (P j.succ)) -
        originalSixFieldPairFst K c i hi (residue c) (some j.castSucc) (some j.succ)
          (closedVNilZeroSection K c i hi j.castSucc (P j.castSucc)) = C.vv j.castSucc j.succ hj at h
      simpa only [he₀, he₁] using h
  · intro r
    let f := originalSixFieldPairFst K c i hi (residue c) (some r) none
    have hL : f (originalClosedVNilGenerator K c i hi r) = 0 := closedVNil_pair_fst_sixth K c i hi r
    change -f (closedVNilZeroSection K c i hi r (P r)) = C.sixth r
    rw [closedVNilSection_map_zero K c i hi r f hL, neg_zero]
    exact (vanish_span_generator _ _ (C.sixth_mem r) hL).symm

#print axioms closedVNilActualAllCechDifference_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
