import D5NativeKMSixthChartRatioClearing

/-! The four literal homogeneous pairs on the sixth native K–M chart.
Their comparisons use the actual reciprocal old first-chart overlap and
the same Cartan marking. No projective closure/gluing is asserted here;
unimodularity on the entire sixth principal open is a separate leaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

def nativeSixthTailIndices (j : Fin 4) : Finset (Fin 5) :=
  Finset.univ.filter (fun k => j.castSucc < k)

private theorem nativeSixthTailIndices_card (j : Fin 4) :
    (nativeSixthTailIndices j).card = 4 - j.val := by
  fin_cases j <;> decide

private theorem nativeSixthTailIndices_last :
    nativeSixthTailIndices (3 : Fin 4) = {(4 : Fin 5)} := by
  decide

def nativeSixthPairU (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeUChartRing c i :=
  if j.val = 3 then nativeUChartH c i
  else nativeUChartRatio c i ^ (2 - j.val) * nativeUChartH c i

def nativeSixthPairV (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeUChartRing c i :=
  if j.val = 3 then nativeUChartRatio c i * nativeUChartFactor c i 4
  else ∏ k ∈ nativeSixthTailIndices j, nativeUChartFactor c i k

def nativeSixthPairExponent (j : Fin 4) : ℕ :=
  if j.val = 3 then 2 else (nativeSixthTailIndices j).card

abbrev nativeSixthNewOverlapRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeUChartRing c i →+* Overlap (actual c i).rev :=
  algebraMap _ _

abbrev nativeSixthOldOverlapRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    VChart c i →+* Overlap (actual c i).rev :=
  (actualOverlap c i).toRingHom.comp (algebraMap (VChart c i) (Overlap (actual c i)))

theorem nativeSixthPairU_overlap (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthNewOverlapRead c i (nativeSixthPairU c i j) =
      nativeSixthOldOverlapRead c i (headYPrime c i) *
        gen (actual c i).rev ^ nativeSixthPairExponent j := by
  have hY : nativeSixthOldOverlapRead c i (headYPrime c i) *
      gen (actual c i).rev ^ 2 = nativeSixthNewOverlapRead c i (nativeUChartH c i) :=
    nativeUChart_headYPrime_reciprocal_clearing c i
  by_cases hj : j.val = 3
  · rw [nativeSixthPairU, if_pos hj, nativeSixthPairExponent, if_pos hj]
    exact hY.symm
  · rw [nativeSixthPairU, if_neg hj, nativeSixthPairExponent, if_neg hj, map_mul, map_pow, ← hY]
    change gen (actual c i).rev ^ (2 - j.val) *
        (nativeSixthOldOverlapRead c i (headYPrime c i) * gen (actual c i).rev ^ 2) =
      nativeSixthOldOverlapRead c i (headYPrime c i) *
        gen (actual c i).rev ^ (nativeSixthTailIndices j).card
    have he : (2 - j.val) + 2 = 4 - j.val := by
      have hlt := j.isLt
      omega
    rw [nativeSixthTailIndices_card, ← he, pow_add]
    ac_rfl

theorem nativeSixthPairV_overlap (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    nativeSixthNewOverlapRead c i (nativeSixthPairV c i j) =
      nativeSixthOldOverlapRead c i (∏ k ∈ nativeSixthTailIndices j, headFactor c i k) *
        gen (actual c i).rev ^ nativeSixthPairExponent j := by
  by_cases hj : j.val = 3
  · have hj' : j = (3 : Fin 4) := Fin.ext hj
    have hFactor : nativeSixthOldOverlapRead c i (headFactor c i 4) * gen (actual c i).rev =
        nativeSixthNewOverlapRead c i (nativeUChartFactor c i 4) :=
      nativeUChart_headFactor_reciprocal_clearing c i 4
    rw [nativeSixthPairV, if_pos hj, nativeSixthPairExponent, if_pos hj,
      hj', nativeSixthTailIndices_last, Finset.prod_singleton, map_mul, ← hFactor]
    change gen (actual c i).rev *
        (nativeSixthOldOverlapRead c i (headFactor c i 4) * gen (actual c i).rev) =
      nativeSixthOldOverlapRead c i (headFactor c i 4) * gen (actual c i).rev ^ 2
    rw [pow_two]
    ac_rfl
  · rw [nativeSixthPairV, if_neg hj, nativeSixthPairExponent, if_neg hj, map_prod]
    exact (nativeUChart_tail_reciprocal_clearing c i (nativeSixthTailIndices j)).symm

#print axioms nativeSixthPairU_overlap
#print axioms nativeSixthPairV_overlap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
