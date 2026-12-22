import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualReflectedCenterDimension31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChildOrbitOrder31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalParentMoments31

/-! The actual invariant chart factor dimension. Both orbit index
sets are the literal maximal children having strictly positive or
zero native centre height. The original leaf counts give the
positive mean functional; no auxiliary cardinality assumption. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualTypeIIParentDim31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val) :
    let J := CF31ARRTWNativeChildrenAt31 w₀ P.val
    let m (C : J) := C.val.card
    let σ := cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv
    ∀ (u : cf31ARRTWWeightedCenteredReflected31 m σ),
      cf31ARRTWCenterDot31 m u.val u.val = 1 →
      Module.finrank ℝ (cf31ARRTWWeightedCenterTangent31 m (cf31ARRTWWeightedCenteredReflected31 m σ) u.val) + 2 =
        2 * Fintype.card (CF31ARRTWNativePositiveChild31 w₀ P) +
          Fintype.card (CF31ARRTWNativeRealChild31 w₀ P) := by
  classical
  intro J m σ u hu
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one P.property)
  obtain ⟨C,hC,hiC⟩ := cf31ARRTWOriginalChildren_cover31 F
    (cf31ARRTWCanonicalNestedFamily_singleton31 w₀) P.val P.property i hi
  let j : J := ⟨C,hC⟩
  have hN : 0 < ∑ C : J, m C := lt_of_lt_of_le (Finset.card_pos.mpr ⟨i,hiC⟩)
    (Finset.single_le_sum (fun C _ => Nat.zero_le (m C)) (Finset.mem_univ j))
  exact cf31ARRTWTypeIIWeightedTangent_finrank31 m σ
    (cf31ARRTWNativeChildReflection_card31 w₀ hw₀ P.val inv) hN
    (cf31ARRTWNativeChildOrbitOrder31 w₀ hw₀ P inv)
    (cf31ARRTWNativeChildOrbitOrder_equivariant31 w₀ hw₀ P hP inv) u hu

theorem cf31ARRTWActualTypeIParentDim31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (P : CF31ARRTWRetainedSubset31 b n) :
    let J := CF31ARRTWNativeChildrenAt31 w₀ P.val
    let m (C : J) := C.val.card
    ∀ (u : cf31ARRTWWeightedCentered31 m), cf31ARRTWCenterDot31 m u.val u.val = 1 →
      Module.finrank ℝ (cf31ARRTWWeightedCenterTangent31 m (cf31ARRTWWeightedCentered31 m) u.val) + 3 =
        2 * Fintype.card J := by
  classical
  intro J m u hu
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one P.property)
  obtain ⟨C,hC,hiC⟩ := cf31ARRTWOriginalChildren_cover31 F
    (cf31ARRTWCanonicalNestedFamily_singleton31 w₀) P.val P.property i hi
  let j : J := ⟨C,hC⟩
  exact cf31ARRTWTypeIWeightedTangent_finrank31 m j (Finset.card_pos.mpr ⟨i,hiC⟩).ne' u hu

#print axioms cf31ARRTWActualTypeIIParentDim31
#print axioms cf31ARRTWActualTypeIParentDim31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
