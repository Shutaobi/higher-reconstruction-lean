import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChildCenterIn31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildMomentsFinset31
import Batteries.Tactic.OpenPrivate

/-! Actual inverse chart parameters obey the original doubled
reflection: pair each centre with the conjugate centre and keep
exactly the same nonnegative radius for the two reflected edges.
This is proved using the same native parent coordinates and
does not assume that the output lies in the reflected parameter image. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWClusterCenter_map31 cf31ARRTWClusterRadius_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWClusterCenter_bar31 cf31ARRTWClusterRadius_bar31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31

variable {b n : ℕ}

theorem cf31ARRTWActualInverseChild_conjugate31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (C : Finset (CFDoubleLabels31 b n)) (hCP : C ⊆ P.val) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    let P' := cf31ARRTWRetainedImage31 f P
    let D := C.map f
    let hDP : D ⊆ P'.val := fun _ hj => by
      obtain ⟨i,hi,e⟩ := Finset.mem_map.mp hj
      exact Finset.mem_map.mpr ⟨i,hCP hi,e⟩
    cf31ARRTWChildCenterIn31 P' D hDP w = bar (cf31ARRTWChildCenterIn31 P C hCP w) ∧
      cf31ARRTWActualChildRadiusAll31 w P' D hDP = cf31ARRTWActualChildRadiusAll31 w P C hCP := by
  classical
  intro f P' D hDP
  let σ : ↥C ↪ ↥D :=
    ⟨fun i => ⟨f i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩,
      fun i j h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
  have sv : (Finset.univ : Finset (↥C)).map σ = (Finset.univ : Finset (↥D)) := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp j.property
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,Subtype.ext e⟩
  let p (i : ↥C) := (w P).val ⟨i.val,hCP i.property⟩
  let q (j : ↥D) := (w P').val ⟨j.val,hDP j.property⟩
  have e : (fun i => q (σ i)) = fun i => bar (p i) :=
    funext fun i => cf31ARRTWEllipsoidClosure_conjugate31 P ⟨i.val,hCP i.property⟩ w hw
  constructor
  · change cf31ARRTWClusterCenter31 Finset.univ q = bar (cf31ARRTWClusterCenter31 Finset.univ p)
    rw [← sv,cf31ARRTWClusterCenter_map31,e,cf31ARRTWClusterCenter_bar31]
  · by_cases h : 1 < C.card
    · have h' : 1 < D.card := by
        change 1 < (C.map f).card
        rw [Finset.card_map]
        exact h
      unfold cf31ARRTWActualChildRadiusAll31
      rw [dif_pos h,dif_pos h']
      change cf31ARRTWClusterRadius31 Finset.univ q = cf31ARRTWClusterRadius31 Finset.univ p
      rw [← sv,cf31ARRTWClusterRadius_map31,e,cf31ARRTWClusterRadius_bar31]
    · have h' : ¬ 1 < D.card := by
        change ¬ 1 < (C.map f).card
        rw [Finset.card_map]
        exact h
      unfold cf31ARRTWActualChildRadiusAll31
      rw [dif_neg h,dif_neg h']

#print axioms cf31ARRTWActualInverseChild_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
