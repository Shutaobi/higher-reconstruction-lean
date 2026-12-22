import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildMomentsFinset31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChildrenLeafSum31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedFamily31

/-! Exact actual ARRTW parent constraint after summing over the
literal canonical maximal children. The coefficients are the
original number of leaves, and singletons have radius zero, not
a new ellipsoid. These are the equations for the local inverse,
not a replacement compactification or chart-surjectivity axiom. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualCanonicalParent_moments31 (w₀ w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (B : CF31ARRTWRetainedSubset31 b n) :
    let F := cf31ARRTWCanonicalNestedFamily31 w₀
    let C := cf31ARRTWOriginalChildren31 F B.val
    let h (S : ↥C) := (cf31ARRTWOriginalChildren_proper31 F B.val S.val S.property).2.1
    let a (S : ↥C) := cf31ARRTWChildCenterIn31 B S.val (h S) w
    let r (S : ↥C) := cf31ARRTWActualChildRadiusAll31 w B S.val (h S)
    (∑ S : ↥C, (S.val.card : ℝ) * (a S).1) = 0 ∧
    (∑ S : ↥C, (S.val.card : ℝ) * (a S).2) = 0 ∧
    (∑ S : ↥C, ((S.val.card : ℝ) * ((a S).1 ^ 2 + (a S).2 ^ 2) + (r S) ^ 2)) = 1 := by
  classical
  intro F C h a r
  let p := cf31ARRTWActualParentLeaf31 w B
  have flat (f : ℝ × ℝ → ℝ) :
      (∑ S : ↥C, ∑ i ∈ S.val, f (p i)) = ∑ i : ↥B.val, f ((w B).val i) := by
    calc
      _ = ∑ S ∈ C, ∑ i ∈ S, f (p i) := Finset.sum_attach C (fun S => ∑ i ∈ S, f (p i))
      _ = ∑ i ∈ B.val, f (p i) :=
        (cf31ARRTWOriginalChildren_leafSum31 F (cf31ARRTWCanonicalNestedFamily_singleton31 w₀)
          (fun U hU V hV => cf31ARRTWCanonicalNestedFamily_laminar31 w₀ U V hU hV) B (fun i => f (p i))).symm
      _ = _ := (cf31ARRTWActualParentLeaf_sum31 w B B.val (fun _ hi => hi) f).symm
  have per (S : ↥C) := cf31ARRTWActualChildMoments_finset31 w hw B S.val (h S)
  refine ⟨?_,?_,?_⟩
  · calc
      _ = ∑ S : ↥C, ∑ i ∈ S.val, (p i).1 := Finset.sum_congr rfl (fun S _ => (per S).1.symm)
      _ = _ := (flat Prod.fst).trans (w B).property.1
  · calc
      _ = ∑ S : ↥C, ∑ i ∈ S.val, (p i).2 := Finset.sum_congr rfl (fun S _ => (per S).2.1.symm)
      _ = _ := (flat Prod.snd).trans (w B).property.2.1
  · calc
      _ = ∑ S : ↥C, ∑ i ∈ S.val, ((p i).1 ^ 2 + (p i).2 ^ 2) :=
        Finset.sum_congr rfl (fun S _ => (per S).2.2.symm)
      _ = _ := (flat (fun z => z.1 ^ 2 + z.2 ^ 2)).trans (w B).property.2.2

#print axioms cf31ARRTWActualCanonicalParent_moments31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
