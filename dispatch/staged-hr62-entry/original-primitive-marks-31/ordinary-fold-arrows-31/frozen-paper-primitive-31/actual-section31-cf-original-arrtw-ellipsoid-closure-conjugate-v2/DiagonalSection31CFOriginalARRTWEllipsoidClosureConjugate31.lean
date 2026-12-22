import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31

/-! All true retained factors in the canonical closure obey the same
published labelled conjugation, not only the original whole factor.
This is a consequence of the exact open read and continuity. It
is the prerequisite for using actual mirrored Type-I collision nodes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWEllipsoidClosure_conjugate31
    (S : CF31ARRTWRetainedSubset31 b n) (j : ↥S.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    (w (cf31ARRTWRetainedImage31 f S)).val
      ⟨f j.val, Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩ = bar ((w S).val j) := by
  intro f
  let X := CF31ARRTWEllipsoidProduct31 b n
  let T := cf31ARRTWRetainedImage31 f S
  let i : ↥T.val := ⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩
  let F (v : X) := (v T).val i
  let H (v : X) := bar ((v S).val j)
  let A : Set X := {v | F v = H v}
  have ev (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val) :
      Continuous (fun w : X => (w B).val i) := by
    have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
      unfold cf31ARRTWEllipsoidTopology31
      exact continuous_induced_dom
    exact (continuous_apply i).comp (hval.comp (continuous_apply B))
  have hH : Continuous H := (ev S j).fst.prodMk (ev S j).snd.neg
  have hA : IsClosed A := isClosed_eq (ev T i) hH
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ A := by
    rintro v ⟨U,hU⟩
    subst v
    exact cf31ARRTWOpenEllipsoid_conjugate31 U S j
  exact closure_minimal hinc hA hw

#print axioms cf31ARRTWEllipsoidClosure_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
