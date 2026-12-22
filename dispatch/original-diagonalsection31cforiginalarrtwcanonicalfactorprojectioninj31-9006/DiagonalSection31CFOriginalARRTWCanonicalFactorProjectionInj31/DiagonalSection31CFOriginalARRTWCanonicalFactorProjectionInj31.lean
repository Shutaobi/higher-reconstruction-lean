import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalAncestorFactorRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedFamily31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31

/-! The read of the actual complete compact tuple from only the
retained factors in the *fixed* canonical tree of an actual center.
The parent with a positive restricted scale for each original
factor is chosen at that center, then remains valid on a genuine
common neighborhood. Thus the fixed tree projection is already
injective there, including points on other open faces of that
same chart. There is no assumed parameter-space inverse. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCanonicalFactorProjection31 (w₀ w : CF31ARRTWEllipsoidProduct31 b n)
    (B : {B : CF31ARRTWRetainedSubset31 b n // B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀}) :
    CF31ARRTWEllipsoid (↥B.val.val) := w B.val

theorem cf31ARRTWCanonicalFactorProjection_locallyInj31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    ∃ O : Set (CF31ARRTWEllipsoidProduct31 b n), IsOpen O ∧ w₀ ∈ O ∧
      Set.InjOn (cf31ARRTWCanonicalFactorProjection31 w₀) (O ∩ cf31ARRTWOpenEllipsoidClosure31 b n) := by
  classical
  let X := CF31ARRTWEllipsoidProduct31 b n
  let R := CF31ARRTWRetainedSubset31 b n
  have h (S : R) := cf31ARRTWCanonicalAncestor_factorRead31 w₀ hw₀
    (cf31ARRTWWholeRetained31 b n) S (fun i _ => Finset.mem_univ i)
  let P (S : R) := Classical.choose (h S)
  have hp (S : R) := Classical.choose_spec (h S)
  let hSP (S : R) := Classical.choose (hp S).2
  have spec (S : R) := Classical.choose_spec (hp S).2
  let T (S : R) : Set X := {w | 0 < cf31ARRTWActualChildScale31 (P S) S (hSP S) w}
  let O : Set X := ⋂ S : R, T S
  have hT (S : R) : IsOpen (T S) :=
    isOpen_Ioi.preimage (cf31ARRTWActualChildScale_continuous31 (P S) S (hSP S))
  have h₀ (S : R) : w₀ ∈ T S := (spec S).1
  refine ⟨O,isOpen_iInter_of_finite hT,Set.mem_iInter.mpr h₀,?_⟩
  intro w hw v hv e
  funext S
  apply Subtype.ext
  funext j
  have hP : (P S).val ∈ cf31ARRTWCanonicalNestedFamily31 w₀ :=
    (cf31ARRTWCanonicalNestedFamily_memRetained31 w₀ (P S)).mpr (hp S).1
  have eP : w (P S) = v (P S) := congrFun e ⟨P S,hP⟩
  have ep : cf31ARRTWActualChildInParent31 (P S) S (hSP S) w =
      cf31ARRTWActualChildInParent31 (P S) S (hSP S) v := by
    funext i
    exact congrArg (fun u : CF31ARRTWEllipsoid (↥(P S).val) =>
      u.val ⟨i.val,hSP S i.property⟩) eP
  have hW : 0 < cf31ARRTWActualChildScale31 (P S) S (hSP S) w :=
    Set.mem_iInter.mp hw.1 S
  have hV : 0 < cf31ARRTWActualChildScale31 (P S) S (hSP S) v :=
    Set.mem_iInter.mp hv.1 S
  calc
    _ = cf31ARRTWClusterShape31 Finset.univ
        (cf31ARRTWActualChildInParent31 (P S) S (hSP S) w) j :=
      (cf31ARRTWRetainedChild_onClosure31 (P S) S (hSP S) j w hw.2 hW).symm
    _ = cf31ARRTWClusterShape31 Finset.univ
        (cf31ARRTWActualChildInParent31 (P S) S (hSP S) v) j :=
      congrArg (fun p => cf31ARRTWClusterShape31 Finset.univ p j) ep
    _ = _ := cf31ARRTWRetainedChild_onClosure31 (P S) S (hSP S) j v hv.2 hV

#print axioms cf31ARRTWCanonicalFactorProjection_locallyInj31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
