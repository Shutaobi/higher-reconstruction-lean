import HigherReconstruction.HR67OriginalNativeFirstSurvivingRestriction
import HigherReconstruction.GRGamma
import HigherReconstruction.GRPaths

/-! The actual path transport used by the one-curve model restricts
to degree zero and length at most one. In particular, no new
permutation of the surviving arrow labels is chosen. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Relabel
open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical
variable {J I' J' : Type} {q : GradedQuiver (Option Unit) J}
  {r : GradedQuiver I' J'} (L : Relabel q none r)

local notation "SourceShort" => (JetQuotient.Short (pathLength (q:=gamma r)) 1)
local notation "Keep" => OriginalNativeFirstSurvivingPath (gamma q)

private theorem originalNativeShort_forward_degree (p : (gamma r).Path) :
    Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q) (L.graded.forward p).val =
      Literal.degree I' (Letter I' J') (gamma r) p :=
  congrArg (fun n : ℕ => -(n : ℤ)) (L.degree p.arrows)

private theorem originalNativeShort_forward_length (p : (gamma r).Path) :
    (L.graded.forward p).val.arrows.length = p.arrows.length := by
  change (p.arrows.map L.graded.a).length = p.arrows.length
  simp only [List.length_map]

def originalNativeFirstSurvivingShortForward (p : SourceShort) : Keep := by
  let m : (gamma q).Miss none := L.graded.forward p.val.val
  have hd : Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q) m.val = 0 :=
    (originalNativeShort_forward_degree L p.val.val).trans p.val.property
  let z : PathDegree (gamma q) 0 := ⟨m.val,hd⟩
  have hl : pathLength z = pathLength p.val := originalNativeShort_forward_length L p.val.val
  exact ⟨⟨z,hl.le.trans p.property⟩,m.property⟩

theorem originalNativeFirstSurvivingShortForward_path (p : SourceShort) :
    (originalNativeFirstSurvivingShortForward L p).val.val.val =
      (L.graded.forward p.val.val).val := rfl

theorem originalNativeFirstSurvivingShortForward_bijective :
    Function.Bijective (originalNativeFirstSurvivingShortForward L) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply L.graded.injective
    apply Subtype.ext
    exact congrArg (fun p : Keep => p.val.val.val) h
  · intro p
    let m : (gamma q).Miss none := ⟨p.val.val.val,p.property⟩
    obtain ⟨x,hx⟩ := L.graded.surjective m
    have hp : (L.graded.forward x).val = p.val.val.val :=
      congrArg (fun m₀ : (gamma q).Miss none => m₀.val) hx
    have hd : Literal.degree I' (Letter I' J') (gamma r) x = 0 :=
      (originalNativeShort_forward_degree L x).symm.trans
        ((congrArg (Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q)) hp).trans
          p.val.val.property)
    let z : PathDegree (gamma r) 0 := ⟨x,hd⟩
    have hl : pathLength z ≤ 1 := by
      calc
        pathLength z = (L.graded.forward x).val.arrows.length :=
          (originalNativeShort_forward_length L x).symm
        _ = pathLength p.val := congrArg (fun m₀ : (gamma q).Path => m₀.arrows.length) hp
        _ ≤ 1 := p.val.property
    exact ⟨⟨z,hl⟩,Subtype.ext (Subtype.ext (Subtype.ext hp))⟩

def originalNativeFirstSurvivingShortEquiv : SourceShort ≃ Keep :=
  Equiv.ofBijective (originalNativeFirstSurvivingShortForward L)
    (originalNativeFirstSurvivingShortForward_bijective L)

theorem originalNativeFirstSurvivingShortEquiv_path (p : SourceShort) :
    (originalNativeFirstSurvivingShortEquiv L p).val.val.val =
      (L.graded.forward p.val.val).val := rfl

#print axioms originalNativeFirstSurvivingShortForward_bijective
#print axioms originalNativeFirstSurvivingShortEquiv_path
end HigherReconstruction.PCDual.GZ.Relabel
end
