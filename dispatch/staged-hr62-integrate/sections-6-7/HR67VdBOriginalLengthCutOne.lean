import HigherReconstruction.HR67VdBOriginalLengthCutAt

/-! The first cut of the original head-and-tail word isolates exactly
that letter, with the unchanged original tail. Only the length proof
is retagged from n+1 to 1+n. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n : ℕ)

def vdBOriginalLengthCutOnePath (p : OriginalLengthWord q (n+1)) :
    OriginalLengthWord q (1+n) :=
  ⟨p.val, p.property.trans (Nat.add_comm n 1)⟩

theorem vdBOriginalLengthCutOne_matches (z : OriginalWordJunction q n) :
    let p := originalJunctionEquiv q n z
    let c := vdBOriginalLengthCutAt q 1 n (vdBOriginalLengthCutOnePath q n p)
    ((originalJunctionEquiv q 0).symm c.val.1).val.1 = z.val.1 ∧
      c.val.2 = z.val.2 := by
  let p := originalJunctionEquiv q n z
  let c := vdBOriginalLengthCutAt q 1 n (vdBOriginalLengthCutOnePath q n p)
  let e := originalJunctionEquiv q 0
  let w : OriginalLengthWord q 0 := ⟨(endpointEmptyWord q (q.dst z.val.1)).val, rfl⟩
  let j : OriginalWordJunction q 0 := ⟨(z.val.1, w), rfl⟩
  have hp : c.val.1 = e j := by
    apply Subtype.ext
    rfl
  have hj : e.symm c.val.1 = j :=
    (congrArg e.symm hp).trans (e.symm_apply_apply j)
  have ht : c.val.2 = z.val.2 := by
    apply Subtype.ext
    rcases z with ⟨⟨a, ⟨⟨i, w, hw⟩, hl⟩⟩, hm⟩
    change q.dst a = i at hm
    subst i
    rfl
  exact ⟨congrArg (fun t : OriginalWordJunction q 0 => t.val.1) hj, ht⟩

#print axioms vdBOriginalLengthCutOnePath
#print axioms vdBOriginalLengthCutOne_matches
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
