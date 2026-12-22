
import HigherReconstruction.MoserCyclicComplete
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k]

abbrev order : X → ℕ := fun _ => 1

def truncate (n : ℕ) : Words (k:=k) (order (X:=X)) →ₗ[k] JetVec k X n where
  toFun := trunc n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actual_finite_comm_image (n : ℕ) :
    (boundary (k:=k) (order (X:=X))).map (truncate n) = trueJetComms k X n := by
  ext P
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply trueJetComms_iff.mpr
    intro i
    exact (mem_boundary order x).mp hx i.val
  · intro hx
    let y : Words (k:=k) (order (X:=X)) := ⟨pad P.val,pad_good P⟩
    refine ⟨y,(mem_boundary order y).mpr ?_,trunc_pad P⟩
    intro d
    change trace k X (pad P.val d) = 0
    by_cases hd : d < n
    · rw [pad,dif_pos hd]
      exact (trueJetComms_iff.mp hx) ⟨d,hd⟩
    · rw [pad,dif_neg hd,map_zero]

theorem actual_finite_word_comm_image (n : ℕ) :
    (finiteComms (k:=k) (order (X:=X))).map (truncate n) = trueJetComms k X n := by
  rw [← actual_finite_comm_image]
  apply le_antisymm (Submodule.map_mono (finite_le_boundary order))
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨z,hz,e⟩ := prefix_of_boundary order x hx n
  exact ⟨z,hz,Subtype.ext (funext fun i => e i.val i.isLt)⟩

#print axioms actual_finite_word_comm_image
#print axioms actual_finite_comm_image
end HigherReconstruction.Moser.CyclicComplete

