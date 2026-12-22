import HigherReconstruction.HR67VdBLeftIndexedLayerRight
import HigherReconstruction.HR67VdBLeftIndexedPowers

/-! The right exterior action on a genuine successor power acts on the
last factor of its same balanced tensor, not on its internal junction. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical TensorProduct

universe u
variable {k I J X : Type u} [Field k] [Fintype I] [Fintype J]
  [AddCommGroup X] [Module (I → k) X]
  (q : GradedQuiver I J)
  (head :
    letI := endpointModule (k:=k) q.dst
    X ≃ₗ[I → k] (J → k))

theorem vdBLeftIndexedSucc_rightAct_tmul (n : ℕ) (A : VdBLeftIndexedLayer (k:=k) q n)
    (s : I → k) (x : X) (y : A.carrier) :
    letI := A.add
    letI := A.left
    (vdBLeftIndexedSucc q head n A).rightAct s (x ⊗ₜ[I → k] y) =
      x ⊗ₜ[I → k] (A.rightAct s y) := by
  letI : AddCommGroup A.carrier := A.add
  letI : Module (I → k) A.carrier := A.left
  letI : Module (I → k) (J → k) := endpointModule (k:=k) q.dst
  let U := vdBLeftIndexedSucc q head n A
  apply U.read_injective
  change U.read (U.rightAct s (x ⊗ₜ[I → k] y)) = U.read (x ⊗ₜ[I → k] (A.rightAct s y))
  funext w
  obtain ⟨p, rfl⟩ := (originalJunctionEquiv q n).surjective w
  have hf : originalWordFinish q (n+1) (originalJunctionEquiv q n p) =
      originalWordFinish q n p.val.2 :=
    (originalJunctionEquiv_reads q n p).2.2
  rw [U.read_rightAct, hf]
  calc
    s (originalWordFinish q n p.val.2) * U.read (x ⊗ₜ[I → k] y) (originalJunctionEquiv q n p) =
        s (originalWordFinish q n p.val.2) * (head x p.val.1 * A.read y p.val.2) :=
          congrArg (fun c : k => s (originalWordFinish q n p.val.2) * c)
            (vdBLeftIndexedSucc_tmul q head n A x y p)
    _ = head x p.val.1 * A.read (A.rightAct s y) p.val.2 := by
          rw [A.read_rightAct]
          exact mul_left_comm _ _ _
    _ = U.read (x ⊗ₜ[I → k] (A.rightAct s y)) (originalJunctionEquiv q n p) :=
          (vdBLeftIndexedSucc_tmul q head n A x (A.rightAct s y) p).symm

#print axioms vdBLeftIndexedSucc_rightAct_tmul
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
