import HigherReconstruction.GBAction
import HigherReconstruction.GBEncode

/-!
# Evaluation on the sum of the four surviving vertices recovers every coefficient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable {L : Arms B} (h : Represents K L)

include h in
theorem injective : Function.Injective (encode (K:=K) L) := by
  obtain ⟨f,he,hu,hv,hp,hq⟩ := (h (regular K)).exists
  have recover (x : Rows K) : f (encode L x) (seed K) = x := by
    rw [expand]
    simp only [map_add,map_mul,map_smul,he,hu,hv,hp,hq]
    funext i
    simp only [regular,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
      mask_apply,Module.End.mul_apply]
    fin_cases i <;> simp [actU,actV',actP,actQ',rowSrc,seed]
  intro x y e
  exact (recover x).symm.trans ((congrArg (fun z => f z (seed K)) e).trans (recover y))

#print axioms injective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

