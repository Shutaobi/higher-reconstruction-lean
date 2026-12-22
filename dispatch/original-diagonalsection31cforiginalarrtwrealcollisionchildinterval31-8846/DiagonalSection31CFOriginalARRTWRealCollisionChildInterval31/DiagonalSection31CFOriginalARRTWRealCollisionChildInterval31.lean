import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorHeights31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGroundOrder31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31

/-! Literal interval condition on the retained ground labels of an
actual half-plane collision block. Ordered ground positions and
zero heights imply that every in-parent intervening real label
belongs to the same canonical equality fibre. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWRealCollisionChild_interval31 (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (c : ↥B.val) (i j k : Fin n)
    (hi : .inr (.inr i) ∈ B.val) (hj : .inr (.inr j) ∈ B.val) (hk : .inr (.inr k) ∈ B.val)
    (hij : i ≤ j) (hjk : j ≤ k)
    (hI : .inr (.inr i) ∈ cf31ARRTWCollisionChild31 w B c)
    (hK : .inr (.inr k) ∈ cf31ARRTWCollisionChild31 w B c) :
    .inr (.inr j) ∈ cf31ARRTWCollisionChild31 w B c := by
  let I : ↥B.val := ⟨.inr (.inr i),hi⟩
  let J : ↥B.val := ⟨.inr (.inr j),hj⟩
  let K : ↥B.val := ⟨.inr (.inr k),hk⟩
  have eI := (cf31ARRTWCollisionChild_mem31 w B c I).mp hI
  have eK := (cf31ARRTWCollisionChild_mem31 w B c K).mp hK
  have hIK : ((w B).val I).1 = ((w B).val K).1 := congrArg Prod.fst (eI.trans eK.symm)
  have a : ((w B).val I).1 ≤ ((w B).val J).1 := cf31ARRTWRetainedGround_order31 B i j hi hj hij w hw
  have z : ((w B).val J).1 ≤ ((w B).val K).1 := cf31ARRTWRetainedGround_order31 B j k hj hk hjk w hw
  have f : ((w B).val J).1 = ((w B).val I).1 := le_antisymm (hIK.symm ▸ z) a
  have yJ : ((w B).val J).2 = 0 := cf31ARRTWInvariantFactor_groundHeight31 B hB j hj w hw
  have yI : ((w B).val I).2 = 0 := cf31ARRTWInvariantFactor_groundHeight31 B hB i hi w hw
  exact (cf31ARRTWCollisionChild_mem31 w B c J).mpr ((Prod.ext f (yJ.trans yI.symm)).trans eI)

#print axioms cf31ARRTWRealCollisionChild_interval31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
