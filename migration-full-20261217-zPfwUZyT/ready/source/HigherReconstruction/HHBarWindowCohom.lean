import HigherReconstruction.HHBarWindowLayer
import HigherReconstruction.HHCellLayerActions
import HigherReconstruction.HHDGCoordinates

/-!
# §4: a one-step kernel equals the specified H^(−n)(Q) bimodule

Here the two actions on H^(−n)(Q) come from multiplication in Q modulo
actual boundaries. The bimodule coordinate hypothesis of the preceding
module is discharged using the full model, not repeated as an input.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


open HigherReconstruction
variable (hm : E.d₁ = 0) (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap)))
  (w₁ : Window E N (c-1)) (w₂ : Window E L (b-1)) (hc : c ≤ q+1) (hb : b ≤ q+1)


open HigherReconstruction.BarBianchi HigherReconstruction.BarConcreteLifting
  HigherReconstruction.BarNormalizedDefect
variable (coords : Function.Bijective E.zeroCoordinates) (hq : q ≤ -1) (hn : q+1 ≤ -1)


noncomputable def cutKernelClass : HHSemi.Cohom P (q+1) ≃ₗ[k]
    LinearMap.ker (unary (cutBetween E (minimal_letters E hm) hq hn
      (Int.le_add_one (le_refl q))).f) :=
  (Layer.equiv P t hm q qi).symm.trans (cutKernelIso E (minimal_letters E hm) hq hn)

theorem cutKernelClass_onH (x : Top k E.g q) :
    P.cutKernelClass t hm qi hq hn (Layer.onH P t hm q x) =
      cutKernelIso E (minimal_letters E hm) hq hn x := by
  change P.cutKernelClass t hm qi hq hn (Layer.equiv P t hm q qi x) = _
  rw [cutKernelClass,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem cutKernelClass_left (a : Cut.Index E.g q) (ha : E.g a.val = -1)
    (x : HHSemi.Cohom P (q+1)) :
    let D := Cut.model E (minimal_letters E hm) hq
    let hP := HHSemi.presents_minimal P t hm qi coords
    targetPair D.g D.m (Finsupp.single a 1) (P.cutKernelClass t hm qi hq hn x).val =
      (P.cutKernelClass t hm qi hq hn (hP.envAlg (q+1)
        (leftIncl k R (D.proj (Finsupp.single a 1))) x)).val := by
  intro D hP
  letI := Layer.envModule P t hm q hP qi
  letI := Layer.envTower P t hm qi q hP
  have act := Layer.source P t hm qi q hP coords
  obtain ⟨y,rfl⟩ := Layer.onH_surjective P t hm qi q x
  rw [← Layer.action_eval P t hm qi q hP,cutKernelClass_onH,cutKernelClass_onH]
  exact cutKernel_left E (minimal_letters E hm) hq hn act a ha y

theorem cutKernelClass_right (a : Cut.Index E.g q) (ha : E.g a.val = -1)
    (x : HHSemi.Cohom P (q+1)) :
    let D := Cut.model E (minimal_letters E hm) hq
    let hP := HHSemi.presents_minimal P t hm qi coords
    targetPair D.g D.m (P.cutKernelClass t hm qi hq hn x).val (Finsupp.single a 1) =
      (P.cutKernelClass t hm qi hq hn (hP.envAlg (q+1)
        (rightIncl k R (MulOpposite.op (D.proj (Finsupp.single a 1)))) x)).val := by
  intro D hP
  letI := Layer.envModule P t hm q hP qi
  letI := Layer.envTower P t hm qi q hP
  have act := Layer.source P t hm qi q hP coords
  obtain ⟨y,rfl⟩ := Layer.onH_surjective P t hm qi q x
  rw [← Layer.action_eval P t hm qi q hP,cutKernelClass_onH,cutKernelClass_onH]
  exact cutKernel_right E (minimal_letters E hm) hq hn act a ha y

theorem cutKernelClass_projection (h : c-1 ≤ -1) (l : c-1+1 ≤ -1)
    (x : HHSemi.Cohom P (c-1+1)) :
    ∃ z : At.cycles (P.truncW c) (P.truncD c) (c-1+1),
      z.val = P.windowUnary t (Cut.window E (minimal_letters E hm) h)
        (P.cutKernelClass t hm qi h l x).val ∧
      (At.boundaries (P.truncW c) (P.truncD c) (c-1+1)).mkQ z =
        P.cohomologyProjection c (c-1+1) (P.semiH (c-1+1) x) := by
  obtain ⟨y,rfl⟩ := Layer.onH_surjective P t hm qi (c-1) x
  refine ⟨P.cyclesProjection c (c-1+1) (Layer.lift P t hm (c-1) y),?_,rfl⟩
  rw [cutKernelClass_onH]
  exact (P.windowLayer_unary t (Cut.window E (minimal_letters E hm) h)
    (show c ≤ c-1+1 by omega) y).symm

#print axioms cutKernelClass
#print axioms cutKernelClass_left
#print axioms cutKernelClass_right
#print axioms cutKernelClass_projection
end HigherReconstruction.HHBarMap.DGSide


