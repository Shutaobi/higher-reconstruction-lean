import HigherReconstruction.HHBarUnfoldLaws
import HigherReconstruction.HHBarUnfoldUnary
import HigherReconstruction.HHBarUnfoldPeriod
import HigherReconstruction.HHBarUnfoldBinary
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-!
## Unfolding a supplied parity-graded isomorphism

No classification or existence theorem is postulated inside this module.
It applies to an actual chain identity in the suspended convention and a
bijective first coefficient. Only the source square is needed.
-/

variable {m : List A → Letters k A} {r : List B → Letters k B} {f : List A → Letters k B}

def Parity.equiv (hf : Parity g h 0 f) (d : Bool) (iso : Function.Bijective (unary f)) :
    Words k (A × ℤ) ≃ₗ[k] Words k (B × ℤ) :=
  inverseIso (lift d g h 0 f) (LinearEquiv.ofBijective _ (hf.bij d iso))
    (fun x => (unary_single _ x).symm)

theorem Parity.isomorphism (hf : Parity g h 0 f) (hm : Parity g g 1 m)
    (hr : Parity h h 1 r) (d : Bool) (iso : Function.Bijective (unary f))
    (sq : (insertionBar g m).comp (insertionBar g m) = 0)
    (comm : (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f)) :
    let e := hf.equiv d iso
    let b := insertionBar (wt d g) (lift d g g 1 m)
    let b' := insertionBar (wt d h) (lift d h h 1 r)
    b.comp b = 0 ∧ b'.comp b' = 0 ∧
    e.toLinearMap = expand (lift d g h 0 f) ∧ Coal e.toLinearMap ∧ Coal e.symm.toLinearMap ∧
    e 1 = 1 ∧ e.symm 1 = 1 ∧
    (∀ j, (project (wt d h) j).comp e.toLinearMap = e.toLinearMap.comp (project (wt d g) j)) ∧
    (∀ j y, project (wt d g) j (e.symm y) = e.symm (project (wt d h) j y)) ∧
    e.toLinearMap.comp b = b'.comp e.toLinearMap ∧ ∀ y, b (e.symm y) = e.symm (b' y) := by
  let e := hf.equiv d iso
  let b := insertionBar (wt d g) (lift d g g 1 m)
  let b' := insertionBar (wt d h) (lift d h h 1 r)
  have chain : e.toLinearMap.comp b = b'.comp e.toLinearMap := hf.chain hm hr d comm
  have src : b.comp b = 0 := hm.square d sq
  have tgt : b'.comp b' = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have ht (z) : b' (e z) = e (b z) := (LinearMap.congr_fun chain z).symm
    rw [LinearMap.comp_apply, ht, ht, show b (b x) = 0 from LinearMap.congr_fun src x,
      map_zero, LinearMap.zero_apply]
  refine ⟨src,tgt,rfl,expand_is_coalgebra _,?_,expand_empty _,?_,
    expand_commutes_project _ _ _ (hf.grade d),?_,chain,?_⟩
  · apply LinearMap.ext
    intro y
    exact inverse_is_coalgebra _ _ _ y
  · exact inverse_coaugmentation _ _ _
  · exact inverse_commutes_project _ _ _ (hf.grade d) _ _
  · intro y
    apply e.injective
    exact (LinearMap.congr_fun chain (e.symm y)).trans
      (by
        change b' (e (e.symm y)) = e (e.symm (b' y))
        rw [e.apply_symm_apply, e.apply_symm_apply])

#print axioms Parity.isomorphism
#print axioms Parity.balanced
#print axioms Unital.extend
end HigherReconstruction.Characteristic.Unfold
