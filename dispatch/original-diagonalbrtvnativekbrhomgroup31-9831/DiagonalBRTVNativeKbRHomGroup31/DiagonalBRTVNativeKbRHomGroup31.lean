import HigherReconstruction.DiagonalBRTVNativeKbRQuotientHomEquiv31
import HigherReconstruction.DiagonalBRTVNativeKbRQuotientClassSum31
import Mathlib.Algebra.Group.TransferInstance

/-! Transport the quotient's additive group onto each existing
native K^b Hom. The readback on Q f and Q g is the checked literal
chain sum, not an independently imposed addition. No category
composition law is asserted here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u

def actualNativeKbRHomGroup31 (R : Type u) [CommRing R] :
    ∀ X Y : Kbounded R, AddCommGroup (X ⟶ Y)
  | ⟨A⟩, ⟨B⟩ => (actualNativeKbRHomQuotientEquiv31 A B).addCommGroup

variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

theorem actualNativeKbRHomGroup_add_read31
    (x y : (chainToKb R).obj A ⟶ (chainToKb R).obj B) :
    letI := actualNativeKbRHomGroup31 R ((chainToKb R).obj A) ((chainToKb R).obj B)
    x + y = (actualNativeKbRHomQuotientEquiv31 A B).symm
      (actualNativeKbRHomQuotientEquiv31 A B x + actualNativeKbRHomQuotientEquiv31 A B y) := rfl

theorem actualNativeKbRHomGroup_rep_add31 (f g : A ⟶ B) :
    letI := actualNativeKbRHomGroup31 R ((chainToKb R).obj A) ((chainToKb R).obj B)
    (chainToKb R).map f + (chainToKb R).map g =
      (chainToKb R).map (actualNativeBoundedChainAdd31 f g) := by
  let e := actualNativeKbRHomQuotientEquiv31 A B
  change e.symm (e ((chainToKb R).map f) + e ((chainToKb R).map g)) =
    (chainToKb R).map (actualNativeBoundedChainAdd31 f g)
  apply e.injective
  calc
    _ = e ((chainToKb R).map f) + e ((chainToKb R).map g) := e.apply_symm_apply _
    _ = actualNativeKbRClassOfChain31 f + actualNativeKbRClassOfChain31 g :=
      congrArg₂ (fun x y : actualNativeKbRHomQuotient31 A B => x + y)
        (actualNativeKbRHomQuotientEquiv_map31 f) (actualNativeKbRHomQuotientEquiv_map31 g)
    _ = actualNativeKbRClassOfChain31 (actualNativeBoundedChainAdd31 f g) :=
      (actualNativeKbRClassOfChain_add31 f g).symm
    _ = _ := (actualNativeKbRHomQuotientEquiv_map31 (actualNativeBoundedChainAdd31 f g)).symm

#print axioms actualNativeKbRHomGroup31
#print axioms actualNativeKbRHomGroup_add_read31
#print axioms actualNativeKbRHomGroup_rep_add31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
