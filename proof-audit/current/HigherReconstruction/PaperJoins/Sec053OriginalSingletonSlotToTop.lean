import HigherReconstruction.PaperJoins.Sec025OriginalCobarFirstMapLiteralInclusion
import HigherReconstruction.PaperJoins.Sec053SameModelOneObjectPositiveRows
import HigherReconstruction.HHPrimitiveSigns

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectSourceSlot

open BarTriangular HHBarMap Characteristic.Unfold DiagonalTower
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
private abbrev o : PUnit.{1} := PUnit.unit

/-- Forget the two tautological endpoint proofs, retaining the very same letter. -/
def slotLabel53 (g : J → ℤ) (q : ℤ) :
    PhysicalSourceSlot21 (OneNativeObject.incidence J) g o o (q+1) ≃ {a : J // g a=q} where
  toFun a := ⟨a.val.val, (show g a.val.val = (q+1)-1 from a.property).trans (add_sub_cancel_right q 1)⟩
  invFun a := ⟨⟨a.val,rfl,rfl⟩, a.property.trans (add_sub_cancel_right q 1).symm⟩
  left_inv a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv a := Subtype.ext rfl

/-- Suspended Top(q) is the actual degree-(q+1) zeroCode space, with no change
of basis. This orientation is the one needed in the diagram for COS.classes. -/
def sourceSlotToTop53 (k : Type) [Field k] (g : J → ℤ) (q : ℤ) :
    (zeroCode k (labels (OneNativeObject.incidence J) g o o)).X (q+1) ≃ₗ[k] Top k g q :=
  (originalCOSHomCoordinates21 k (OneNativeObject.incidence J) g o o (q+1)).trans
    ((Finsupp.domLCongr (slotLabel53 g q)).trans
      (Finsupp.supportedEquivFinsupp (R:=k) (M:=k) {a : J | g a=q}).symm)

theorem sourceSlotToTop_single53 (g : J → ℤ) (q : ℤ)
    (a : PhysicalSourceSlot21 (OneNativeObject.incidence J) g o o (q+1)) (c : k) :
    out k g q ((sourceSlotToTop53 k g q)
      ((originalCOSHomCoordinates21 k (OneNativeObject.incidence J) g o o (q+1)).symm (Finsupp.single a c))) =
      Finsupp.single a.val.val c := by
  let e := originalCOSHomCoordinates21 k (OneNativeObject.incidence J) g o o (q+1)
  change (((Finsupp.supportedEquivFinsupp (R:=k) (M:=k) {a : J | g a=q}).symm
    ((Finsupp.domLCongr (slotLabel53 g q) : _ ≃ₗ[k] _) (e (e.symm (Finsupp.single a c))))).val) = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single (R:=k) _ (slotLabel53 g q a) c

variable (M : Model k J R) (hm : ∀ a, M.m [a]=0)
private abbrev V := OneNativeObject.objectwise M hm

/-- A basis-free linear combination of actual unary *blocks* on Top.
It will agree with the already chosen row evaluated on letter(out x). -/
def physicalOne53 (a : J) :=
  cls (V M hm) (block [a] (show (OneNativeObject.incidence J).Path o o [a] from
    .cons (a:=a) rfl rfl (.nil o)) (List.cons_ne_nil _ _))

def physicalTopRead53 (q : ℤ) :=
  (Finsupp.linearCombination k (physicalOne53 M hm)).comp (out k M.g q)

/-- Commuting representative square for ALL source coordinates. The
top arrow is the previous actual firstMap, not an arbitrary unary isomorphism. -/
theorem nativeFirst_eq_actualTopRead53 (q : ℤ) :
    (originalCobarSlice21 (V M hm) o o (q+1)).subtype.comp
      (firstMap (originalCobarChosenGrid21 (V M hm)) (originalCobarHomRows21 (V M hm)) o o (q+1)) =
        (physicalTopRead53 M hm q).comp (sourceSlotToTop53 k M.g q).toLinearMap := by
  let e := originalCOSHomCoordinates21 k (OneNativeObject.incidence J) M.g o o (q+1)
  let L := (originalCobarSlice21 (V M hm) o o (q+1)).subtype.comp
    (firstMap (originalCobarChosenGrid21 (V M hm)) (originalCobarHomRows21 (V M hm)) o o (q+1))
  let F := (physicalTopRead53 M hm q).comp (sourceSlotToTop53 k M.g q).toLinearMap
  have onOne (a : PhysicalSourceSlot21 (OneNativeObject.incidence J) M.g o o (q+1)) :
      L (e.symm (Finsupp.single a (1:k))) = F (e.symm (Finsupp.single a (1:k))) := by
    have left : L (e.symm (Finsupp.single a (1:k))) = physicalOne53 M hm a.val.val := by
      change (firstMap (originalCobarChosenGrid21 (V M hm)) (originalCobarHomRows21 (V M hm))
        o o (q+1) (e.symm (Finsupp.single a (1:k)))).val = _
      rw [originalCobarFirstMap_eq_inclusion21]
      change (Finsupp.linearCombination k (originalCobarUnaryAtom21 (V M hm) o o (q+1))
        (e (e.symm (Finsupp.single a 1)))).val = _
      rw [LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul]
      rfl
    apply left.trans
    change physicalOne53 M hm a.val.val = Finsupp.linearCombination k (physicalOne53 M hm)
      (out k M.g q (sourceSlotToTop53 k M.g q (e.symm (Finsupp.single a 1))))
    rw [sourceSlotToTop_single53, Finsupp.linearCombination_single, one_smul]
  have h : L.comp e.symm.toLinearMap = F.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have scale : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    rw [scale, map_smul, map_smul]
    exact congrArg (fun z => c • z) (onOne a)
  apply LinearMap.ext
  intro x
  exact (congrArg L (e.symm_apply_apply x)).symm.trans
    ((DFunLike.congr_fun h (e x)).trans (congrArg F (e.symm_apply_apply x)))

#print axioms sourceSlotToTop53
#print axioms sourceSlotToTop_single53
#print axioms nativeFirst_eq_actualTopRead53
end HigherReconstruction.HHPrimitive.COS.OneObjectSourceSlot
end
