import HigherReconstruction.PaperJoins.Sec053TrueStrictAndTaylorOnSameSignedAlgebra

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)
private abbrev ptM : PUnit.{1} := PUnit.unit
private theorem pathM53 (w : List J) : (OneNativeObject.incidence J).Path ptM ptM w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (a:=a) rfl rfl ih

/-- Computing a product of true unit generators on a macro recovers that
macro's own quotient class. Empty macro = 1, in contrast with eta(empty word)=0. -/
theorem signedUnitProductReturnsMacro53
    (P : Macro (OneNativeObject.incidence J) ptM ptM) :
    productAt (Y:=signedOnePointSource53 M hm) (signedOnePointUnit53 M hm).val P =
      cls (OneNativeObject.objectwise M hm) P := by
  let H := OneNativeObject.incidence J
  let V := OneNativeObject.objectwise M hm
  let U := signedOnePointSource53 M hm
  let eta := (signedOnePointUnit53 M hm).val
  have go : ∀ (ws : List (List J)) (h : ∀ w ∈ ws, w ≠ []),
      productAt (Y:=U) eta (⟨ws,h,pathM53 ws.flatten⟩ : Macro H ptM ptM) =
        cls V (⟨ws,h,pathM53 ws.flatten⟩ : Macro H ptM ptM) := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro h
      have ne : w ≠ [] := h w List.mem_cons_self
      have tail : ∀ b ∈ ws, b ≠ [] := fun b hb => h b (List.mem_cons_of_mem _ hb)
      let A : Macro H ptM ptM := block w (pathM53 w) ne
      let B : Macro H ptM ptM := ⟨ws,tail,pathM53 ws.flatten⟩
      let C : Macro H ptM ptM := ⟨w::ws,h,pathM53 (w::ws).flatten⟩
      have hw : eta (word w) = cls V A := chosenGenerator_positive53 M hm w ne (pathM53 w)
      have hB : productAt (Y:=U) eta B = cls V B := ih tail
      have shape : paste A B = C := Subtype.ext rfl
      calc
        productAt (Y:=U) eta C =
            actualOriginalQuotPaste21 V ptM ptM ptM (eta (word w)) (productAt (Y:=U) eta B) :=
          originalSignedCobarDG_paste53 V ptM (eta (word w)) (productAt (Y:=U) eta B)
        _ = actualOriginalQuotPaste21 V ptM ptM ptM (cls V A) (cls V B) :=
          congrArg₂ (fun (x y : U.T) => actualOriginalQuotPaste21 V ptM ptM ptM x y) hw hB
        _ = cls V C := (actualRowPaste_cls39 V A B).trans
          (congrArg (fun z : Macro H ptM ptM => cls V z) shape)
  exact go P.val P.property.1

/-- Every strict morphism is recovered on the full original quotient, not just
on its H or its unary values. Here uniqueness really uses all original macros. -/
theorem signedActualLift_restrict53 (Y : AlgebraDG k)
    (g : StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d) :
    signedStrictOfActualTaylor53 M hm Y (signedActualTaylorOfStrict53 M hm Y g) = g := by
  let V := OneNativeObject.objectwise M hm
  let U := signedOnePointSource53 M hm
  let eta := (signedOnePointUnit53 M hm).val
  let p := signedActualTaylorOfStrict53 M hm Y g
  have each (P : Macro (OneNativeObject.incidence J) ptM ptM) :
      g.alg.toLinearMap (cls V P) = productAt (Y:=Y) p.val P :=
    (congrArg g.alg (signedUnitProductReturnsMacro53 M hm P).symm).trans
      (originalTaylorPost_product53 (Y:=U) (Z:=Y) eta g P).symm
  have all := originalTaylorQuotRead_unique53 (Y:=Y) M V p.val p.property
    ptM ptM g.alg.toLinearMap each
  exact StrictDG.ext (fun x => (LinearMap.congr_fun all x).symm)

/-- The ordinary, not derived, Hom equivalence. No nontrivial-target witness
and no target HomBasis is an input. The second inverse reads every Taylor word. -/
def signedActualStrictEquivTaylor53 (Y : AlgebraDG k) :
    StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d ≃
      {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} where
  toFun := signedActualTaylorOfStrict53 M hm Y
  invFun := signedStrictOfActualTaylor53 M hm Y
  left_inv := signedActualLift_restrict53 M hm Y
  right_inv p := Subtype.ext (HHBarMap.ext_word
    (originalTaylorLift_readsGenerator53 (Y:=Y) M hm p.val p.property))

theorem signedActualStrictEquiv_word53 (Y : AlgebraDG k)
    (g : StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d)
    (w : List J) :
    (signedActualStrictEquivTaylor53 M hm Y g).val (word w) =
      g.alg ((signedOnePointUnit53 M hm).val (word w)) := rfl

theorem signedActualStrictEquiv_post53 (Y Z : AlgebraDG k)
    (g : StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d)
    (h : StrictDG Y.W Y.d Z.W Z.d) (w : List J) :
    (signedActualStrictEquivTaylor53 M hm Z (g.thenMap h)).val (word w) =
      h.alg ((signedActualStrictEquivTaylor53 M hm Y g).val (word w)) := rfl

#print axioms signedActualStrictEquivTaylor53
#print axioms signedActualStrictEquiv_post53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
