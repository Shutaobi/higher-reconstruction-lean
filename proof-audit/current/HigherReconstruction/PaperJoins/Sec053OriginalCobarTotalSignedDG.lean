import HigherReconstruction.PaperJoins.Sec053SameOriginalCobarIntegerSlicesInternal
import HigherReconstruction.HHCOSInput

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J O : Type} [Field k] {H : Incidence J O} {g : J → ℤ} {u : O → J} {m : Ops k J}

/-- No new completion: one original endomorphism space, with its native addition. -/
abbrev originalEndQuotient53 (V : Objectwise H g u m) (o : O) :=
  (Macro H o o →₀ k) ⧸ unitSpan V o o

private abbrev cornerRing (V : Objectwise H g u m) (o : O) : Ring (originalEndQuotient53 V o) where
  __ := (inferInstance : AddCommGroup (originalEndQuotient53 V o))
  one := cls V (empty H o)
  mul x y := actualOriginalQuotPaste21 V o o o x y
  one_mul x := (actualOriginalQuotPaste_vertex_id21 V x).1
  mul_one x := (actualOriginalQuotPaste_vertex_id21 V x).2
  mul_assoc x y z := actualOriginalQuotPaste_assoc21 V x y z
  left_distrib x y z := (actualOriginalQuotPaste21 V o o o x).map_add y z
  right_distrib x y z := LinearMap.congr_fun ((actualOriginalQuotPaste21 V o o o).map_add x y) z
  mul_zero x := (actualOriginalQuotPaste21 V o o o x).map_zero
  zero_mul x := LinearMap.congr_fun (actualOriginalQuotPaste21 V o o o).map_zero x

private abbrev cornerAlg (V : Objectwise H g u m) (o : O) :
    letI : Ring (originalEndQuotient53 V o) := cornerRing V o
    Algebra k (originalEndQuotient53 V o) := by
  letI : Ring (originalEndQuotient53 V o) := cornerRing V o
  exact Algebra.ofModule
    (fun c x y => LinearMap.congr_fun ((actualOriginalQuotPaste21 V o o o).map_smul c x) y)
    (fun c x y => (actualOriginalQuotPaste21 V o o o x).map_smul c y)

/-- The auxiliary algebra for §5 uses the *same* one-object unit quotient,
the *same* paste, and the *same* integer pieces. Its differential has the
Taylor convention −q. This does not modify the original Peiffer dg algebra. -/
def originalSignedCobarDG53 (V : Objectwise H g u m) (o : O) : AlgebraDG k := by
  letI : Ring (originalEndQuotient53 V o) := cornerRing V o
  letI : Algebra k (originalEndQuotient53 V o) := cornerAlg V o
  let q := originalCobarQuotD21 V o o
  let U := actualOriginalQuotPaste21 V o o o
  refine { T := originalEndQuotient53 V o, W := originalCobarSlice21 V o o, d := -q, valid := ?_ }
  refine ⟨originalQuotientSlices_internal53 V o o, originalCobarEmpty_mem21 V o,
    ?_, ?_, ?_, ?_⟩
  · intro i j x y hx hy
    exact originalCobarQuotPaste_mem21 V o o o i j hx hy
  · intro i x hx
    exact (originalCobarSlice21 V o o (i+1)).neg_mem ((originalCobarQuotD_certificate21 V o o).2.2.2 i x hx)
  · intro x
    change -(q (-(q x))) = 0
    rw [map_neg, neg_neg]
    exact LinearMap.congr_fun (originalCobarQuotD_certificate21 V o o).2.2.1 x
  · intro i x hx y
    change -(q (U x y)) = U (-(q x)) y + _root_.HigherReconstruction.BarCoderivation.koszulSign k i • (U x (-(q y)))
    have deriv : q (U x y) = U (q x) y + _root_.HigherReconstruction.BarCoderivation.koszulSign k i • (U x (q y)) :=
      originalCobarQuotD_signedPaste21 V o o o i x y hx
    simp only [deriv, neg_add, map_neg, LinearMap.neg_apply, smul_neg]

theorem originalSignedCobarDG_d53 (V : Objectwise H g u m) (o : O) (x : originalEndQuotient53 V o) :
    (originalSignedCobarDG53 V o).d x = -(originalCobarQuotD21 V o o x) := rfl

theorem originalSignedCobarDG_paste53 (V : Objectwise H g u m) (o : O)
    (x y : (originalSignedCobarDG53 V o).T) :
    x*y = actualOriginalQuotPaste21 V o o o x y := rfl

#print axioms originalSignedCobarDG53
#print axioms originalSignedCobarDG_d53
#print axioms originalSignedCobarDG_paste53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end