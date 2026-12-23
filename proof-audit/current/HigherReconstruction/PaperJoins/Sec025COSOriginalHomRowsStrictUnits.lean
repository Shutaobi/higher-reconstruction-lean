import HigherReconstruction.PaperJoins.Sec025OriginalCobarDGCategory
import HigherReconstruction.PaperJoins.Sec025COSTrueUniversalOneBlockAllCutPhysicalR
import HigherReconstruction.PaperJoins.Sec025COSActualUUniversalOneBlockCore

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open PointRecovery.Morita Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- In the actual U category the coordinate identification used by the universal
all-cuts map is the identity, not additional input. -/
def originalCobarHomChart21 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    (actualUQuotPiece21 W i j n : Type) ≃ₗ[k]
      cell (originalCobarDGCategory21 W) (fun a : O => ULift.up a) i j n := LinearEquiv.refl k _

def originalCobarUniversalPhysical21 (W : Objectwise H g u m) :
    PhysicalPositiveRho21 k H (originalCobarChosenGrid21 W).inc :=
  actualUAllCutPhysicalRho21 W (originalCobarChosenGrid21 W) (originalCobarHomChart21 W)

/-- The universal twisting cochain itself, on the actual objects and Hom
spaces used by the submitted COSmany consumer. No free parameter C,X,η. -/
def originalCobarHomRows21 (W : Objectwise H g u m) :
    HomRows H g (originalCobarDGCategory21 W) (fun a : O => ULift.up a) :=
  fun w _ _ hp hn => actualUOneBlockInDegree21 W w hp hn

theorem originalCobarHomRows_strictUnit21 (W : Objectwise H g u m) (i : O) :
    encode (originalCobarChosenGrid21 W) (originalCobarHomRows21 W) [u i] =
      (originalCobarChosenGrid21 W).put i i 0 ((originalCobarDGCategory21 W).dg.id (ULift.up i)) := by
  let D := originalCobarChosenGrid21 W
  let f := originalCobarHomRows21 W
  have hp : H.Path i i [u i] := .cons (W.unit_src i) (W.unit_tgt i) (.nil i)
  have ne : [u i] ≠ [] := List.cons_ne_nil _ _
  have hn : degree g [u i]+1=0 := by
    have gu := W.unit_degree i
    change g (u i)+0+1=0
    omega
  have put_congr {n l : ℤ} (eq : n=l)
      (a : cell (originalCobarDGCategory21 W) (fun x : O => ULift.up x) i i n)
      (b : cell (originalCobarDGCategory21 W) (fun x : O => ULift.up x) i i l)
      (same : a.val=b.val) : D.put i i n a = D.put i i l b := by
    subst l
    exact congrArg (D.put i i n) (Subtype.ext same)
  exact (encode_on D f hp ne).trans (put_congr hn _ _ (eta_is_local_empty W i))

/-- In a higher component a long block containing a unit vanishes in the
original relation quotient, not the whole cofree bar value on that word. -/
theorem originalCobarHomRows_higher21 (W : Objectwise H g u m) (w : List A) (i j : O)
    (hp : H.Path i j w) (ne : w ≠ []) (hit : ∃ x, u x ∈ w) (nr : w.length ≠ 1) :
    originalCobarHomRows21 W w i j hp ne = 0 := by
  obtain ⟨v,hv⟩ := hit
  have pos := List.length_pos_iff.mpr ne
  have h := actualCOSUniversalOneBlock_longMarked21 W (⟨w,hp,ne⟩ : OriginalPositivePath21 H i j)
    (show 2 ≤ w.length by omega) v hv
  rw [actualCOSUniversalOneBlock_atom21,one_smul] at h
  exact Subtype.ext h

#print axioms originalCobarUniversalPhysical21
#print axioms originalCobarHomRows_strictUnit21
#print axioms originalCobarHomRows_higher21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
