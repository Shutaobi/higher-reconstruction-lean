import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient
import HigherReconstruction.PaperJoins.Sec025COSActualDJMarkedTripleRaw

/-! Actual differential of the marked mixed block, with an explicit witness
in the fixed-endpoint span. Helpers below read a genuine basis atom and block. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem bareLinear_atom21 {J : ℤ → Type} (e : A → Sigma J) {s t : O}
    (p : Macro H s t) : bareLinear k e s t (Finsupp.single p 1) = bareRead k e p :=
  (Finsupp.linearCombination_single (v:=fun z : Macro H s t => bareRead k e z) k 1 p).trans
    (one_smul _ _)

theorem bareRead_block21 {J : ℤ → Type} (e : A → Sigma J) {s t : O}
    (v : List A) (hp : H.Path s t v) (ne : v ≠ []) :
    bareRead k e (block v hp ne) = bareCobOneBlock21 k (v.map e) := mul_one _

theorem actual_dJ_original_mixed_triple21 (W : Objectwise H g u m) {i j l : O}
    (a : HomLabel H i j) (b : HomLabel H j l) :
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma (fun n : ℤ => {v : A // g v=n-1})) :=
      fun v => Finsupp.mapDomain e (m (v.map e.symm))
    rawCobDifferential21 M (bareRead k e (markedTriple W a b)) ∈
      (unitSpan W i l).map (bareLinear k e i l) := by
  classical
  let J := fun n : ℤ => {v : A // g v=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let c := fun L : List (Sigma J) => koszulSign k (degree (susp J) L + 1 - 1)
  have hzb : H.Path j l [u j,b.val] :=
    .cons (W.unit_src j) (W.unit_tgt j) (.cons b.property.1 b.property.2 (.nil l))
  have haz : H.Path i j [a.val,u j] :=
    .cons a.property.1 a.property.2 (.cons (W.unit_src j) (W.unit_tgt j) (.nil j))
  let P := paste (arrow a) (block [u j,b.val] hzb (by simp))
  let T := paste (block [a.val,u j] haz (by simp)) (arrow b)
  have hp : Finsupp.single P (1 : k) ∈ unitSpan W i l :=
    Submodule.subset_span (Rel.marked (W:=W) j l (arrow a) (empty H l)
      [u j,b.val] hzb (by simp) (by change (2 : ℕ) ≤ 2; decide) j (by simp))
  have ht : Finsupp.single T (1 : k) ∈ unitSpan W i l :=
    Submodule.subset_span (Rel.marked (W:=W) i j (empty H i) (arrow b)
      [a.val,u j] haz (by simp) (by change (2 : ℕ) ≤ 2; decide) j (by simp))
  have dx : rawCobDifferential21 M (bareRead k e (markedTriple W a b)) =
      -(c [e a.val] • bareRead k e P + c [e a.val,e (u j)] • bareRead k e T) := by
    simpa only [markedTriple,arrow,P,T,bareRead_paste,bareRead_block21,List.map_cons,List.map_nil]
      using (originalCOS_three_mark_signed_raw21 W a b)
  change rawCobDifferential21 M (bareRead k e (markedTriple W a b)) ∈
    (unitSpan W i l).map (bareLinear k e i l)
  refine ⟨-(c [e a.val] • Finsupp.single P 1 + c [e a.val,e (u j)] • Finsupp.single T 1),
    (unitSpan W i l).neg_mem ((unitSpan W i l).add_mem
      ((unitSpan W i l).smul_mem _ hp) ((unitSpan W i l).smul_mem _ ht)),?_⟩
  rw [dx]
  simp only [map_neg,map_add,map_smul,bareLinear_atom21]

#print axioms actual_dJ_original_mixed_triple21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
