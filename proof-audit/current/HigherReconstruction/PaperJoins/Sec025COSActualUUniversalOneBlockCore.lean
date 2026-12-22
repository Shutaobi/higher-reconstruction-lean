import HigherReconstruction.PaperJoins.Sec025COSTrueVertexCoproductTwoReads
import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! The concrete h-linear one-block map underlying the universal
cobar twisting cochain, projected to the specified two-relation
quotient. It is NOT a chain map on its own. No packed target DG
category, quasi-isomorphism, or project-wide COS assumption here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def actualCOSUniversalOneBlock21 (W : Objectwise H g u m) (i j : O) :
    ActualPositiveHom21 k H i j →ₗ[k] ((Macro H i j →₀ k) ⧸ unitSpan W i j) :=
  Finsupp.linearCombination k fun w : OriginalPositivePath21 H i j =>
    cls W (block w.val w.property.1 w.property.2)

theorem actualCOSUniversalOneBlock_atom21 (W : Objectwise H g u m) {i j : O}
    (w : OriginalPositivePath21 H i j) (c : k) :
    actualCOSUniversalOneBlock21 W i j (Finsupp.single w c) =
      c • cls W (block w.val w.property.1 w.property.2) := by
  rw [actualCOSUniversalOneBlock21, Finsupp.linearCombination_single]

theorem actualCOSUniversalOneBlock_unit21 (W : Objectwise H g u m) (i : O) :
    let a := W.corner_unit i
    let w : OriginalPositivePath21 H i i :=
      ⟨[a.val],.cons a.property.1 a.property.2 (.nil i),List.cons_ne_nil _ _⟩
    actualCOSUniversalOneBlock21 W i i (Finsupp.single w 1) = cls W (empty H i) := by
  dsimp only
  rw [actualCOSUniversalOneBlock_atom21,one_smul]
  exact eta_is_local_empty W i

/-- Arbitrary arity/vertex, not just a mixed triple. It is the class
of the ONE block that vanishes; nothing says its deconcatenation or
the full cofree functor vanishes on the same positive word. -/
theorem actualCOSUniversalOneBlock_longMarked21 (W : Objectwise H g u m) {i j : O}
    (w : OriginalPositivePath21 H i j) (long : 2 ≤ w.val.length)
    (v : O) (hit : u v ∈ w.val) :
    actualCOSUniversalOneBlock21 W i j (Finsupp.single w 1) = 0 := by
  let B := block w.val w.property.1 w.property.2
  have keep : paste (paste (empty H i) B) (empty H j) = B :=
    Subtype.ext (List.append_nil B.val)
  have rel : Finsupp.single (paste (paste (empty H i) B) (empty H j)) (1:k) ∈ unitSpan W i j :=
    Submodule.subset_span (Rel.marked (W:=W) i j (empty H i) (empty H j)
      w.val w.property.1 w.property.2 long v hit)
  rw [keep] at rel
  rw [actualCOSUniversalOneBlock_atom21,one_smul]
  change (unitSpan W i j).mkQ (Finsupp.single B (1:k)) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr rel

#print axioms actualCOSUniversalOneBlock_atom21
#print axioms actualCOSUniversalOneBlock_unit21
#print axioms actualCOSUniversalOneBlock_longMarked21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end