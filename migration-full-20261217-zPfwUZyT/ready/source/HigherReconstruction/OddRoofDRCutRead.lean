import HigherReconstruction.OddRoofDRCutFactor

/-! Literal path through the two halves of a cut.  These are the actual
slot indices used by Collector.term, before applying its Taylor entries. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped Classical
variable {n l r : ℕ}

theorem unfold_join_left (s : Sides n l r) (j : Fin l)
    (u : Fin (sizes (joinCut s) (Fin.castAdd r j))) :
    unfoldCut (joinCut s) ⟨Fin.castAdd r j,u⟩ =
      finCongr s.total (Fin.castAdd s.b
        (unfoldCut s.left ⟨j,Fin.cast (joined_left s j) u⟩)) := by
  apply Fin.ext
  simp only [unfoldCut,Equiv.trans_apply,finCongr_apply,Fin.coe_cast,
    Fin.coe_castAdd,finSigmaFinEquiv_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : Fin.castLE (Fin.castAdd r j).is_lt.le i =
      Fin.castAdd r (Fin.castLE j.is_lt.le i) := Fin.ext rfl
  rw [e,joined_left]

theorem unfold_join_right (s : Sides n l r) (j : Fin r)
    (u : Fin (sizes (joinCut s) (Fin.natAdd l j))) :
    unfoldCut (joinCut s) ⟨Fin.natAdd l j,u⟩ =
      finCongr s.total (Fin.natAdd s.a
        (unfoldCut s.right ⟨j,Fin.cast (joined_right s j) u⟩)) := by
  apply Fin.ext
  simp only [unfoldCut,Equiv.trans_apply,finCongr_apply,Fin.coe_cast,
    Fin.coe_natAdd,finSigmaFinEquiv_apply]
  rw [Fin.sum_univ_add]
  have hl : (∑ i : Fin l, sizes (joinCut s)
      (Fin.castLE (Fin.natAdd l j).is_lt.le (Fin.castAdd j.val i))) = s.a := by
    trans ∑ i : Fin l, sizes s.left i
    · apply sum_congr rfl
      intro i _
      have e : Fin.castLE (Fin.natAdd l j).is_lt.le (Fin.castAdd j.val i) =
          Fin.castAdd r i := Fin.ext rfl
      rw [e,joined_left]
    · exact s.left.property.2
  have hr : (∑ i : Fin j.val, sizes (joinCut s)
      (Fin.castLE (Fin.natAdd l j).is_lt.le (Fin.natAdd l i))) =
        ∑ i : Fin j.val, sizes s.right (Fin.castLE j.is_lt.le i) := by
    apply sum_congr rfl
    intro i _
    have e : Fin.castLE (Fin.natAdd l j).is_lt.le (Fin.natAdd l i) =
        Fin.natAdd l (Fin.castLE j.is_lt.le i) := Fin.ext rfl
    rw [e,joined_right]
  rw [hl,hr]
  omega

def leftIndex (s : Sides n l r) (t : Slice.Pieces s.a s.b) (i : Fin s.a) : Fin n :=
  finCongr s.total (t.1.val (Fin.castAdd s.b i))

def rightIndex (s : Sides n l r) (t : Slice.Pieces s.a s.b) (i : Fin s.b) : Fin n :=
  finCongr s.total (t.1.val (Fin.natAdd s.a i))

theorem read_join_left (s : Sides n l r) (t : Slice.Pieces s.a s.b) (j : Fin l)
    (u : Fin (sizes (joinCut s) (Fin.castAdd r j))) :
    readIndex (joinCut s) (permFactor s t) ⟨Fin.castAdd r j,u⟩ =
      leftIndex s t (readIndex s.left t.2.1 ⟨j,Fin.cast (joined_left s j) u⟩) := by
  simp only [readIndex,Equiv.trans_apply]
  rw [unfold_join_left]
  change (((finCongr s.total).permCongr (t.1.val * Slice.join t.2.1 t.2.2))
      (finCongr s.total (Fin.castAdd s.b (unfoldCut s.left ⟨j,Fin.cast (joined_left s j) u⟩)))) = _
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.Perm.mul_apply,Slice.front]
  rfl

theorem read_join_right (s : Sides n l r) (t : Slice.Pieces s.a s.b) (j : Fin r)
    (u : Fin (sizes (joinCut s) (Fin.natAdd l j))) :
    readIndex (joinCut s) (permFactor s t) ⟨Fin.natAdd l j,u⟩ =
      rightIndex s t (readIndex s.right t.2.2 ⟨j,Fin.cast (joined_right s j) u⟩) := by
  simp only [readIndex,Equiv.trans_apply]
  rw [unfold_join_right]
  change (((finCongr s.total).permCongr (t.1.val * Slice.join t.2.1 t.2.2))
      (finCongr s.total (Fin.natAdd s.a (unfoldCut s.right ⟨j,Fin.cast (joined_right s j) u⟩)))) = _
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.Perm.mul_apply,Slice.back]
  rfl

#print axioms unfold_join_left
#print axioms unfold_join_right
#print axioms read_join_left
#print axioms read_join_right
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
