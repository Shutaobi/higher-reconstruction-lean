import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorConjugateAt31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidLeafSeparation31
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The actual two three-label forgetful factors of the original
one-aerial/two-ground compact chamber. Both are invariant subtuples of
the same double. This proves the two cross-pair nondegeneracies on
each full triple, including the compact boundary, before any smooth
chart (or range equivalence) is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoTriple31 (j : Fin 2) : CF31ARRTWRetainedSubset31 0 2 := by
  refine ⟨{(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr j)},?_⟩
  fin_cases j <;> decide

private theorem cf31COneTwoTriple_conj31 (j : Fin 2) :
    (cf31COneTwoTriple31 j).val.map (cf31ARRTWDoubledConjugate31 0 2).toEmbedding =
      (cf31COneTwoTriple31 j).val := by
  fin_cases j <;> decide

def cf31COneTwoTripleUpper31 (j : Fin 2) : ↥(cf31COneTwoTriple31 j).val :=
  ⟨.inl 0,Finset.mem_insert_self _ _⟩

def cf31COneTwoTripleLower31 (j : Fin 2) : ↥(cf31COneTwoTriple31 j).val :=
  ⟨.inr (.inl 0),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

def cf31COneTwoTripleGround31 (j : Fin 2) : ↥(cf31COneTwoTriple31 j).val :=
  ⟨.inr (.inr j),Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem cf31COneTwoTriple_lowerRead31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    (w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleLower31 j) =
      bar ((w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j)) := by
  obtain ⟨h,e⟩ := cf31ARRTWInvariantFactor_conjugateAt31 (cf31COneTwoTriple31 j)
    (cf31COneTwoTriple_conj31 j) w hw (cf31COneTwoTripleUpper31 j)
  have he : (⟨cf31ARRTWDoubledConjugate31 0 2 (cf31COneTwoTripleUpper31 j).val,h⟩ :
      ↥(cf31COneTwoTriple31 j).val) = cf31COneTwoTripleLower31 j := Subtype.ext rfl
  exact (congrArg (w (cf31COneTwoTriple31 j)).val he).symm.trans e

theorem cf31COneTwoTriple_groundReal31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    ((w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j)).2 = 0 := by
  obtain ⟨h,e⟩ := cf31ARRTWInvariantFactor_conjugateAt31 (cf31COneTwoTriple31 j)
    (cf31COneTwoTriple_conj31 j) w hw (cf31COneTwoTripleGround31 j)
  have he : (⟨cf31ARRTWDoubledConjugate31 0 2 (cf31COneTwoTripleGround31 j).val,h⟩ :
      ↥(cf31COneTwoTriple31 j).val) = cf31COneTwoTripleGround31 j := Subtype.ext rfl
  have eh := (congrArg (w (cf31COneTwoTriple31 j)).val he).symm.trans e
  have e₂ : ((w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j)).2 =
      -((w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j)).2 :=
    congrArg Prod.snd eh
  linarith only [e₂]

private theorem cf31COneTwoTriple_slots31 (j : Fin 2) (i : ↥(cf31COneTwoTriple31 j).val) :
    i = cf31COneTwoTripleUpper31 j ∨
      i = cf31COneTwoTripleLower31 j ∨ i = cf31COneTwoTripleGround31 j := by
  have hi : i.val ∈ ({(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr j)} :
      Finset (CFDoubleLabels31 0 2)) := i.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hu | hl | hg
  · exact Or.inl (Subtype.ext hu)
  · exact Or.inr (Or.inl (Subtype.ext hl))
  · exact Or.inr (Or.inr (Subtype.ext hg))

theorem cf31COneTwoTriple_crossSeparation31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    (w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j) ≠
        (w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j) ∧
    (w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleLower31 j) ≠
        (w (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j) := by
  let z := w (cf31COneTwoTriple31 j)
  let p := cf31COneTwoTripleUpper31 j
  let q := cf31COneTwoTripleGround31 j
  let r := cf31COneTwoTripleLower31 j
  have hbar : z.val r = bar (z.val p) := cf31COneTwoTriple_lowerRead31 j w hw
  have hq : (z.val q).2 = 0 := cf31COneTwoTriple_groundReal31 j w hw
  have hq' : bar (z.val q) = z.val q := by
    apply Prod.ext
    · rfl
    · change -(z.val q).2 = (z.val q).2
      rw [hq,neg_zero]
  have hpq : z.val p ≠ z.val q := by
    intro e
    have er : z.val r = z.val q := hbar.trans ((congrArg bar e).trans hq')
    obtain ⟨i,hi⟩ := cf31ARRTWEllipsoid_leafSeparation31 z q
    apply hi
    rcases cf31COneTwoTriple_slots31 j i with ep | en | eq
    · exact (congrArg z.val ep).trans e
    · exact (congrArg z.val en).trans er
    · exact congrArg z.val eq
  refine ⟨hpq,?_⟩
  intro e
  apply hpq
  have ep : bar (bar (z.val p)) = z.val p := by
    apply Prod.ext
    · rfl
    · change -(-(z.val p).2) = (z.val p).2
      exact neg_neg _
  exact ep.symm.trans ((congrArg bar hbar.symm).symm.trans ((congrArg bar e).trans hq'))

#print axioms cf31COneTwoTriple_lowerRead31
#print axioms cf31COneTwoTriple_groundReal31
#print axioms cf31COneTwoTriple_crossSeparation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
