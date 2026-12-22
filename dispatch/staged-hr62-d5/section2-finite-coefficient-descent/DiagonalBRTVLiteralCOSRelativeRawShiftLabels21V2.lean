import HigherReconstruction.KRShiftRows
import HigherReconstruction.DiagonalSelectedObjectwise

/-! Reorder the *same* selected cohomology basis by its old integral
degree. The changed coefficient field is arbitrary; the two actual
matrix labels, old basis index, and suspension are not changed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

abbrev relativeRawDegreeIndex21 (n : ℤ) :=
  Σ p : Slot.{0} × Slot.{0}, S.rankIdx p.1 p.2 n

def relativeRawLabelEquiv21 : S.labels.Label ≃ Sigma (relativeRawDegreeIndex21 S) where
  toFun
    | ⟨(j,i),n,b⟩ => ⟨n,⟨(i,j),b⟩⟩
  invFun
    | ⟨n,⟨(i,j),b⟩⟩ => S.place i j n b
  left_inv := by rintro ⟨⟨j,i⟩,n,b⟩; rfl
  right_inv := by rintro ⟨n,⟨⟨i,j⟩,b⟩⟩; rfl

theorem relativeRawLabelEquiv_degree21 (a : S.labels.Label) :
    susp (relativeRawDegreeIndex21 S) (relativeRawLabelEquiv21 S a) =
      S.labels.degree a := by
  rcases a with ⟨⟨j,i⟩,n,b⟩
  rfl

def relativeRawLetter21 (i j : Slot.{0}) (n : ℤ) (b : S.rankIdx i j n) :
    Sigma (relativeRawDegreeIndex21 S) :=
  relativeRawLabelEquiv21 S (S.place i j n b)

theorem relativeRawLetter_read21 (i j : Slot.{0}) (n : ℤ) (b : S.rankIdx i j n) :
    (relativeRawLabelEquiv21 S).symm (relativeRawLetter21 S i j n b) =
      S.place i j n b :=
  (relativeRawLabelEquiv21 S).symm_apply_apply _

theorem relativeRawLetter_noUnit21 (i j : Slot.{0}) (hne : i ≠ j)
    (n : ℤ) (b : S.rankIdx i j n) (z : Slot.{0}) :
    relativeRawLetter21 S i j n b ≠ relativeRawLabelEquiv21 S (S.unitLabel z) := by
  intro h
  have h' : S.place i j n b = S.unitLabel z := (relativeRawLabelEquiv21 S).injective h
  have hi : i = z := congrArg S.matrixIncidence.source h'
  have hj : j = z := congrArg S.matrixIncidence.target h'
  exact hne (hi.trans hj.symm)

def relativeRawOps21 (m : Ops K S.labels.Label) :
    Ops K (Sigma (relativeRawDegreeIndex21 S)) :=
  fun w => Finsupp.mapDomain (relativeRawLabelEquiv21 S)
    (m (w.map (relativeRawLabelEquiv21 S).symm))

theorem relativeRawOps_unary21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (a : Sigma (relativeRawDegreeIndex21 S)) :
    relativeRawOps21 S m [a] = 0 := by
  change Finsupp.mapDomain (relativeRawLabelEquiv21 S)
    (m [(relativeRawLabelEquiv21 S).symm a]) = 0
  rw [st.minimal.unary, Finsupp.mapDomain_zero]

#print axioms relativeRawLabelEquiv_degree21
#print axioms relativeRawLetter_read21
#print axioms relativeRawLetter_noUnit21
#print axioms relativeRawOps_unary21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
