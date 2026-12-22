import HigherReconstruction.HHBarCharBiMiddleDifferential
import HigherReconstruction.HHBarCharBiTopSliceDifferential
import HigherReconstruction.HHBarCharBiLengthGraded

/-! The fixed-length middle and actual top quotient as cochain complexes
in the same original cohomological grading. The top degree uses the
two outside suspensions (q-2), just as the existing bar does. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap DiagonalTower

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def actualMiddlePiece (k : Type*) [Field k] (g : A → ℤ) (n : ℕ) (q : ℤ) : Submodule k (V k A) :=
  exactLengthWords k A n ⊓ Homogeneous k g q

def actualMiddleComplex (n : ℕ) : Cochain.{_,_} k where
  X q := actualMiddlePiece k g n q
  d q := ((lengthPick n).comp (D.b.comp (actualMiddlePiece k g n q).subtype)).codRestrict
    (actualMiddlePiece k g n (q+1)) (by
      intro x
      have hg : D.b x.val ∈ Supported k (fun w : List A => degree g w = q+1) :=
        D.form.grade x.property.2
      exact ⟨lengthPick_supported n (D.b x.val),
        (lengthPick_preservesSupport n hg :
          lengthPick n (D.b x.val) ∈ Supported k (fun w : List A => degree g w = q+1))⟩)
  dd _ x := by
    apply Subtype.ext
    have h : lengthPick n (D.b (lengthPick n (D.b x.val))) = (0 : V k A) :=
      congrArg (fun z : ↥(exactLengthWords k A n) => z.val)
        (actualMiddleD_sq D n ⟨x.val,x.property.1⟩)
    exact h

theorem actualMiddleComplex_d_val (n : ℕ) (q : ℤ) (x : (actualMiddleComplex D n).X q) :
    ((actualMiddleComplex D n).d q x).val = lengthPick n (D.b x.val) := rfl

def actualTopLengthPiece (k : Type*) [Field k] (g : A → ℤ) (n : ℕ) (q : ℤ) : Submodule k (V k A) :=
  exactLengthWords k A (n+2) ⊓ Homogeneous k g (q-2)

def actualTopLengthComplex (n : ℕ) : Cochain.{_,_} k where
  X q := actualTopLengthPiece k g n q
  d q := ((lengthPick (n+2)).comp ((bd D).comp (actualTopLengthPiece k g n q).subtype)).codRestrict
    (actualTopLengthPiece k g n (q+1)) (by
      intro x
      have hl : x.val ∈ AtLeast k A 2 :=
        supported_imp (P := fun w : List A => w.length=n+2) x.property.1 (by intro w h; omega)
      let z : (bar D).X q := ⟨x.val,⟨hl,x.property.2⟩⟩
      have hp : bd D x.val ∈ piece k g (q+1) := ((bar D).d q z).property
      exact ⟨lengthPick_supported (n+2) (bd D x.val),(lengthPick_preservesPiece (n+2) hp).2⟩)
  dd _ x := by
    apply Subtype.ext
    have h : lengthPick (n+2) (bd D (lengthPick (n+2) (bd D x.val))) = (0 : V k A) :=
      congrArg (fun z : ↥(exactLengthWords k A (n+2)) => z.val)
        (actualTopLengthD_sq D n ⟨x.val,x.property.1⟩)
    exact h

theorem actualTopLengthComplex_d_val (n : ℕ) (q : ℤ) (x : (actualTopLengthComplex D n).X q) :
    ((actualTopLengthComplex D n).d q x).val = lengthPick (n+2) (bd D x.val) := rfl

#print axioms actualMiddleComplex
#print axioms actualMiddleComplex_d_val
#print axioms actualTopLengthComplex
#print axioms actualTopLengthComplex_d_val
end HigherReconstruction.Characteristic.DiagonalBar
