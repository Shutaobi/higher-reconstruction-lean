import HigherReconstruction.HHBarCharBiActualTopWordPieces
import HigherReconstruction.HHBarCharBiModule

/-! Extend a degree-p family on the actual middle generators to the
literal top words in an arbitrary target with the same B-biaction.
The coefficient uses the frame's original outside letters and the
two actual target actions, with the ordinary left Koszul sign and
with the native theta correction converting the right raw letter.
Its action-compatibility is verified separately. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalOrdinary

universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)

private theorem actualFrameAtom_exists (i : A) :
    ∃ x : B.c.X (g i+1), F.encode (g i+1) x = letter₀ k i :=
  F.onto (p:=g i+1) (a:=letter₀ k i) (by rw [add_sub_cancel_right]; exact atom_grade _ _)

def actualFrameAtom (i : A) : B.c.X (g i+1) :=
  (actualFrameAtom_exists F i).choose

theorem actualFrameAtom_encode (i : A) :
    F.encode (g i+1) (actualFrameAtom F i) = letter₀ k i :=
  (actualFrameAtom_exists F i).choose_spec

def actualRightFrameAtom (i : A) : B.c.X (g i+1) :=
  koszulSign k (g i+1) • actualFrameAtom F i

theorem actualRightFrameAtom_encode (i : A) :
    F.encode (g i+1) (actualRightFrameAtom F i) = θ g 1 (letter₀ k i) := by
  rw [actualRightFrameAtom,map_smul,actualFrameAtom_encode,theta_grade _ (atom_grade _ _),one_mul]

def actualMiddleWord (D : RawDG k g) (n : ℕ) (w : List A) (hw : w.length=n) :
    (actualMiddleComplex D n).X (degree g w) :=
  ⟨word w,⟨Finsupp.single_mem_supported k (1:k) (show FreeMonoid.ofList w ∈ exactLengthIndices A n from hw),
    word_grade g w⟩⟩

theorem actualMiddleWord_val (D : RawDG k g) (n : ℕ) (w : List A) (hw : w.length=n) :
    (actualMiddleWord D n w hw).val = word w := rfl

variable {N : Cochain.{u,max u v} k} (T : Biaction B N)

def actualFreeBiactionWordValue (n : ℕ) (p q : ℤ)
    (f : ∀ r : ℤ, (actualMiddleComplex D n).X r →ₗ[k] N.X (p+r))
    (i : actualTopWordIndexSet g n q) : N.X (p+q) := by
  let w := actualTopWordPieces i
  let z := f (degree g w.middleWord) (actualMiddleWord D n w.middleWord w.middle_length)
  have e : (g w.firstAtom+1)+((p+degree g w.middleWord)+(g w.lastAtom+1))=p+q := by
    have h := w.ordinary_degree
    omega
  exact koszulSign k (p*(g w.firstAtom+1)) •
    T.left e (actualFrameAtom F w.firstAtom) (T.right rfl z (actualRightFrameAtom F w.lastAtom))

def extendActualMiddleBiaction (n : ℕ) (p q : ℤ)
    (f : ∀ r : ℤ, (actualMiddleComplex D n).X r →ₗ[k] N.X (p+r)) :
    (actualTopLengthComplex D n).X q →ₗ[k] N.X (p+q) :=
  extendActualTopWordValues (actualFreeBiactionWordValue F T n p q f)

theorem extendActualMiddleBiaction_basis (n : ℕ) (p q : ℤ)
    (f : ∀ r : ℤ, (actualMiddleComplex D n).X r →ₗ[k] N.X (p+r))
    (i : actualTopWordIndexSet g n q) :
    extendActualMiddleBiaction F T n p q f (actualTopBasisWord i) =
      actualFreeBiactionWordValue F T n p q f i :=
  extendActualTopWordValues_basis _ i

#print axioms actualFrameAtom_encode
#print axioms actualRightFrameAtom_encode
#print axioms actualMiddleWord_val
#print axioms actualFreeBiactionWordValue
#print axioms extendActualMiddleBiaction_basis
end HigherReconstruction.Characteristic.DiagonalBar
