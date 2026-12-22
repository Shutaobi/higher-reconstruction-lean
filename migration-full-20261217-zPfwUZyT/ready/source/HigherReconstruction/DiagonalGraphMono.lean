import HigherReconstruction.DiagonalGraphWords
import HigherReconstruction.DiagonalStrictFrame
import HigherReconstruction.HHBarCharBiCocycle

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U)
set_option maxHeartbeats 900000


def letters : ∀ d, Inputs U.c d → Words k A
  | [],_ => word []
  | i::d,x => letter (F.encode i x.1) * letters d x.2

theorem letters_grade (d) (x : Inputs U.c d) :
    F.letters d x ∈ Homogeneous k g (wt d) := by
  induction d with
  | nil => exact word_grade g []
  | cons i d ih => exact grade_mul (letter_grade (F.grade x.1)) (ih x.2)

theorem basis_word (w : List A) : ∃ d, ∃ x : Inputs U.c d, F.letters d x = word w := by
  induction w with
  | nil => exact ⟨[],PUnit.unit,rfl⟩
  | cons i w ih =>
    obtain ⟨d,x,hx⟩ := ih
    obtain ⟨u,hu⟩ := F.get (atom_grade g i)
    refine ⟨(g i+1)::d,(u,x),?_⟩
    change letter (F.encode _ u) * F.letters d x = _
    rw [hu,hx,letter₀,letter_single,one_smul,← word_append];rfl

/-- The actual suspended Taylor coefficient, expanded on a list
of homogeneous elements in any frame. -/
def Taylor (z : D.bar.cycles (-1)) : Output U.c :=
  fun d x => F.readAt (wt d) (symbol z (F.letters d x))

theorem Taylor_encode (z : D.bar.cycles (-1)) (d) (x : Inputs U.c d) :
    F.encode (wt d) (F.Taylor z d x) = symbol z (F.letters d x) := by
  have h : Grade g (wt d - 1) (symbol z (F.letters d x)) := symbol_grade z (F.letters_grade d x)
  obtain ⟨a,ha⟩ := F.onto h
  rw [Taylor,← ha,F.read_encode]

theorem Taylor_inj : Function.Injective F.Taylor := by
  intro z y e
  apply Subtype.ext
  apply BarCoderivation.Relative.ext (show Form g (-1) z.val from z.property.1).2
    (show Form g (-1) y.val from y.property.1).2 rfl (signOp_one _ _)
  apply ext_word
  intro w
  obtain ⟨d,x,hx⟩ := F.basis_word w
  change symbol z (word w) = symbol y (word w)
  rw [← hx,← F.Taylor_encode,← F.Taylor_encode,e]

#print axioms basis_word
#print axioms Taylor_encode
#print axioms Taylor_inj
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
