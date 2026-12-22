import HigherReconstruction.DiagonalPaintCoordinates
import HigherReconstruction.HHBarCharSymbols
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


/-- A basis letter has unsuspended degree g i + 1. -/
def atom (i : A) : U.c.X (g i+1) :=
  Classical.choose (N.onto (p:=g i+1) (a:=letter₀ k i)
    (by rw [add_sub_cancel_right];exact atom_grade _ _))

theorem enc_atom (i : A) : N.encode _ (atom N i) = letter₀ k i :=
  Classical.choose_spec (N.onto (p:=g i+1) (a:=letter₀ k i)
    (by rw [add_sub_cancel_right];exact atom_grade _ _))

def glyphs : List A → Walk B () ()
  | [] => .nil ()
  | i::w => .cons (atom N i) (glyphs w)

theorem glyphs_deg (w : List A) : (glyphs N w).deg = degree g w := by
  induction w with
  | nil => rfl
  | cons i w h => rw [glyphs,deg_cons,add_sub_cancel_right,h];rfl

/-- No completion on the input: each homogeneous tensor is finite. -/
def spell (u : Walk B x y) : V k A :=
  Walk.rec (motive:=fun _ _ => V k A) 1
    (fun {_ _ p} a _ ih => letter (N.encode p a) * ih) u

@[simp] theorem spell_nil (x : Unit) : spell N (.nil x) = 1 := rfl
@[simp] theorem spell_cons (b : U.c.X p) (u : Walk B x y) :
    spell N (.cons (z:=z) b u) = letter (N.encode p b) * spell N u := rfl

theorem spell_append (v : Walk B y z) (u : Walk B x y) :
    spell N (v.append u) = spell N v * spell N u := by
  induction v with
  | nil => rw [append_nil,spell_nil,one_mul]
  | cons b v h => rw [append_cons,spell_cons,spell_cons,h,mul_assoc]

theorem spell_glyphs (w : List A) : spell N (glyphs N w) = word w := by
  induction w with
  | nil => rfl
  | cons i w h =>
    rw [glyphs,spell_cons,enc_atom,h,letter₀,letter_single,one_smul,← word_append]
    rfl

theorem spell_grade (u : Walk B x y) : spell N u ∈ Homogeneous k g u.deg := by
  induction u with
  | nil => exact word_grade g []
  | cons a u h => exact grade_mul (letter_grade (N.grade a)) h

#print axioms spell_append
#print axioms spell_glyphs
#print axioms spell_grade

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
