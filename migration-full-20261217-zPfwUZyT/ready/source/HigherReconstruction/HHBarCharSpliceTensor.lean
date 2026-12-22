import HigherReconstruction.HHBarCharSpliceWalk

/-! Multilinear extension in the path letters via the actual first
letter splitter.  The result preserves suspended degree exactly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
    (J : Gauge.Lift W E t)
set_option maxHeartbeats 850000

def line (i : Bool) : List Bool → Op k A
  | [] => (counit k A).toLinearMap.smulRight (node J i)
  | j::s => first ((mix D (node J i)).compl₁₂ LinearMap.id (line j s))

theorem line_empty (i : Bool) (w : V k A) :
    line J i [] w = counit k A w • node J i := rfl

theorem line_cons (i j : Bool) (s : List Bool) (a : L k A) (w : V k A) :
    line J i (j::s) (letter a * w) = mix D (node J i) a (line J j s w) :=
  first_letter _ _ _

theorem line_tensor (i : Bool) (w : Path k A) :
    line J i (labels w) (tensor w) = walk J i w := by
  induction w generalizing i with
  | nil =>
    change line J i [] 1 = node J i
    rw [line_empty,map_one,one_smul]
  | cons x w ih =>
    rcases x with ⟨a,j⟩
    rw [show labels ((a,j)::w) = j::labels w by rfl,tensor_cons,line_cons,ih,walk]

theorem line_word (i : Bool) (s : List Bool) (w : List A) :
    line J i s (word w) ∈ piece k g (degree g w) := by
  induction w generalizing s i with
  | nil =>
    cases s with
    | nil =>
      rw [word_nil,line_empty,map_one,one_smul]
      exact node_grade J i
    | cons j s =>
      rw [word_nil,line,first_one]
      exact Submodule.zero_mem _
  | cons a w ih =>
    rw [show word (k:=k) (a::w) = letter (letter₀ k a) * word w by
      rw [letter₀,letter_single,one_smul,←word_append];rfl]
    cases s with
    | nil =>
      rw [line_empty,map_mul,counit_letter,zero_mul,zero_smul]
      exact Submodule.zero_mem _
    | cons j s =>
      rw [line_cons,show degree g (a::w) = 0+g a+degree g w by simp [degree]]
      exact mix_piece D (node_grade J i) (atom_grade g a) (ih j s)

theorem line_grade (i : Bool) (s : List Bool) {v : V k A} (hv : v ∈ Homogeneous k g q) :
    line J i s v ∈ piece k g q := by
  apply map_mem_of_single
  intro j hj
  have he : degree g (FreeMonoid.toList j) = q := (Finsupp.mem_supported k _).mp hv hj
  rw [← he]
  exact line_word J i s _

variable (z : D.bar.cycles p)
def readout : Prism.Family k A := fun i js => (coeval z).comp (line J i js)

theorem readout_ev (i : Bool) (w : Path k A) :
    ev (readout J z) i w = coeval z (walk J i w) := by
  rw [ev,readout,LinearMap.comp_apply,line_tensor]

theorem readout_grade (i : Bool) (s : List Bool) {v : V k A} (hv : v ∈ Homogeneous k g q) :
    Grade g (q+p) (readout J z i s v) := by
  rw [show q+p=p+1+q-1 by omega]
  exact coeval_grade z (line_grade J i s hv)

#print axioms readout_ev
#print axioms readout_grade
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
