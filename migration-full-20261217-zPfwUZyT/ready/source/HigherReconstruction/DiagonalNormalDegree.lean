import HigherReconstruction.DiagonalNormalExact
import HigherReconstruction.DiagonalNormalGrading
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Pieces
variable (P : Pieces k A) {a b : A} {p q r s : ℤ}

/-- A degree +1 bimodule differential on the reduced terms. -/
theorem signed_left (ha : a ∈ P.G r) (z : Outer k A (n+1)) :
    delta P.sign n (left (n+1) a z) = parity k r • left n a (delta P.sign n z) := by
  rw [d_left,P.sign_at ha,map_smul,LinearMap.smul_apply]

theorem epsilon_grade {z : Outer k A 0} (h : z ∈ P.grade 0 p) : epsilon z ∈ P.G p := by
  refine P.byAtom _ _ h ?_
  intro x w y u g t hx hw hy he
  rw [epsilon_term]
  simp [width] at he
  rw [← he]
  exact P.times hx hy

theorem empty_grade (ha : a ∈ P.G r) (hb : b ∈ P.G s) (eq : r+s=p) :
    term a (empty A) b ∈ P.grade 0 p := by
  exact P.atom (e:=fun _ => 0) ha (fun i => Fin.elim0 i) hb (by simp [width,eq])

theorem sign_grade (ha : a ∈ P.G r) : P.sign a ∈ P.G r := by
  rw [P.sign_at ha]
  exact Submodule.smul_mem _ _ ha

theorem delta_grade {z : Outer k A (n+1)} (h : z ∈ P.grade (n+1) p) (eq : p+1=q) :
    delta P.sign n z ∈ P.grade n q := by
  induction n generalizing p q with
  | zero =>
    refine P.byAtom _ _ h ?_
    intro x w y u g t hx hw hy he
    rw [term_insert x y w,bottom]
    rw [width_tail] at he
    have H : width (rest g) = 0 := by simp [width]
    apply Submodule.sub_mem
    · rw [show rest w = empty A from Subsingleton.elim _ _]
      exact P.empty_grade (P.times (P.sign_grade hx) (hw 0)) hy (by omega)
    · exact P.empty_grade (P.sign_grade hx) (P.times (hw 0) hy) (by omega)
  | succ n ih =>
    refine P.byAtom _ _ h ?_
    intro x w y u g t hx hw hy he
    rw [term_insert x y w,d_next]
    rw [width_tail] at he
    have R := P.atom (v:=rest w) (e:=rest g) (hw 0) (fun i => hw i.succ) hy rfl
    exact Submodule.sub_mem _ (P.left_grade (P.sign_grade hx) R (by omega))
      (P.insert_grade (P.sign_grade hx) (ih R rfl) (by omega))

theorem contraction_grade {z : Outer k A n} (h : z ∈ P.grade n p) :
    insertAt n 1 z ∈ P.grade (n+1) (p-1) :=
  P.insert_grade P.unit h (by omega)

theorem section_grade (ha : a ∈ P.G p) : term 1 (empty A) a ∈ P.grade 0 p :=
  P.empty_grade P.unit ha (zero_add _)

#print axioms signed_left
#print axioms delta_grade
#print axioms contraction_grade
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
