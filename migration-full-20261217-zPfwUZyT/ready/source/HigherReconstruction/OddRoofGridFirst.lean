import HigherReconstruction.OddRoofGridRecovery
import HigherReconstruction.OddRoofFlowSame
import HigherReconstruction.DiagonalNormalFirstAtoms
/-! The signed first-coefficient condition is now a test on just
the unit-amplitude one-letter entries of the Laurent table.
Density is only invoked after proving additivity and the filtration
estimate for that same singleton rule. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


variable [CharZero k] {R : Table P} (hW : 1 < W) (g : Certified W R)

def First (W : ℕ) (R : Table P) (o : Weight.Labels I) : Prop :=
  ∀ j : Key I, 1 ≤ Weight.wt W j →
    R [j] = Cut.actualFirst P o W (deg j) (Cut.keyAtom j (1:k))

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem key_scale (j : Key I) (t : k) : Cut.keyAtom j t = t • Cut.keyAtom j (1:k) := by
  apply Weight.ext
  intro i
  rw [map_smul,Cut.entry_keyAtom,Cut.entry_keyAtom,smul_eq_mul]
  split <;> simp

omit [CharZero k] in
theorem first_add (T : Series P W) (p : ℤ) (x y : LP k I)
    (hx : x ∈ Weight.Pos k I W p) (hy : y ∈ Weight.Pos k I W p) :
    T.first p (x+y) = T.first p x + T.first p y := by
  obtain ⟨f,hf⟩ := T.first_restrict p
  rw [← hf _ ((Weight.Pos k I W p).add_mem hx hy),map_add,hf _ hx,hf _ hy]

omit [CharZero k] in
theorem first_scale (T : Series P W) (p : ℤ) (t : k) (x : LP k I) (hx : x ∈ Weight.Pos k I W p) :
    T.first p (t • x) = t • T.first p x := by
  obtain ⟨f,hf⟩ := T.first_restrict p
  rw [← hf _ ((Weight.Pos k I W p).smul_mem t hx),map_smul,hf _ hx]

theorem first_atoms (h : First W R o) (p : ℤ) (j : Key I) (t : k)
    (e : Weight.deg j.s j.r = p) (hj : 1 ≤ Weight.wt W j) :
    (series hW g).first p (Cut.keyAtom j t) = Cut.actualFirst P o W p (Cut.keyAtom j t) := by
  subst p
  have e' : (series hW g).first (deg j) (Cut.keyAtom j (1:k)) =
      Cut.actualFirst P o W (deg j) (Cut.keyAtom j (1:k)) :=
    (recover_one hW g hj).trans (h j hj)
  change (series hW g).first (deg j) _ = Cut.actualFirst P o W (deg j) _
  rw [key_scale j t,first_scale (series hW g) (deg j) t _ (Cut.keyAtom_mem W j (1:k) rfl hj),map_smul,e']

theorem same (h : First W R o) : (series hW g).SameFirst o := by
  intro d x
  let T := series hW g
  have e := Cut.actual_first_atoms P o W T.first hW (first_add T)
    (fun hr hx => T.first_weight hr hx) (first_atoms hW g h) (d-1) x.val x.property
  exact e.trans (Cut.actualFirst_at P o W le_rfl x)

theorem tail_quasi (h : First W R o) :
    Cut.TailQuasi P W (series hW g).first :=
  (series hW g).quasi (same hW g h)

#print axioms key_scale
#print axioms first_add
#print axioms first_scale
#print axioms first_atoms
#print axioms same
#print axioms tail_quasi
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
