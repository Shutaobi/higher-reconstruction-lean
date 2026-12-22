import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharSpliceFaces
import HigherReconstruction.HHBarCharSpliceSlide
import HigherReconstruction.HHBarCharSpliceParity

/-! Vertices insert one and the same finite lift whenever active.
Edges splice adjacent words, with no bound on the path length. -/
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

def node (i : Bool) : V k A := if i then J.v else E.sectionMap E.e

theorem node_grade (i : Bool) : node J i ∈ piece k g 0 := by
  cases i
  · exact section_mem D E E.grade
  · exact J.grade

theorem node_aug (i : Bool) : aug D (node J i) = E.e := by
  cases i
  · exact E.section_aug E.e
  · exact J.unit

theorem node_parity (i : Bool) : parity g (node J i) = node J i := by
  rw [gamma_piece (node_grade J i),sign_zero,one_smul]

theorem node_d (i : Bool) :
    bd D (node J i) = -t • (left D (W.active i) (node J i) + right D (W.active i) (node J i)) := by
  cases i
  · simp [node,Odd.active,E.section_d,E.closed]
  · exact J.chain

def walk (i : Bool) : Path k A → V k A
  | [] => node J i
  | (a,j)::w => mix D (node J i) a (walk j w)

theorem walk_long (i : Bool) (w : Path k A) : walk J i w ∈ AtLeast k A 2 := by
  induction w generalizing i with
  | nil => exact (node_grade J i).1
  | cons x w h =>
    exact atLeast_mono (high D (node_grade J i).1 x.1 (h x.2)) (by decide)

theorem walk_aug (i : Bool) (a : L k A) (j : Bool) (w : Path k A) :
    aug D (walk J i ((a,j)::w)) = 0 :=
  mix_aug D (node_grade J i).1 a (walk_long J j w)

theorem walk_parity (i : Bool) (a : L k A) (j : Bool) (w : Path k A) :
    parity g (walk J i ((a,j)::w)) = mix D (node J i) (parityX g a) (parity g (walk J j w)) := by
  rw [walk,gamma_mix,node_parity];rfl

theorem walk_false (w : Path k A) (h : Prism.Mono false w) :
    walk J false w = letter E.e * tensor w * letter E.e := by
  have en : node J false = letter E.e * letter E.e := by
    change E.sectionMap E.e = _
    rw [E.section_apply,E.theta]
  induction w with
  | nil => rw [walk,en,show tensor (k:=k) (A:=A) [] = 1 by rfl,mul_one]
  | cons x w ih =>
    rcases x with ⟨a,j⟩
    have hj : j = false := h _ List.mem_cons_self
    subst j
    rw [walk,en,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),mul_assoc (letter E.e),
      mix_cell,E.leftUnit,E.rightUnit,tensor_cons,mul_assoc,mul_assoc]

#print axioms walk_false
#print axioms node_d
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
