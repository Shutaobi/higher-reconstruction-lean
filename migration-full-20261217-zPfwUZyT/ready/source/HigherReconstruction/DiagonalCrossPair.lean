import HigherReconstruction.DiagonalCrossFaces
import HigherReconstruction.DiagonalCrossBoundary

/-!
# A degree-zero cocycle on the two objects determines a definite evaluation
on object one from its full restriction to object zero. The primitive is
written down explicitly from its single-switch values and a split covering.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 800000

namespace Crossing
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
open Prism Splice
namespace Two
variable (f : Prism.Family k A)

structure Cocycle (W : Prism.Odd D) (t : k) where
  paths : Prism.Family k A
  grade : ∀ i s {q} {v : V k A}, v ∈ Homogeneous k g q → Grade g (q + -1) (paths i s v)
  scalar : ∀ i w,
    D.d (ev paths i w) =
      koszulSign k ((-1:ℤ)+1) • inside W false i (ev paths i) w +
      koszulSign k ((-1:ℤ)+1) • Prism.front D (-1) paths w - Prism.back D paths i w -
      t • shifted W (-1) paths i w

namespace Cocycle
variable (c : Cocycle W t)

theorem color_exists (i : Bool) : ∃ z : D.bar.cycles (-1), symbol z = Splice.restrict c.paths i := by
  apply mono_closed W _ _ (fun js w => c.grade i js (word_grade g w))
  intro w hw
  have e := c.scalar i w
  rwa [mono_shift W _ _ _ w hw,smul_zero,sub_zero] at e

def atObj (i : Bool) := (c.color_exists i).choose

theorem at_symbol (i : Bool) : symbol (c.atObj i) = Splice.restrict c.paths i :=
  (c.color_exists i).choose_spec

theorem mixed_grade {v : V k A} (h : v ∈ Homogeneous k g q) :
    Grade g (q-1) (mixed c.paths v) := by
  have a : letter (mixed c.paths v) ∈ Homogeneous k g (q-1) := by
    change (letter.comp (mixed c.paths)) v ∈ _
    apply map_mem_of_single
    intro j hj
    have e : degree g (FreeMonoid.toList j) = q := (Finsupp.mem_supported k _).mp h hj
    change letter (mixed c.paths (word (FreeMonoid.toList j))) ∈ _
    rw [mixed,restrict_word]
    apply letter_grade
    rw [← e,sub_eq_add_neg]
    exact c.grade _ _ (word_grade g _)
  simpa only [cogenerator] using from_word a

theorem mixed_cocycle (a : L k A) (v : V k A) :
    D.d (mixed c.paths (letter a * v)) = mixed c.paths (D.b (letter a * v)) +
      D.mul a (symbol (c.atObj false) v) - tail D (mixed c.paths) (letter a * v) -
      t • (D.mul W.x (mixed c.paths (letter a * v)) +
        mixed c.paths (left D W.x (letter a * v))) := by
  induction v using word_ind with
  | zero => simp
  | add u v e h =>
    simp only [mul_add,map_add,e,h,smul_add]
    abel
  | smul r v h =>
    simp only [mul_smul_comm,map_smul,h,smul_add,smul_sub]
    rw [smul_comm r t,smul_comm r t]
  | basis w =>
    have h := mono_valid k false w
    have e := c.scalar true ((a,false)::monochrome k false w)
    rw [mixed_read _ _ (head_mono a h),mixed_inside _ _ _ _ h,
      mixed_back _ _ _ (head_mono a h),mixed_shift _ _ _ _ h,Prism.front,
      restrict_ev _ false _ h,tensor_cons,mono_tensor,← c.at_symbol,
      neg_add_cancel,sign_zero,one_smul,one_smul,theta_zero] at e
    exact e

def crossing : Single W t (c.atObj false) :=
  ⟨mixed c.paths,c.mixed_grade,c.mixed_cocycle⟩

theorem target : c.crossing.F 1 = symbol (c.atObj true) 1 := by
  rw [c.at_symbol,← word_nil]
  change mixed c.paths (word []) = _
  rw [mixed,restrict_word,restrict_word]
  rfl

theorem difference (J : Gauge.Lift W E t) :
    ∃ H : L k A, Grade g (-2) H ∧
      D.d H = coeval (c.atObj false) J.v - symbol (c.atObj true) 1 := by
  rw [← c.target]
  exact c.crossing.difference J

#print axioms at_symbol
#print axioms mixed_cocycle
#print axioms difference
end Cocycle
end Two
end Crossing
end HigherReconstruction.Characteristic.DiagonalBar
end
