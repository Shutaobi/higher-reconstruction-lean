import HigherReconstruction.HHBarCharSpliceWalk

/-! The two endpoints, the internal differential (split as constant
and linear part), and the two object twists of the mixed path. -/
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

def leading : Path k A → V k A
  | [] => 0
  | (a,j)::w => left D a (walk J j w)

def trailing (i : Bool) : Path k A → V k A
  | [] => 0
  | a::w => -right D (θ g 1 ((a::w).getLast (by simp)).1)
      (parity g (walk J i (a::w).dropLast))

def face (s : Bool) (i : Bool) : Path k A → V k A
  | [] => 0
  | (a,j)::w =>
    -mix D (node J i) (if s then W.shear i j a else D.d a) (walk J j w) +
    (if s then 0 else mix D (node J i) (parityX g a) (leading J w)) +
    mix D (node J i) (parityX g a) (face s j w)

def flux (i : Bool) (w : Path k A) : V k A :=
  left D (W.active i) (walk J i w) +
    right D (W.active (stop i w)) (parity g (walk J i w))

theorem parity_long {v : V k A} (h : v ∈ AtLeast k A 2) :
    parity g v ∈ AtLeast k A 2 := by
  apply map_mem_of_single
  intro i hi
  change parity g (word (FreeMonoid.toList i)) ∈ _
  rw [parity_grade (word_grade g _)]
  exact Submodule.smul_mem _ _ (supported_word ((Finsupp.mem_supported k _).mp h hi))

theorem trailing_cons (i : Bool) (a : L k A) (j : Bool) (w : Path k A) :
    trailing J i ((a,j)::w) =
      mix D (node J i) (parityX g a) (trailing J j w) -
      right D (θ g 1 (D.mul a (aug D (walk J j w)))) (node J i) := by
  cases w with
  | nil =>
    rw [trailing,trailing,walk,node_aug,E.rightUnit,map_zero,zero_sub]
    change -right D (θ g 1 a) (parity g (node J i)) = _
    rw [node_parity]
  | cons x w =>
    rcases x with ⟨b,l⟩
    rw [walk_aug,map_zero,map_zero,right_zero,sub_zero,trailing,trailing,map_neg,
      pass₂ D _ _ _ (parity_long (walk_long J j _))]
    rw [List.dropLast_cons_of_ne_nil (by simp),walk_parity]
    rfl

theorem flux_cons (i : Bool) (a : L k A) (j : Bool) (w : Path k A) :
    mix D (left D (W.active i) (node J i) + right D (W.active i) (node J i)) a
        (walk J j w) + mix D (node J i) (parityX g a) (flux J j w) =
    flux J i ((a,j)::w) + mix D (node J i) (W.shear i j a) (walk J j w) := by
  rw [flux,flux,walk_parity,walk,stop,map_add,LinearMap.add_apply,LinearMap.add_apply,
    map_add,pass₁ D (node_grade J i).1,pass₂ D _ _ _ (parity_long (walk_long J j w)),
    slide₁,slide₂,Odd.shear,map_sub,LinearMap.sub_apply]
  simp only [parityX,map_neg,LinearMap.neg_apply]
  abel

#print axioms trailing_cons
#print axioms flux_cons
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
