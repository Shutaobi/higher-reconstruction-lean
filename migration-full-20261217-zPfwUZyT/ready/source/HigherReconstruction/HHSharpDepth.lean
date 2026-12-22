import HigherReconstruction.HHSharpOneWord

/-!
# At d ≥ 4 even the full critical bimodule cannot repair a shallower cut.

The extra letter has degree 2−d. Every word with two or more letters
has degree at most 4−2d, strictly less than 1−d precisely for d ≥ 4.
At d=3 there is an extra word of critical degree, so this particular
strengthening cannot be asserted from the same argument.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive

namespace TensorWords

variable (k) (d : ℤ)

theorem only_single (d : ℤ) (h : 2 ≤ d)
    (w : List PUnit.{u+1}) (e : degree (oneDegree d) w = 1-d) : w=[PUnit.unit] := by
  cases w with
  | nil => change (0:ℤ) = 1-d at e; omega
  | cons a l =>
    have z := degree_le_length (oneDegree d) (oneNeg d h) l
    change 1-d + degree (oneDegree d) l = 1-d at e
    rw [List.length_eq_zero_iff.mp (show l.length = 0 by omega)]

theorem only_pair (d : ℤ) (h : 4 ≤ d)
    (w : List (Option PUnit.{u+1})) (e : degree (twoDegree d) w = 1-d) : w=[none] := by
  have hd : 3 ≤ d := by omega
  have ub (x : Option PUnit.{u+1}) : twoDegree d x ≤ 2-d := by
    cases x <;> rw [twoDegree]; omega
  match w with
  | [] => change (0:ℤ) = 1-d at e; omega
  | [none] => rfl
  | [some _] => change 2-d+0 = 1-d at e;omega
  | a::b::l =>
    have z := degree_le_length (twoDegree d) (twoNeg d hd) l
    change twoDegree d a + (twoDegree d b + degree (twoDegree d) l) = 1-d at e
    have := ub a
    have := ub b
    omega

abbrev onePr (h : 3 ≤ d) := (single k d (geTwo h)).present (zeroPart k _ _ _)
abbrev twoPr (h : 3 ≤ d) := (pair k d h).present (zeroPart k _ _ _)

def oneCoord (h : 3 ≤ d) :
    Cohom (single k d (geTwo h)).side (1-d) ≃ₗ[k] k :=
  ((single k d (geTwo h)).cohomPiece (1-d)).trans
    (sole k PUnit (oneDegree d) [PUnit.unit] (1-d) (add_zero _) (only_single d (geTwo h)))

def pairCoord (h : 4 ≤ d) :
    Cohom (pair k d (by omega)).side (1-d) ≃ₗ[k] k :=
  ((pair k d (by omega)).cohomPiece (1-d)).trans
    (sole k (Option PUnit) (twoDegree d) [none] (1-d) (add_zero _) (only_pair d h))

theorem same_full_layer (h : 4 ≤ d) :
    SameLayer (onePr k d (by omega)) (twoPr k d (by omega)) (1-d) :=
  bimodule (1-d) _ _ ((oneCoord k d (by omega)).trans (pairCoord k d h).symm)

theorem strengthened (h : 4 ≤ d) :
    let g : 3 ≤ d := by omega
    let X := single k d (geTwo g)
    let Y := pair k d g
    Intrinsic.Above X.side d ∧ Intrinsic.Above Y.side d ∧
    Intrinsic.Matrix X.side Y.side d ∧
    SameLayer (onePr k d g) (twoPr k d g) (1-d) ∧
    SameHead (onePr k d g) (twoPr k d g) (1-d) ∧
    X.Failure Y AlgEquiv.refl (d-1) (by omega) ∧
    ¬ Nonempty (COS.Zigzag (COS.side X.side) (COS.side Y.side)) := by
  intro g X Y
  obtain ⟨a,b,m⟩ := depth_test k d g
  obtain ⟨_,_,_,_,_,_,_,_,n⟩ := depth_example k d g
  have e := same_full_layer k d h
  exact ⟨a,b,m,e,e.head,no_depth k d g,n⟩

end TensorWords

end HigherReconstruction.HHSharp
