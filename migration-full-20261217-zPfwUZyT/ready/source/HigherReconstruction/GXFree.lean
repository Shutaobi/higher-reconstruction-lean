import HigherReconstruction.GXAug

/-!
# The arrow-order filtration on the genuine completed unital algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

abbrev Free (k J : Type u) [Field k] := (formal k J).carrier.T
abbrev JacRing (W : Series k J) := (jacobi W).carrier.T

def asFormal (x : Free k J) : Formal k J := x

def c (k : Type u) [Field k] (w : List J) : Free k J →ₗ[k] k := coefficient k w

def augFree (k J : Type u) [Field k] : Free k J →ₐ[k] k where
  toFun := c k []
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := constant_one k J
  map_mul' := fun x y => constant_mul x y
  commutes' := by
    intro a
    change c k [] (a • (1 : Free k J)) = a
    rw [map_smul]
    change a * coefficient k ([]:List J) (formal k J).one = a
    rw [constant_one,mul_one]

def Van (n : ℕ) (x : Free k J) : Prop := ∀ w : List J, w.length < n → c k w x = 0

theorem Van.iff {x : Free k J} {n : ℕ} : Van n x ↔ (asFormal x).val ∈ vanish k J n :=
  ⟨fun h => ⟨(asFormal x).property,h⟩,fun h => h.2⟩

theorem Van.zero (x : Free k J) : Van 0 x := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Van.one {x : Free k J} : Van 1 x ↔ augFree k J x = 0 := by
  constructor
  · exact fun h => h [] (by simp)
  · intro h w hw
    cases w with
    | nil => exact h
    | cons a w => simp at hw

theorem Van.prod {x y : Free k J} {n m : ℕ} (hx : Van n x) (hy : Van m y) :
    Van (n+m) (x*y) :=
  Van.iff.mpr (vanish_product (Van.iff.mp hx) (Van.iff.mp hy))

theorem Van.mul_l {x : Free k J} {n : ℕ} (hx : Van n x) (y : Free k J) : Van n (y*x) := by
  simpa only [zero_add] using (Van.zero y).prod hx

theorem Van.mul_r {x : Free k J} {n : ℕ} (hx : Van n x) (y : Free k J) : Van n (x*y) :=
  hx.prod (Van.zero y)

theorem Van.zero_of_all {x : Free k J} (h : ∀ n, Van n x) : x = 0 := by
  apply Subtype.ext
  apply eq_of_read (asFormal x).property (asFormal (0 : Free k J)).property
  exact funext fun w => h (w.length+1) w (Nat.lt_succ_self _)

theorem free_ext {x y : Free k J} (h : ∀ w, c k w x = c k w y) : x = y := by
  apply Subtype.ext
  exact eq_of_read (asFormal x).property (asFormal y).property (funext h)

def fromList [Fintype J] (f : List J → k) : Free k J :=
  (⟨pack k J f,packed f⟩ : Formal k J)

theorem fromList_eval [Fintype J] (f : List J → k) (w : List J) :
    c k w (fromList f) = f w := congrFun (read_pack f) w

#print axioms Van.prod
#print axioms Van.zero_of_all
#print axioms fromList_eval
end HigherReconstruction.PCDual.GZ.Jacobi
