import HigherReconstruction.OddRoofGridQuad
/-! Enlarging the finite band is legitimate when every newly introduced
tuple has zero value. On indicators the ordered quadrature is an
ordinary product, without a permutation factor. -/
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

variable {V : Type} [AddCommMonoid V] [Module k V]
variable {a b : Finset (Key I)} (x : LP k I)

omit [Fintype I] [DecidableEq I] in
theorem quad_subset (n : ℕ) (F : List (Key I) → V) (hab : a ⊆ b)
    (h : ∀ js : List (Key I), js.length = n → (∀ j ∈ js, j ∈ b) →
      (∃ j ∈ js, j ∉ a) → F js = 0) :
    quad a x n F = quad b x n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [quad_cons,quad_cons]
    refine Eq.trans ?_ (sum_subset hab (f:=fun i =>
      Weight.entry i x • quad b x n (fun js => F (i::js))) ?_)
    · apply sum_congr rfl
      intro i hi
      apply congrArg (Weight.entry i x • ·)
      apply ih
      intro js hj hjs he
      obtain ⟨j,hj',hn⟩ := he
      exact h (i::js) (by simp [hj]) (List.forall_mem_cons.mpr ⟨hab hi,hjs⟩)
        ⟨j,List.mem_cons_of_mem _ hj',hn⟩
    · intro i hi hn
      have e : quad b x n (fun js => F (i::js)) = quad b x n 0 := by
        apply quad_congr
        intro js hj hjs
        exact h (i::js) (by simp [hj])
          (List.forall_mem_cons.mpr ⟨hi,fun j h' => (hjs j h').1⟩)
          ⟨i,List.mem_cons_self,hn⟩
      dsimp only
      rw [e,map_zero,smul_zero]

omit [Fintype I] [DecidableEq I] in
theorem quad_delta (n : ℕ) (v : V) (js : List (Key I)) (h : ∀ j ∈ js, j ∈ a) :
    quad a x n (fun ks => if js = ks then v else 0) =
      if js.length = n then (js.map (fun i => Weight.entry i x)).prod • v else 0 := by
  have z (d : ℕ) : quad a x d (fun _ => (0:V)) = 0 := (quad a x d).map_zero
  induction n generalizing js with
  | zero =>
    change (if js = [] then v else 0) = _
    cases js <;> simp
  | succ n ih =>
    rw [quad_cons]
    cases js with
    | nil => simp [z]
    | cons j js =>
      rw [sum_eq_single_of_mem j (h _ List.mem_cons_self)]
      · simp only [List.cons.injEq,true_and,List.length_cons,
          Nat.succ.injEq,List.map_cons,List.prod_cons]
        rw [ih js (fun i hi => h i (List.mem_cons_of_mem _ hi))]
        split <;> simp [mul_smul]
      intro i _ hi
      have ht : j ≠ i := Ne.symm hi
      simp [ht,z]

#print axioms quad_subset
#print axioms quad_delta
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
