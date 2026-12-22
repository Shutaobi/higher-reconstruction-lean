import HigherReconstruction.OddRoofSymAverage
/-! Rewrite repeated finite quadrature as a sum over all ordered
tuples, not over multisets. Repeated labels carry multiplicities. -/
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}

variable {V : Type} [AddCommMonoid V] [Module k V]

omit [Fintype I] [DecidableEq I] in
theorem tuples (a : Finset (Key I)) (x : LP k I) (n : ℕ) (F : List (Key I) → V) :
    quad a x n F =
      ∑ y : Fin n → ↥a,
        (∏ i, Weight.entry (y i).val x) • F (List.ofFn (fun i => (y i).val)) := by
  induction n generalizing F with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun i : Fin 0 => Fin.elim0 i)]
    simp
    rfl
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ↥a)
    rw [quad_cons,← e.sum_comp,Fintype.sum_prod_type,← Finset.sum_coe_sort]
    apply sum_congr rfl
    intro i _
    rw [ih,smul_sum]
    apply sum_congr rfl
    intro y _
    rw [Fin.prod_univ_succ,List.ofFn_succ]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_smul]

omit [Fintype I] [DecidableEq I] in
theorem reorder (a : Finset (Key I)) (x : LP k I) (π : Equiv.Perm (Fin n))
    (F : List (Key I) → V) :
      (∑ y : Fin n → ↥a,
        (∏ i, Weight.entry (y i).val x) • F (List.ofFn ((fun i => (y i).val) ∘ π))) =
      quad a x n F := by
  rw [tuples]
  let e : Equiv.Perm (Fin n → ↥a) :=
    ⟨fun y => y ∘ π,fun y => y ∘ π.symm,
      fun y => by funext i;simp,fun y => by funext i;simp⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro y
  have h := Equiv.prod_comp π (fun i => Weight.entry (y i).val x)
  exact congrArg (· • F (List.ofFn ((fun i => (y i).val) ∘ π))) h.symm

#print axioms tuples
#print axioms reorder
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
