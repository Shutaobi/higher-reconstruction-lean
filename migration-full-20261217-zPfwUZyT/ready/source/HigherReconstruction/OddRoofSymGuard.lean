import HigherReconstruction.OddRoofSymAverage
/-! The first coefficient and the complete filtered estimate are
preserved by the finite average. -/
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

theorem nil (R : Table P) : average R [] = R [] := by
  let X := fun i : Fin 0 => (Fin.elim0 i : Key I)
  have e : List.ofFn X = [] := by simp
  rw [← e,average_at,Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0)),orient_id]
  simp

theorem single (R : Table P) (j : Key I) : average R [j] = R [j] := by
  let X := fun _ : Fin 1 => j
  have e : List.ofFn X = [j] := by simp [X,List.ofFn_succ]
  rw [← e,average_at,Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),orient_id]
  simp

theorem first [CharZero k] (h : First W R o) : First W (average R) o := by
  intro j hj
  rw [single,h j hj]

theorem certified (g : Certified W R) : Certified W (average R) := by
  refine ⟨(nil R).trans g.nil,?_⟩
  intro js hj
  induction js using List.ofFnRec with
  | h n X =>
    rw [average_at]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
    intro π _
    have e := π.ofFn_comp_perm X
    have y := g.estimate (List.ofFn (X ∘ π)) (fun i h => hj i (e.mem_iff.mp h))
    rw [depth,index,(e.map (Weight.wt W)).sum_eq,(e.map (fun j => deg j-1)).sum_eq] at y
    exact Submodule.smul_mem _ _ y

#print axioms nil
#print axioms single
#print axioms first
#print axioms certified
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
