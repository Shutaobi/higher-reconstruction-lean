import HigherReconstruction.OddRoofSymTuples
import HigherReconstruction.OddRoofSymGuard
/-! The averaged rule agrees with the input table on every repeated
degree-one Taylor evaluation. No symmetry of the underlying ordered
graph program is required. -/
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

variable [CharZero k]

theorem quad_average (R : Table P) (a : Finset (Key I)) (x : LP k I) (n : ℕ)
    (h : ∀ i ∈ a, deg i=1) : quad a x n (average R) = quad a x n R := by
  have ho (y : Fin n → ↥a) (π : Equiv.Perm (Fin n)) :
      orientation k (fun i => (y i).val) π = 1 :=
    orient_one k _ (fun i => h _ (y i).property) π
  rw [tuples]
  simp only [average_at,ho,one_smul]
  trans (n.factorial:k)⁻¹ • ∑ π : Equiv.Perm (Fin n), ∑ y : Fin n → ↥a,
    (∏ i, Weight.entry (y i).val x) • R (List.ofFn ((fun i => (y i).val) ∘ π))
  · rw [sum_comm (s:=univ) (t:=univ) (f:=fun (π : Equiv.Perm (Fin n)) (y : Fin n → ↥a) =>
      (∏ i, Weight.entry (y i).val x) • R (List.ofFn ((fun i => (y i).val) ∘ π))),smul_sum]
    apply sum_congr rfl
    intro y _
    rw [smul_comm _ ((n.factorial:k)⁻¹),smul_sum (r:=(∏ i, Weight.entry (y i).val x))]
  simp only [reorder a x _ R,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem quad_at (R : Table P) (a : Finset (Key I)) (x : LP k I) (n : ℕ)
    (w : List (E P)) (h : ∀ i ∈ a, deg i=1) :
    quad a x n (fun js => average R js w) = quad a x n (fun js => R js w) := by
  let L : Arrays P →ₗ[k] Letters k (E P) := LinearMap.proj w
  exact (quad_map a x n L (average R)).trans ((congrArg L (quad_average R a x n h)).trans
    (quad_map a x n L R).symm)

variable (hw : 1 < W) (g : Certified W R)

theorem repeated (x : LP k I) (n : ℕ) :
    (series hw (certified g)).U (List.replicate n (1,x)) =
      (series hw g).U (List.replicate n (1,x)) := by
  funext w
  rw [repeat_quad hw x (certified g) n w le_rfl,repeat_quad hw x g n w le_rfl]
  exact quad_at R _ x n w (fun _ h => (mem_keys.mp h).1)

theorem point_row (x : LP k I) (n : ℕ) :
    (series hw (certified g)).pointRow x n = (series hw g).pointRow x n := by
  rw [Series.pointRow,Series.pointRow,repeated]

theorem star (x : LP k I) :
    (series hw (certified g)).star x = (series hw g).star x := by
  rw [Series.star,Series.star]
  exact congrArg (total P W 1) (funext (point_row hw g x))

#print axioms quad_average
#print axioms quad_at
#print axioms repeated
#print axioms point_row
#print axioms star
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
