import HigherReconstruction.ContactGraphEdge

/-! Equivariance of ordered graph contractions from pairwise
coordinate transport, and linear combinations with fixed weights.
Interpretation of the usual graph operators in this interface is
separate from the comparison of their quantizations to dg models. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.GraphEdge

open Module Finset
universe u
variable {k V U X Y L : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {I J : Type u} [Fintype I] [Fintype J]

theorem map_contract (g : V ≃ₗ[k] U) (b : Basis I k V) (c : Basis J k U)
    (A : Module.Dual k V →ₗ[k] V →ₗ[k] X) (B : Module.Dual k U →ₗ[k] U →ₗ[k] Y)
    (f : X →ₗ[k] Y)
    (law : ∀ σ x, f (A σ x) = B (σ ∘ₗ g.symm.toLinearMap) (g x)) :
    f (contract b A) = contract c B := by
  rw [covariance g b c B]
  simp only [contract,map_sum,pull,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply]
  exact sum_congr rfl (fun i _ => law _ _)

def run (op : L → Module.End k X) : List L → Module.End k X
  | [] => LinearMap.id
  | e::es => (op e).comp (run op es)

theorem run_commutes (op : L → Module.End k X) (op' : L → Module.End k Y)
    (f : X →ₗ[k] Y) (h : ∀ e x, f (op e x) = op' e (f x))
    (es : List L) (x : X) :
    f (run op es x) = run op' es (f x) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change f (op e (run op es x)) = op' e (run op' es (f x))
    rw [h,ih]

theorem weighted_network_commutes {G : Type u} (graphs : Finset G) (edges : G → List L)
    (weight : G → k) (op : L → Module.End k X) (op' : L → Module.End k Y)
    (f : X →ₗ[k] Y) (h : ∀ e x, f (op e x) = op' e (f x)) (x : X) :
    f (∑ g ∈ graphs, weight g • run op (edges g) x) =
      ∑ g ∈ graphs, weight g • run op' (edges g) (f x) := by
  rw [map_sum]
  exact sum_congr rfl (fun g _ => by rw [map_smul,run_commutes op op' f h])

theorem evaluated_network_commutes {G : Type u} {S Z : Type u}
    [AddCommGroup S] [Module k S] [AddCommGroup Z] [Module k Z]
    (graphs : Finset G) (edges : G → List L) (weight : G → k)
    (op : L → Module.End k X) (op' : L → Module.End k Y)
    (f : X →ₗ[k] Y) (h : ∀ e x, f (op e x) = op' e (f x))
    (ev : X →ₗ[k] S) (ev' : Y →ₗ[k] Z) (out : S →ₗ[k] Z)
    (he : ∀ x, out (ev x) = ev' (f x)) (x : X) :
    out (ev (∑ g ∈ graphs, weight g • run op (edges g) x)) =
      ev' (∑ g ∈ graphs, weight g • run op' (edges g) (f x)) := by
  rw [he,weighted_network_commutes graphs edges weight op op' f h]

#print axioms map_contract
#print axioms weighted_network_commutes
#print axioms evaluated_network_commutes
end HigherReconstruction.ContactFormal.GraphEdge
