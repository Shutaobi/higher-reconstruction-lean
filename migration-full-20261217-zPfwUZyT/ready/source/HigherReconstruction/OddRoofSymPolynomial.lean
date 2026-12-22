import HigherReconstruction.OddRoofSymKinetic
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


variable [CharZero k] {V : Type} [AddCommMonoid V] [Module k V]

theorem average_project (R : Table P) (ρ : Arrays P →ₗ[k] V)
    {D : Key I → Prop} (h : ExchangeOn k D (ρ ∘ R)) (js : List (Key I))
    (hjs : ∀ t ∈ js, D t) :
    ρ (average R js) = ρ (R js) := by
  induction js using List.ofFnRec with
  | h n X =>
    have hx (i : Fin n) : D (X i) := hjs _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have e (π : Equiv.Perm (Fin n)) :
        orientation k X π • ρ (R (List.ofFn (X ∘ π))) = ρ (R (List.ofFn X)) :=
      (h.at_perm π X hx).symm
    rw [average_at,map_smul,map_sum]
    simp only [map_smul,e,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem average_on (R : Table P) {D : Key I → Prop}
    (h : ExchangeOn k D R) (js : List (Key I)) (hjs : ∀ t ∈ js, D t) :
    average R js = R js :=
  average_project R (LinearMap.id (R:=k) (M:=Arrays P)) (D:=D) h js hjs

theorem idempotent (R : Table P) : average (average R) = average R := by
  funext js
  exact average_on _ (D:=fun _ => True)
    (fun l r a b _ => exchange R l r a b) js (fun _ _ => trivial)

def PolynomialExchange (R : Table P) : Prop :=
  ExchangeOn k (fun t => 0 ≤ t.r) R

theorem average_eq (R : Table P) (h : PolynomialExchange R) (js : List (Key I))
    (hjs : ∀ t ∈ js, 0 ≤ t.r) : average R js = R js :=
  average_on R (D:=fun t => 0 ≤ t.r) h js hjs

def PolynomialAt (R : Table P) (w : List (E P)) : Prop :=
  ExchangeOn k (fun t => 0 ≤ t.r) (fun js => R js w)

theorem average_eq_at (R : Table P) (w : List (E P))
    (h : PolynomialAt R w) (js : List (Key I)) (hjs : ∀ t ∈ js, 0 ≤ t.r) :
    average R js w = R js w :=
  average_project R (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
    (D:=fun t => 0 ≤ t.r) h js hjs

#print axioms average_project
#print axioms average_on
#print axioms idempotent
#print axioms average_eq
#print axioms average_eq_at
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
