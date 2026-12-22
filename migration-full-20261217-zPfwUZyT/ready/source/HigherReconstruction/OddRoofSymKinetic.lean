import HigherReconstruction.OddRoofSymDecode
import HigherReconstruction.OddRoofSymReduce
import HigherReconstruction.OddRoofSymOrder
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
    {D : Key I → Prop} {F : List (Key I) → V}

def ExchangeOn (k : Type) [Field k] [Module k V]
    (D : Key I → Prop) (F : List (Key I) → V) : Prop :=
  ∀ (l r : List (Key I)) (a b : Key I), (∀ t ∈ l ++ a::b::r, D t) →
    F (l ++ a::b::r) = Weight.χ k ((deg a-1)*(deg b-1)) • F (l ++ b::a::r)

omit [Fintype I] [DecidableEq I] in
theorem ExchangeOn.at_swap (h : ExchangeOn k D F) (X : Fin n → Key I) (hX : ∀ i, D (X i))
    (u v : Fin n) (e : v.val=u.val+1) :
    F (List.ofFn X) = Weight.χ k ((deg (X u)-1)*(deg (X v)-1)) •
      F (List.ofFn (X ∘ swap u v)) := by
  obtain ⟨l,r,hl,hr⟩ := decode X u v e
  rw [hl,hr]
  apply h l r (X u) (X v)
  rw [← hl]
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact hX i

omit [Fintype I] [DecidableEq I] in
theorem ExchangeOn.at_perm (h : ExchangeOn k D F)
    (π : Equiv.Perm (Fin n)) (X : Fin n → Key I) (hX : ∀ i, D (X i)) :
    F (List.ofFn X) = orientation k X π • F (List.ofFn (X ∘ π)) := by
  revert X
  induction π using adjacent_induction with
  | base =>
    intro X _
    rw [orient_id,one_smul]
    rfl
  | step π u v e ih =>
    intro X hX
    have eq : (X ∘ swap u v) ∘ (swap u v * π) = X ∘ π := by
      funext i
      simp
    have y := ih (X ∘ swap u v) (fun i => hX _)
    rw [eq] at y
    rw [h.at_swap X hX u v e,y,orient_swap k X π u v e,mul_smul]

omit [Fintype I] [DecidableEq I] in
theorem ExchangeOn.koszul (h : ExchangeOn k D F)
    (π : Equiv.Perm (Fin n)) (X : Fin n → Key I) (hX : ∀ i, D (X i)) :
    F (List.ofFn X) = ((-1:k)^(oddPairs X π).card) • F (List.ofFn (X ∘ π)) := by
  rw [← orientation_koszul]
  exact h.at_perm π X hX

omit [Fintype I] [DecidableEq I] in
theorem exchange_sign (k : Type) [Field k] (a b : Key I) :
    Weight.χ k ((deg a-1)*(deg b-1)) = (-1:k)^(a.s.card*b.s.card) := by
  have e : Weight.χ k ((deg a-1)*(deg b-1)) = Weight.χ k (↑(a.s.card*b.s.card:ℕ)) := by
    rw [Nat.cast_mul]
    apply Weight.sign_congr
    apply Weight.sign_compose <;> unfold deg Weight.deg <;> omega
  rw [e]
  simpa using (Weight.sign_act k (a.s.card*b.s.card) (1:k)).symm

#print axioms ExchangeOn.at_swap
#print axioms ExchangeOn.at_perm
#print axioms ExchangeOn.koszul
#print axioms exchange_sign
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
