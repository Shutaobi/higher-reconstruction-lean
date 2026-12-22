import HigherReconstruction.OddRoofSymJump
import HigherReconstruction.OddRoofGridRise
/-! The orientation depends only on parity. Arbitrary translations
of the Laurent exponents do not change the averaging coefficients. -/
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

theorem same_parity {A : Type} (s : Finset A) (f g : A → ℤ)
    (h : ∀ i, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have := h a
    omega

omit [Fintype I] [DecidableEq I] in
theorem orient_rise (k : Type) [Field k] (X : Fin n → Key I) (a : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    orientation k (fun i => rise (X i) (a i)) π = orientation k X π := by
  unfold orientation inversions
  apply Weight.sign_congr
  apply same_parity
  intro i
  apply same_parity
  intro j
  rw [tick,tick]
  split
  · simp only [shifts,rise_degree]
    apply Weight.sign_compose <;> omega
  rfl

omit [Fintype I] [DecidableEq I] in
theorem orient_ext (k : Type) [Field k] (X Y : Fin n → Key I) (π : Equiv.Perm (Fin n))
    (h : ∀ i, (X i).s=(Y i).s) :
    orientation k X π = orientation k Y π := by
  unfold orientation inversions
  apply Weight.sign_congr
  apply same_parity
  intro i
  apply same_parity
  intro j
  rw [tick,tick]
  split
  · simp only [shifts,deg,Weight.deg,h]
    apply Weight.sign_compose <;> omega
  rfl

omit [Fintype I] [DecidableEq I] in
theorem orient_one (k : Type) [Field k] (X : Fin n → Key I)
    (h : ∀ i, deg (X i)=1) (π : Equiv.Perm (Fin n)) :
    orientation k X π = 1 := by
  simp [orientation,inversions,tick,shifts,h,Weight.χ]

def row (R : Table P) (X : Fin n → Key I) : Arrays P :=
  (n.factorial : k)⁻¹ • ∑ π : Equiv.Perm (Fin n),
    orientation k X π • R (List.ofFn (X ∘ π))

def average (R : Table P) : Table P :=
  List.ofFnRec (C:=fun _ => Arrays P) (fun _ X => row R X)

theorem average_at (R : Table P) (X : Fin n → Key I) :
    average R (List.ofFn X) =
      (n.factorial : k)⁻¹ • ∑ π : Equiv.Perm (Fin n),
        orientation k X π • R (List.ofFn (X ∘ π)) := by
  rw [average,List.ofFnRec_ofFn]
  rfl

theorem row_swap (R : Table P) (X : Fin n → Key I) (u v : Fin n)
    (h : v.val = u.val+1) :
    row R X = Weight.χ k ((deg (X u)-1)*(deg (X v)-1)) • row R (X ∘ swap u v) := by
  rw [row,row,smul_comm (Weight.χ k _)]
  apply congrArg ((n.factorial:k)⁻¹ • ·)
  rw [smul_sum]
  let σ : Equiv.Perm (Fin n) := swap u v
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ ?_
  intro π
  change orientation k X π • R (List.ofFn (X ∘ π)) =
    _ • orientation k (X ∘ swap u v) (swap u v * π) •
      R (List.ofFn ((X ∘ swap u v) ∘ (swap u v * π)))
  have e : (X ∘ swap u v) ∘ (swap u v * π) = X ∘ π := by
    funext i
    simp
  rw [e,orient_swap k X π u v h,mul_smul]

#print axioms orient_rise
#print axioms orient_ext
#print axioms orient_one
#print axioms average_at
#print axioms row_swap
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
