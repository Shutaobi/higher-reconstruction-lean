import HigherReconstruction.OddRoofPowerJoin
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


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}


abbrev Cuts (a b : ℕ) := {τ : Equiv.Perm (Fin (a+b)) // Ordered a τ}
abbrev Pieces (a b : ℕ) := Cuts a b × Equiv.Perm (Fin a) × Equiv.Perm (Fin b)
def assemble (t : Pieces a b) := t.1.val * join t.2.1 t.2.2

theorem assemble_inj (a b : ℕ) : Function.Injective (assemble (a:=a) (b:=b)) := by
  rintro ⟨τ,π,μ⟩ ⟨υ,σ,ν⟩ h
  change τ.val * join π μ = υ.val * join σ ν at h
  have e := congrArg (extract a) h
  rw [extract_join,extract_join] at e
  have f : τ = υ := Subtype.ext
    (τ.property.recover.symm.trans ((congrArg unshuffle e).trans υ.property.recover))
  subst υ
  obtain ⟨rfl,rfl⟩ := join_injective (mul_left_cancel h)
  rfl

theorem pieces_count (a b : ℕ) :
    Fintype.card (Pieces a b) = Fintype.card (Equiv.Perm (Fin (a+b))) := by
  rw [Fintype.card_prod,Fintype.card_prod,fixed_size,
    Fintype.card_perm,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← mul_assoc]
  simpa only [Nat.add_sub_cancel_left] using
    Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b by omega)

def factor (a b : ℕ) : Pieces a b ≃ Equiv.Perm (Fin (a+b)) :=
  Equiv.ofBijective assemble
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨assemble_inj a b,pieces_count a b⟩)

theorem reindex {B : Type} [AddCommMonoid B] (f : Equiv.Perm (Fin (a+b)) → B) :
    (∑ σ, f σ) =
      ∑ τ : Cuts a b, ∑ π : Equiv.Perm (Fin a), ∑ μ : Equiv.Perm (Fin b),
        f (τ.val * join π μ) := by
  rw [← Equiv.sum_comp (factor a b) f,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro τ _
  rw [Fintype.sum_prod_type]
  rfl

#print axioms assemble_inj
#print axioms pieces_count
#print axioms factor
#print axioms reindex
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
