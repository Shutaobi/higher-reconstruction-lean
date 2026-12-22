import HigherReconstruction.OddRoofSymOrdered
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


abbrev Split (n : ℕ) :=
  {t : Fin (n+1) × Equiv.Perm (Fin n) // Ordered t.1.val t.2}

def split (s : Finset (Fin n)) : Split n :=
  ⟨(⟨s.card,Nat.lt_succ_of_le (ordered s).bound⟩,unshuffle s),ordered s⟩

def splitting (n : ℕ) : Finset (Fin n) ≃ Split n where
  toFun := split
  invFun t := extract t.val.1.val t.val.2
  left_inv := extract_unshuffle
  right_inv t := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext t.property.card) t.property.recover

def fixed (n p : ℕ) :
    {s : Finset (Fin n) // s.card = p} ≃ {σ : Equiv.Perm (Fin n) // Ordered p σ} where
  toFun s := ⟨unshuffle s.val,Eq.mp
    (congrArg (fun p => Ordered p (unshuffle s.val)) s.property) (ordered s.val)⟩
  invFun t := ⟨extract p t.val,t.property.card⟩
  left_inv s := by
    apply Subtype.ext
    change extract p (unshuffle s.val) = s.val
    exact (congrArg (fun r => extract r (unshuffle s.val)) s.property.symm).trans
      (extract_unshuffle s.val)
  right_inv t := Subtype.ext t.property.recover

theorem fixed_size (n p : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // Ordered p σ} = n.choose p := by
  rw [← Fintype.card_congr (fixed n p),Fintype.card_subtype]
  have e : (univ : Finset (Finset (Fin n))).filter (fun s => s.card=p) =
      powersetCard p (univ : Finset (Fin n)) := by
    ext s
    simp
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

theorem split_sum {V : Type} [AddCommMonoid V]
    (F : ℕ → Equiv.Perm (Fin n) → V) :
    (∑ s : Finset (Fin n), F s.card (unshuffle s)) =
      ∑ t : Split n, F t.val.1.val t.val.2 := by
  exact Fintype.sum_equiv (splitting n) _ _ (fun _ => rfl)

theorem take_unshuffle {A : Type} (X : Fin n → A) (s : Finset (Fin n)) :
    (List.ofFn (X ∘ unshuffle s)).take s.card = (Probe.order s).map X := by
  rw [← List.map_ofFn,← List.map_take,front_eq]

theorem drop_unshuffle {A : Type} (X : Fin n → A) (s : Finset (Fin n)) :
    (List.ofFn (X ∘ unshuffle s)).drop s.card = (Probe.order sᶜ).map X := by
  rw [← List.map_ofFn,← List.map_drop,back_eq]

#print axioms splitting
#print axioms fixed
#print axioms fixed_size
#print axioms split_sum
#print axioms take_unshuffle
#print axioms drop_unshuffle
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
