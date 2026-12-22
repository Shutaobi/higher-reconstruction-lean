import HigherReconstruction.OddRoofSquareCuts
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

namespace Bar
namespace Square


variable [CharZero k]

omit [Fintype I] [DecidableEq I] in
theorem kill_left (L : Words k (Key I) →ₗ[k] Words k (Key I))
    (X : Fin n → Key I)
    (ih : ∀ r < n, ∀ Y : Fin r → Key I, L (wordP k Y) = 0) :
    TensorProduct.map L LinearMap.id (deconcat (wordP k X)) =
      L (wordP k X) ⊗ₜ[k] (1 : Words k (Key I)) := by
  rw [wordP,← LinearMap.comp_apply deconcat,coalgebra,LinearMap.sum_apply,
    map_sum,sum_eq_single (⟨n,by omega⟩ : Fin (n+1))]
  · rw [end_right k (Key I) _ (by simp),TensorProduct.map_tmul,LinearMap.id_apply]
  · intro i _ hi
    have hi' : i.val < n := by
      have h : i.val ≠ n := fun e => hi (Fin.ext e)
      omega
    exact zero_cut X _ L LinearMap.id (.inl (ih i.val hi'))
  simp

omit [Fintype I] [DecidableEq I] in
theorem kill_right (L : Words k (Key I) →ₗ[k] Words k (Key I))
    (X : Fin n → Key I)
    (ih : ∀ r < n, ∀ Y : Fin r → Key I, L (wordP k Y) = 0) :
    TensorProduct.map LinearMap.id L (deconcat (wordP k X)) =
      (1 : Words k (Key I)) ⊗ₜ[k] L (wordP k X) := by
  rw [wordP,← LinearMap.comp_apply deconcat,coalgebra,LinearMap.sum_apply,
    map_sum,sum_eq_single (⟨0,by omega⟩ : Fin (n+1))]
  · rw [end_left k (Key I) _ rfl,TensorProduct.map_tmul,LinearMap.id_apply]
  · intro i _ hi
    have hi' : n-i.val < n := by
      have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
      omega
    exact zero_cut X _ LinearMap.id L (.inr (ih (n-i.val) hi'))
  simp

omit [Fintype I] [DecidableEq I] in
theorem restricted_unique (L : Words k (Key I) →ₗ[k] Words k (Key I))
    (rel : Relative LinearMap.id LinearMap.id L)
    (proj : ∀ r, ∀ Y : Fin r → Key I, BarCoderivation.corestrict (L (wordP k Y)) = 0)
    (X : Fin n → Key I) : L (wordP k X) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply BarCoderivation.primitive_detected
    · rw [rel.apply,kill_left L X ih,kill_right L X ih]
    exact proj n X

theorem square_word (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin n → Key I) :
    D hw k o (D hw k o (wordP k X)) = 0 := by
  have e := restricted_unique (twiceD hw k o) (twice_rel hw k o)
    (fun _ Y => all_core hw k o Y) X
  rw [twice_val,smul_eq_zero] at e
  exact e.resolve_left (by norm_num)

theorem square (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I n) :
    D hw k o (D hw k o (embed k (Key I) n z.val)) = 0 := by
  let F := ((D hw k o).comp (D hw k o)).comp
    ((embed k (Key I) n).comp (Inv k I n).subtype)
  exact (on_tensors (fun _ => True) F 0).mp
    (fun X _ => square_word hw k o X) z (fun _ _ _ => trivial)

#print axioms kill_left
#print axioms kill_right
#print axioms restricted_unique
#print axioms square_word
#print axioms square
end Square
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
