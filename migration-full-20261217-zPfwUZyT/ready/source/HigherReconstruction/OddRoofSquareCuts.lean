import HigherReconstruction.OddRoofSquareLengths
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


theorem end_right (k A : Type) [Field k] (h : n = a+b) (hb : b=0)
    (x : Space k A n) :
    projectCut k A n a b h x = embed k A n x ⊗ₜ[k] (1 : Words k A) := by
  subst b
  subst n
  let T := (TensorProduct.mk k (Words k A) (Words k A)).flip (1:Words k A)
  have e : projectCut k A (a+0) a 0 rfl = T.comp (embed k A (a+0)) := by
    apply tensor_ext
    intro X
    rw [projectCut_word,LinearMap.comp_apply,embed_word,
      List.take_of_length_le (by simp),List.drop_eq_nil_of_le (by simp),word_nil]
    rfl
  exact LinearMap.congr_fun e x

theorem end_left (k A : Type) [Field k] (h : n = a+b) (ha : a=0)
    (x : Space k A n) :
    projectCut k A n a b h x = (1 : Words k A) ⊗ₜ[k] embed k A n x := by
  subst a
  let T := (TensorProduct.mk k (Words k A) (Words k A)) (1:Words k A)
  have e : projectCut k A n 0 b h = T.comp (embed k A n) := by
    apply tensor_ext
    intro X
    rw [projectCut_word,LinearMap.comp_apply,embed_word,List.take_zero,List.drop_zero,word_nil]
    rfl
  exact LinearMap.congr_fun e x

variable [CharZero k]

omit [Fintype I] [DecidableEq I] in
theorem zero_cut (X : Fin n → Key I) (h : n = a+b)
    (L R : Words k (Key I) →ₗ[k] Words k (Key I))
    (kill : (∀ x : Fin a → Key I, L (wordP k x) = 0) ∨
      (∀ y : Fin b → Key I, R (wordP k y) = 0)) :
    TensorProduct.map L R
      (projectCut k (Key I) n a b h (polarized k X).val) = 0 := by
  subst n
  change TensorProduct.map L R (TensorProduct.map (embed k (Key I) a) (embed k (Key I) b)
    (delta k (Key I) a b (polarized k X).val)) = 0
  rw [deconcatenate,map_sum,map_sum]
  apply sum_eq_zero
  intro τ _
  rw [map_smul,map_smul,TensorProduct.map_tmul,TensorProduct.map_tmul]
  unfold wordP at kill
  rcases kill with hL | hR
  · rw [hL,TensorProduct.zero_tmul,smul_zero]
  rw [hR,TensorProduct.tmul_zero,smul_zero]

#print axioms end_right
#print axioms end_left
#print axioms zero_cut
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
