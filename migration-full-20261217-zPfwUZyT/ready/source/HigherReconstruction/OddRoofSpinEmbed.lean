import HigherReconstruction.OddRoofSpinRead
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

/-- Embed the homogeneous tensor power into the genuine word coalgebra. -/
def embed (k A : Type) [Field k] (n : ℕ) : Space k A n →ₗ[k] Words k A :=
  extend k (fun X : Fin n → A => word (List.ofFn X))

theorem embed_word (k : Type) [Field k] (X : Fin n → A) :
    embed k A n (basisWord k X) = word (List.ofFn X) := by rw [embed,extend_word]

theorem coordinate (k : Type) [Field k] (X : Fin n → A) :
    (BarCoderivation.coeff (k:=k) (List.ofFn X)).comp (embed k A n) =
      (Finsupp.lapply X).comp (coordinates k A n).symm.toLinearMap := by
  apply tensor_ext
  intro Y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,embed_word,
    BarCoderivation.coeff_word,coordinates_word,Finsupp.lapply_apply,Finsupp.single_apply]
  simp [List.ofFn_inj,eq_comm]

theorem embed_injective (k A : Type) [Field k] (n : ℕ) :
    Function.Injective (embed k A n) := by
  intro x y h
  apply (coordinates k A n).symm.injective
  apply Finsupp.ext
  intro X
  have e := LinearMap.congr_fun (coordinate k X) x
  rw [LinearMap.comp_apply,h] at e
  exact e.symm.trans (LinearMap.congr_fun (coordinate k X) y)

def projectCut (k A : Type) [Field k] (n a b : ℕ) (e : n = a+b) :
    Space k A n →ₗ[k] (Words k A ⊗[k] Words k A) := by
  subst n
  exact (TensorProduct.map (embed k A a) (embed k A b)).comp (delta k A a b)

theorem projectCut_word (k : Type) [Field k] (X : Fin n → A)
    (a b : ℕ) (e : n = a+b) :
    projectCut k A n a b e (basisWord k X) =
      word ((List.ofFn X).take a) ⊗ₜ[k] word ((List.ofFn X).drop a) := by
  subst n
  change TensorProduct.map (embed k A a) (embed k A b)
    (delta k A a b (basisWord k X)) = _
  rw [delta_word,TensorProduct.map_tmul,embed_word,embed_word,left_take,right_drop]

def cutAt (X : Fin n → A) (i : Fin (n+1)) :
    List A × List A := ((List.ofFn X).take i.val,(List.ofFn X).drop i.val)

theorem cutLength (X : Fin n → A) (i : Fin (n+1)) : (cutAt X i).1.length = i.val := by
  simp only [cutAt,List.length_take,List.length_ofFn,min_eq_left (show i.val ≤ n by omega)]

theorem deconcat_all (k : Type) [Field k] (X : Fin n → A) :
    deconcat (word (k:=k) (List.ofFn X)) =
      ∑ i : Fin (n+1), word ((List.ofFn X).take i.val) ⊗ₜ[k] word ((List.ofFn X).drop i.val) := by
  rw [deconcat_word,← List.sum_toFinset _ (splits_nodup _)]
  symm
  refine sum_bij (fun i _ => cutAt X i) ?_ ?_ ?_ ?_
  · intro i _
    exact List.mem_toFinset.mpr (mem_splits.mpr (List.take_append_drop _ _))
  · intro i _ j _ h
    exact Fin.ext ((cutLength X i).symm.trans ((congrArg (fun p => p.1.length) h).trans
      (cutLength X j)))
  · rintro ⟨u,v⟩ h
    have e := mem_splits.mp (List.mem_toFinset.mp h)
    have len := congrArg List.length e
    rw [List.length_append,List.length_ofFn] at len
    refine ⟨⟨u.length,by omega⟩,mem_univ _,?_⟩
    dsimp only [cutAt]
    rw [← e,List.take_left,List.drop_left]
  intro i _
  rfl

theorem coalgebra (k A : Type) [Field k] (n : ℕ) :
    deconcat.comp (embed k A n) =
      ∑ i : Fin (n+1), projectCut k A n i.val (n-i.val) (by omega) := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,embed_word,deconcat_all,LinearMap.sum_apply]
  exact sum_congr rfl (fun i _ => (projectCut_word k X i.val (n-i.val) (by omega)).symm)

#print axioms embed_word
#print axioms coordinate
#print axioms embed_injective
#print axioms projectCut_word
#print axioms cutLength
#print axioms deconcat_all
#print axioms coalgebra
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
