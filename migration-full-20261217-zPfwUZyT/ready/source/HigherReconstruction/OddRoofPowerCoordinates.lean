import HigherReconstruction.OddRoofSymCocycle
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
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

abbrev Space (k A : Type) [Field k] (n : ℕ) := PiTensorProduct k (fun _ : Fin n => A →₀ k)

def basisWord (k : Type) [Field k] (X : Fin n → A) : Space k A n :=
  PiTensorProduct.tprod k (fun i => Finsupp.single (X i) (1:k))

def encode (k A : Type) [Field k] (n : ℕ) : ((Fin n → A) →₀ k) →ₗ[k] Space k A n :=
  Finsupp.linearCombination k (basisWord k)

def readWord (k : Type) [Field k] (X : Fin n → A) : Space k A n →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
    (fun i => Finsupp.lapply (X i)))

theorem basis_eval (k : Type) [Field k] (X Y : Fin n → A) :
    readWord k X (basisWord k Y) = if Y=X then 1 else 0 := by
  rw [readWord,basisWord,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  by_cases h : Y=X
  · subst Y
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  apply prod_eq_zero (mem_univ i)
  rw [Finsupp.lapply_apply,Finsupp.single_eq_of_ne hi.symm]

theorem read_encode (k : Type) [Field k] (X : Fin n → A) :
    (readWord k X).comp (encode k A n) = Finsupp.lapply X := by
  apply Finsupp.lhom_ext
  intro Y t
  rw [LinearMap.comp_apply,encode,Finsupp.linearCombination_single,map_smul,
    basis_eval,Finsupp.lapply_apply]
  by_cases h : Y=X
  · subst Y
    simp
  rw [if_neg h,smul_zero,Finsupp.single_eq_of_ne (Ne.symm h)]

theorem tensor_ext {f g : Space k A n →ₗ[k] V}
    (h : ∀ X : Fin n → A, f (basisWord k X) = g (basisWord k X)) : f = g := by
  apply PiTensorProduct.ext
  apply Module.Basis.ext_multilinear
    (fun _ : Fin n => (Finsupp.basisSingleOne : Module.Basis A k (A →₀ k)))
  intro X
  simp only [Finsupp.coe_basisSingleOne,LinearMap.compMultilinearMap_apply]
  exact h X

theorem onto (k A : Type) [Field k] (n : ℕ) :
    Function.Surjective (encode k A n) := by
  let U := LinearMap.range (encode k A n)
  have e : U.mkQ = 0 := by
    apply tensor_ext
    intro X
    rw [LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨Finsupp.single X (1:k),by rw [encode,Finsupp.linearCombination_single,one_smul]⟩
  intro t
  have h : U.mkQ t = 0 := by rw [e,LinearMap.zero_apply]
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  exact h

theorem one_to_one (k A : Type) [Field k] (n : ℕ) :
    Function.Injective (encode k A n) := by
  intro x y h
  apply Finsupp.ext
  intro X
  have e := LinearMap.congr_fun (read_encode k X) x
  have f := LinearMap.congr_fun (read_encode k X) y
  rw [LinearMap.comp_apply,h] at e
  exact e.symm.trans f

def coordinates (k A : Type) [Field k] (n : ℕ) :
    ((Fin n → A) →₀ k) ≃ₗ[k] Space k A n :=
  LinearEquiv.ofBijective (encode k A n) ⟨one_to_one k A n,onto k A n⟩

theorem coordinates_word (k : Type) [Field k] (X : Fin n → A) :
    (coordinates k A n).symm (basisWord k X) = Finsupp.single X (1:k) := by
  apply (coordinates k A n).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = encode _ _ _ _
  rw [encode,Finsupp.linearCombination_single,one_smul]

#print axioms basis_eval
#print axioms read_encode
#print axioms tensor_ext
#print axioms onto
#print axioms one_to_one
#print axioms coordinates_word
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
