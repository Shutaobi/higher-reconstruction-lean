import HigherReconstruction.OddRoofNormTwo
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


namespace Norm
open Submodule
variable {V A : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]


abbrev Binary (k V A : Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] := ℤ → ℤ → V →ₗ[k] V →ₗ[k] A

def Symmetry (B : Binary k V A) : Prop := ∀ (p q : ℤ) (x y : V),
  B p q x y = Weight.χ k ((p-1)*(q-1)) • B q p y x

variable (B : Binary k V A)
def applyTensor : Two k V →ₗ[k] A :=
  Finsupp.lsum k (fun t : ℤ × ℤ => TensorProduct.lift (B t.1 t.2))

theorem apply_pure (p q : ℤ) (x y : V) : applyTensor B (pure k p q x y) = B p q x y := by
  rw [applyTensor,pure,Finsupp.lsum_single,TensorProduct.lift.tmul]

theorem symmetric_iff : Symmetry B ↔ (applyTensor B).comp (twist k V) = applyTensor B := by
  constructor
  · intro h
    apply linear_ext
    intro p q x y
    rw [LinearMap.comp_apply,flip_pure,map_smul,apply_pure,apply_pure]
    exact (h _ _ _ _).symm
  intro h p q x y
  have e := LinearMap.congr_fun h (pure k p q x y)
  rw [LinearMap.comp_apply,flip_pure,map_smul,apply_pure,apply_pure] at e
  exact e.symm

def descend (h : Symmetry B) : (Two k V ⧸ relations (twist k V)) →ₗ[k] A :=
  (relations (twist k V)).liftQ (applyTensor B) (by
    rintro _ ⟨z,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun ((symmetric_iff B).mp h) z).symm)

theorem descend_mk (h : Symmetry B) (z : Two k V) :
    descend B h ((relations (twist k V)).mkQ z) = applyTensor B z := rfl

variable [CharZero k]

/-- Corestriction on invariant tensors, defined via the inverse of the
unnormalized coinvariant-to-invariant identification. -/
def Q₂ (h : Symmetry B) : fixedSpace (twist k V) →ₗ[k] A :=
  (descend B h).comp (transfer (twist k V) (twist_twice k V)).symm.toLinearMap

theorem Q₂_on_pair (h : Symmetry B) (p q : ℤ) (x y : V) :
    Q₂ B h (invariant p q x y) = B p q x y := by
  rw [Q₂,LinearMap.comp_apply,LinearEquiv.coe_coe,invariant,
    LinearEquiv.symm_apply_apply,descend_mk,apply_pure]

theorem Q₂_on_invariant (h : Symmetry B) (z : fixedSpace (twist k V)) :
    Q₂ B h z = (2:k)⁻¹ • applyTensor B z.val := by
  rw [Q₂,LinearMap.comp_apply,LinearEquiv.coe_coe,transfer_symm,descend_mk,map_smul]

#print axioms apply_pure
#print axioms symmetric_iff
#print axioms descend_mk
#print axioms Q₂_on_pair
#print axioms Q₂_on_invariant
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
