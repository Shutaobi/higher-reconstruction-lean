import HigherReconstruction.SCMono

/-!
# Invertible diagonal rescalings on the completed free algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Substitution
variable [Fintype J]

def diagonal (s : J → k) : Free k J →ₐ[k] Free k J :=
  hom (f:=fun i => s i • letter k i) (fun i => van_smul (s i) (letter_order k i))

theorem diagonal_arrow (s : J → k) (i : J) :
    diagonal s (letter k i) = s i • letter k i :=
  hom_letter (f:=fun i => s i • letter k i) _ i

theorem diagonal_left {s t : J → k} (h : ∀ i, s i * t i = 1) :
    Function.LeftInverse (diagonal t) (diagonal s) := by
  have he : (diagonal t).comp (diagonal s) = AlgHom.id _ _ := by
    apply KY.equal_on_letters
    intro i
    rw [AlgHom.comp_apply,diagonal_arrow,map_smul,diagonal_arrow,smul_smul,h,one_smul]
    rfl
  exact fun u => DFunLike.congr_fun he u

def rescale (s : J → k) (h : ∀ i, s i ≠ 0) : Free k J ≃ₐ[k] Free k J :=
  AlgEquiv.ofBijective (diagonal s)
    ⟨(diagonal_left (t:=fun i => (s i)⁻¹) (s:=s) (fun i => mul_inv_cancel₀ (h i))).injective,
     (diagonal_left (s:=fun i => (s i)⁻¹) (t:=s) (fun i => inv_mul_cancel₀ (h i))).surjective⟩

theorem rescale_arrow (s : J → k) (h : ∀ i, s i ≠ 0) (i : J) :
    rescale s h (letter k i) = s i • letter k i := diagonal_arrow _ _

theorem rescale_mono (s : J → k) (h : ∀ i, s i ≠ 0) (w : List J) :
    rescale s h (mono k w) = (w.map s).prod • mono k w := by
  induction w with
  | nil =>
    change rescale s h 1 = (1:k) • (1:Free k J)
    rw [map_one,one_smul]
  | cons i w ih =>
    rw [mono_cons,map_mul,rescale_arrow,ih,List.map_cons,List.prod_cons,
      smul_mul_assoc,mul_smul_comm,smul_smul]

#print axioms rescale_mono
end HigherReconstruction.PCDual.GZ.Jacobi.Single
