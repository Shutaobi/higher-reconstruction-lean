import HigherReconstruction.SCProjection

/-!
# Actual invertible triangular substitution on the completed two-loop algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Substitution KY

variable {a : Line k} (ha : Van 1 a) (F : Line k ≃ₐ[k] Line k)

def triangleLetters (a : Line k) (F : Line k ≃ₐ[k] Line k) (t : A) : Free k A :=
  if t then withY k (F (z k)) else letter k x + withY k a

include ha in
theorem triangle_order (t : A) : Van 1 (triangleLetters a F t) := by
  cases t
  · exact (letter_order k x).add (order_map _ ha)
  · exact order_map (withY k) (positive F.toAlgHom ())

def triangle : Free k A →ₐ[k] Free k A :=
  hom (triangle_order ha F)

theorem triangle_x : triangle ha F (letter k x) = letter k x + withY k a :=
  hom_letter (triangle_order ha F) x

theorem triangle_y : triangle ha F (letter k y) = withY k (F (z k)) :=
  hom_letter (triangle_order ha F) y

theorem triangle_line (u : Line k) : triangle ha F (withY k u) = withY k (F u) := by
  have he : (triangle ha F).comp (withY k) = (withY k).comp F.toAlgHom := by
    apply equal_on_letters
    intro i
    cases i
    change triangle ha F (withY k (z k)) = withY k (F (z k))
    rw [y_z,triangle_y]
  exact DFunLike.congr_fun he u

theorem triangle_left {b : Line k} (hb : Van 1 b) (H : Line k ≃ₐ[k] Line k)
    (hinv : ∀ u, H (F u) = u) (he : b + H a = 0) :
    Function.LeftInverse (triangle hb H) (triangle ha F) := by
  have e : (triangle hb H).comp (triangle ha F) = AlgHom.id _ _ := by
    apply equal_on_letters
    intro t
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    cases t
    · change triangle hb H (triangle ha F (letter k x)) = letter k x
      rw [triangle_x,map_add,triangle_x,triangle_line,add_assoc,←map_add,he,map_zero,add_zero]
    · change triangle hb H (triangle ha F (letter k y)) = letter k y
      rw [triangle_y,triangle_line,hinv,y_z]
  exact fun u => DFunLike.congr_fun e u

theorem triangle_bijective : Function.Bijective (triangle ha F) := by
  have hb : Van 1 (-F.symm a) := by
    have h := order_map F.symm.toAlgHom ha
    rw [Van.one] at h ⊢
    rw [map_neg,show augFree k Unit (F.symm a) = 0 from h,neg_zero]
  have l := triangle_left ha F hb F.symm F.symm_apply_apply (neg_add_cancel _)
  have r := triangle_left hb F.symm ha F F.apply_symm_apply (by
    rw [map_neg,F.apply_symm_apply,add_neg_cancel])
  exact ⟨l.injective,r.surjective⟩

def triangular : Free k A ≃ₐ[k] Free k A :=
  AlgEquiv.ofBijective _ (triangle_bijective ha F)

#print axioms triangle_line
#print axioms triangular
end HigherReconstruction.PCDual.GZ.Jacobi.Single
