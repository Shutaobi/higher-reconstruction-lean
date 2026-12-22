import HigherReconstruction.SCInverse
import HigherReconstruction.SCTriangle

/-!
# Every epimorphism onto the formal line straightens to the coordinate projection
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open KY

theorem swap_left (k : Type) [Field k] :
    Function.LeftInverse (rename k Bool.not) (rename k Bool.not) := by
  have e : (rename k Bool.not).comp (rename k Bool.not) = AlgHom.id _ _ := by
    apply equal_on_letters
    intro t
    rw [AlgHom.comp_apply,rename_letter,rename_letter,Bool.not_not,AlgHom.id_apply]
  exact fun u => DFunLike.congr_fun e u

def swap (k : Type) [Field k] : Free k A ≃ₐ[k] Free k A :=
  AlgEquiv.ofBijective _ ⟨(swap_left k).injective,(swap_left k).surjective⟩

theorem swap_y (k : Type) [Field k] : swap k (letter k y) = letter k x :=
  rename_letter k Bool.not true

theorem straighten_y (ρ : Free k A →ₐ[k] Line k) (h : c k [()] (ρ (letter k y)) ≠ 0) :
    ∃ F : Free k A ≃ₐ[k] Free k A, ∀ a, proj k (F a) = ρ a := by
  obtain ⟨B,hB⟩ := line_inverse (positive ρ y) h
  have he : (proj k).comp (triangle (positive ρ x) B) = ρ := by
    apply equal_on_letters
    intro i
    rw [AlgHom.comp_apply]
    cases i
    · change proj k (triangle (positive ρ x) B (letter k x)) = _
      rw [triangle_x,map_add,proj_x,zero_add,proj_withY]
    · change proj k (triangle (positive ρ x) B (letter k y)) = _
      rw [triangle_y,proj_withY,hB]
  exact ⟨triangular (positive ρ x) B,fun u => DFunLike.congr_fun he u⟩

theorem straighten (ρ : Free k A →ₐ[k] Line k) (hs : Function.Surjective ρ) :
    ∃ F : Free k A ≃ₐ[k] Free k A, ∀ a, proj k (F a) = ρ a := by
  obtain ⟨i,hi⟩ := onto_first ρ hs
  cases i
  · let ψ := ρ.comp (swap k).toAlgHom
    have h : c k [()] (ψ (letter k y)) ≠ 0 := by
      change c k [()] (ρ (swap k (letter k y))) ≠ 0
      rw [swap_y]
      exact hi
    obtain ⟨F,hF⟩ := straighten_y ψ h
    refine ⟨(swap k).symm.trans F,?_⟩
    intro a
    change proj k (F ((swap k).symm a)) = _
    rw [hF]
    change ρ (swap k ((swap k).symm a)) = _
    rw [AlgEquiv.apply_symm_apply]
  · exact straighten_y ρ hi

#print axioms straighten
end HigherReconstruction.PCDual.GZ.Jacobi.Single
