import HigherReconstruction.SCStraight
import HigherReconstruction.SCPotential
import HigherReconstruction.SCSquareLine

/-!
# The nonminimal two-arrow line presentation is right equivalent to x²
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

def arrowJac (u : Free k J) := jac (order J) (bare u)

variable [Fintype J] [Fintype K]

theorem right_quotient {u : Free k J} {v : Free k K} (h : Right u v) :
    Nonempty (JacRing (bare u) ≃ₐ[k] JacRing (bare v)) := by
  obtain ⟨F,_,hf⟩ := right_jacobian h
  have hi : (relations (bare u)).map F.toLinearEquiv.toLinearMap = relations (bare v) :=
    hf.symm
  have hm (a b : Free k J) : F (a*b) = F a * F b := map_mul F a b
  exact ⟨Bilin.descend (relations_two _) (relations_two _) F.toLinearEquiv hm hi⟩

variable [CharZero k]

theorem quadratic_ideal {v : Free k A} (φ : JacRing (bare v) ≃ₐ[k] Line k) :
    ∃ F : Free k A ≃ₐ[k] Free k A,
      (∀ a, proj k (F a) = φ (πFree (bare v) a)) ∧
      arrowJac (F v) = arrowJac (sq k) := by
  obtain ⟨F,hF⟩ := straighten (φ.toAlgHom.comp (πFree (bare v)))
    (φ.surjective.comp (πFree_surjective _))
  refine ⟨F,hF,?_⟩
  unfold arrowJac
  rw [←inSeries_J,←inSeries_J]
  apply congrArg inSeries
  apply Submodule.ext
  intro b
  obtain ⟨a,rfl⟩ := F.surjective b
  rw [sq_kernel,hF,AlgHom.comp_apply]
  change F a ∈ Jsub (bare (F v)) ↔ φ (πFree (bare v) a) = 0
  rw [←map_zero φ,φ.injective.eq_iff,jac_ker]
  exact change_jacobian F v a

theorem quadratic (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {v : Free k A} (h : Van 1 v) (φ : JacRing (bare v) ≃ₐ[k] Line k) :
    Right v (sq k) := by
  obtain ⟨F,_,he⟩ := quadratic_ideal φ
  refine conjugated _ _ F AlgEquiv.refl ?_
  change JetWitness (F v) (sq k)
  apply tower_of_homogeneous (formal_criterion ch nul)
    (positive_weights (p:=1) (q:=1) (by decide) (by decide))
  · exact change_order F (no_linear h φ.toAlgHom)
  · exact sq_order k
  · exact he
  · change Homogeneous _ (arrowJac (F v))
    rw [he]
    exact pure_jacobian (asFormal (sq k)).property (sq_weight k)

theorem quadratic_iff (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {v : Free k A} (h : Van 1 v) :
    Nonempty (JacRing (bare v) ≃ₐ[k] Line k) ↔ Right v (sq k) := by
  refine ⟨fun ⟨φ⟩ => quadratic ch nul h φ,?_⟩
  intro he
  obtain ⟨hq⟩ := right_quotient he
  exact ⟨hq.trans (square_line k)⟩

#print axioms quadratic_ideal
#print axioms quadratic
#print axioms quadratic_iff
end HigherReconstruction.PCDual.GZ.Jacobi.Single
