import HigherReconstruction.SCLine

/-!
# The unweighted one-loop zero model and actual completed Ginzburg identification
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

variable [Fintype J] {W : Series k J}

theorem zero_jacobian (k J : Type) [Field k] [Fintype J] :
    jac (order J) (0 : Series k J) = ⊥ := OneLoop.zero_jac

def zeroQuotient (k J : Type) [Field k] [Fintype J] :
    Free k J ≃ₐ[k] JacRing (0 : Series k J) := by
  refine AlgEquiv.ofBijective (πFree 0) ⟨?_,πFree_surjective _⟩
  intro a b h
  have he : πFree (0 : Series k J) (a-b) = 0 := by rw [map_sub,h,sub_self]
  rw [jac_ker,zero_jacobian,Submodule.mem_bot] at he
  exact sub_eq_zero.mp (Subtype.ext he)

theorem zero_normal (k J : Type) [Field k] :
    Normal (bouquet J) (0 : Series k J) := fun _ => Submodule.zero_mem _

theorem line_right [CharZero k] (h : Normal (bouquet J) W) (φ : JacRing W ≃ₐ[k] Line k) :
    Right (potential h) (0 : Line k) := by
  obtain ⟨_,he⟩ := line_unique h φ
  obtain ⟨F,_⟩ := presentation_lift h φ (freePres k Unit)
  have hz : potential h = 0 := Subtype.ext he
  apply right_mk F
  rw [hz,map_zero]
  intro n
  refine ⟨0,Submodule.zero_mem _,?_⟩
  intro w _
  rw [sub_self]

theorem line_iso [CharZero k] (G : Gamma (bouquet J) W) (H : Gamma (bouquet Unit) (0 : Series k Unit))
    (φ : JacRing W ≃ₐ[k] Line k) : Nonempty (Extension.Iso G H) :=
  KY.kellerYang k G H (line_right G.normal φ)

#print axioms zeroQuotient
#print axioms line_right
#print axioms line_iso
end HigherReconstruction.PCDual.GZ.Jacobi.Single
