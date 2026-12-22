import HigherReconstruction.SCLine

/-!
# The split projection forgetting x, and closed kernels of completed substitutions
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

variable [Fintype J] [Fintype K]

theorem closed_kernel (f : Free k J →ₐ[k] Free k K) :
    Chain.Closed (LinearMap.ker f.toLinearMap) where
  left := by
    intro a b hb
    change f b = 0 at hb
    change f (a*b) = 0
    rw [map_mul,hb,mul_zero]
  right := by
    intro a b ha
    change f a = 0 at ha
    change f (a*b) = 0
    rw [map_mul,ha,zero_mul]
  complete := by
    intro a ha
    change f a = 0
    apply Van.zero_of_all
    intro n
    obtain ⟨b,hb,hv⟩ := ha n
    change f b = 0 at hb
    have h := order_map f hv
    rwa [map_sub,hb,sub_zero] at h

def z (k : Type) [Field k] : Line k := letter k ()

def withY (k : Type) [Field k] : Line k →ₐ[k] Free k A :=
  rename k (fun _ => y)

def projArrows (k : Type) [Field k] (a : A) : Line k := if a then z k else 0

theorem proj_order (k : Type) [Field k] (a : A) : Van 1 (projArrows k a) := by
  cases a
  · exact van_zero k Unit 1
  · exact letter_order k ()

def proj (k : Type) [Field k] : Free k A →ₐ[k] Line k := hom (proj_order k)

theorem proj_x (k : Type) [Field k] : proj k (letter k x) = 0 :=
  hom_letter (proj_order k) x

theorem proj_y (k : Type) [Field k] : proj k (letter k y) = z k :=
  hom_letter (proj_order k) y

theorem y_z (k : Type) [Field k] : withY k (z k) = letter k y :=
  rename_letter _ _ _

theorem proj_withY (a : Line k) : proj k (withY k a) = a := by
  have he : (proj k).comp (withY k) = AlgHom.id k (Line k) := by
    apply equal_on_letters
    intro i
    cases i
    change proj k (withY k (z k)) = z k
    rw [y_z,proj_y]
  exact DFunLike.congr_fun he a

#print axioms closed_kernel
#print axioms proj_withY
end HigherReconstruction.PCDual.GZ.Jacobi.Single
