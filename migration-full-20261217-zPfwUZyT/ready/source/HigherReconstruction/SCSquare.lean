import HigherReconstruction.SCProjection

/-!
# The closed Jacobian ideal of x² is exactly the kernel of the projection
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

def sq (k : Type) [Field k] : Free k A := letter k x * letter k x

theorem sq_mono (k : Type) [Field k] : sq k = mono k [x,x] := by
  rw [sq,←mono_letter,mono_mul]
  rfl

theorem sq_order (k : Type) [Field k] : Van 2 (sq k) :=
  (letter_order k x).prod (letter_order k x)

theorem sq_weight (k : Type) [Field k] : Pure (weights 1 1) (bare (sq k)) 2 := by
  rw [sq_mono]
  exact mono_weight k _ rfl

theorem sq_deriv (k : Type) [Field k] (a : A) :
    D a (sq k) 1 = if a=x then (2:k) • letter k x else 0 := by
  rw [sq,D_product,mul_one,one_mul,D_letter]
  split
  · rw [two_smul]
  · rw [add_zero]

theorem x_mem [CharZero k] :
    letter k x ∈ Jsub (bare (sq k)) := by
  have h := D_generator x (sq k)
  rw [sq_deriv,if_pos rfl] at h
  have h' := Submodule.smul_mem _ (2:k)⁻¹ h
  rwa [inv_smul_smul₀ (show (2:k) ≠ 0 from two_ne_zero)] at h'

theorem sq_le_projection (k : Type) [Field k] :
    Jsub (bare (sq k)) ≤ LinearMap.ker (proj k).toLinearMap := by
  refine all_generators (closed_kernel (proj k)) (sq k) ?_
  intro a
  change proj k (D a (sq k) 1) = 0
  rw [sq_deriv]
  split
  · rw [map_smul,proj_x,smul_zero]
  · rw [map_zero]

theorem killed_by {I : Submodule k (Free k A)} (hI : Chain.Closed I)
    (hx : letter k x ∈ I) (a : Free k A) : a - withY k (proj k a) ∈ I := by
  refine series_induction (P:=fun u => u - withY k (proj k u) ∈ I)
    ?_ ?_ ?_ ?_ ?_ a
  · simp only [map_one,sub_self]
    exact I.zero_mem
  · intro b c hb hc
    rw [map_add,map_add,add_sub_add_comm]
    exact I.add_mem hb hc
  · intro r b hb
    rw [map_smul,map_smul,←smul_sub]
    exact I.smul_mem _ hb
  · intro i b hb
    rw [map_mul,map_mul]
    cases i
    · rw [proj_x,map_zero,zero_mul,sub_zero]
      exact hI.right _ _ hx
    · rw [proj_y,y_z,←mul_sub]
      exact hI.left _ _ hb
  · intro b hb
    apply hI.complete
    intro n
    obtain ⟨u,hu,hv⟩ := hb n
    refine ⟨_,hu,?_⟩
    rw [sub_sub_sub_comm,←map_sub,←map_sub]
    exact hv.sub (order_map _ (order_map _ hv))

theorem sq_kernel [CharZero k] (a : Free k A) :
    a ∈ Jsub (bare (sq k)) ↔ proj k a = 0 := by
  refine ⟨fun h => sq_le_projection k h,?_⟩
  intro h
  have he := killed_by (J_closed _) x_mem a
  rwa [h,map_zero,sub_zero] at he

#print axioms sq_deriv
#print axioms sq_kernel
end HigherReconstruction.PCDual.GZ.Jacobi.Single
