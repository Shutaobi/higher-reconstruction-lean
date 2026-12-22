import HigherReconstruction.PeifferNodeTensor
import HigherReconstruction.PeifferNodeJet

/-! # The axis functional on the actual balanced tensor product
It reads the a-coordinate to first order on Λe and the b-coordinate
on eΛ. Well-definedness on the d₂ quotient is the balancing identity.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]
open Reflection
variable (P : r.Axes)

def fst : W.L →ₗ[k] O k :=
  (LinearMap.fst k _ _).comp ((jet P).comp (LinearEquiv.ofBijective Y.linL Y.bijL).symm.toLinearMap)

def snd : W.R →ₗ[k] O k :=
  (LinearMap.snd k _ _).comp ((jet P).comp (LinearEquiv.ofBijective Y.linR Y.bijR).symm.toLinearMap)

def axisPair : W.L →ₗ[k] W.R →ₗ[k] O k :=
  LinearMap.mk₂ k (fun u v => Y.fst P u * Y.snd P v)
    (by intros;simp only [map_add,add_mul])
    (by intros;simp only [map_smul,smul_mul_assoc])
    (by intros;simp only [map_add,mul_add])
    (by intros;simp only [map_smul,mul_smul_comm])

theorem axisPair_apply (x y : S) :
    Y.axisPair P (Y.linL x) (Y.linR y) = (jet P x).1 * (jet P y).2 := by
  let L := LinearEquiv.ofBijective Y.linL Y.bijL
  let R := LinearEquiv.ofBijective Y.linR Y.bijR
  change (jet P (L.symm (L x))).1 * (jet P (R.symm (R y))).2 = _
  rw [L.symm_apply_apply,R.symm_apply_apply]

theorem axis_descends :
    ∃! g : W.D →ₗ[k] O k, ∀ (x : W.L) (y : W.R), g (W.π (x ⊗ₜ[k] y)) = Y.axisPair P x y := by
  apply (W.balanced_tensor _).mpr
  intro l c u
  obtain ⟨x,rfl⟩ := Y.bijL.2 l
  obtain ⟨y,rfl⟩ := Y.bijR.2 u
  obtain ⟨z,e,h⟩ := Y.corner c
  rw [Y.lc x c z e,Y.cr y c z h,Y.axisPair_apply,Y.axisPair_apply,
    jet_fixed P z,jet_fixed P z]
  change r.eval z.val*(jet P x).1*(jet P y).2 = (jet P x).1*(r.eval z.val*(jet P y).2)
  rw [mul_assoc,mul_left_comm]

def β : W.D →ₗ[k] O k := (Y.axis_descends P).exists.choose

theorem β_apply (x y : S) :
    Y.β P (W.π (Y.linL x ⊗ₜ[k] Y.linR y)) = (jet P x).1 * (jet P y).2 := by
  exact ((Y.axis_descends P).exists.choose_spec _ _).trans (Y.axisPair_apply P _ _)

#print axioms β_apply
end Auslander
end HigherReconstruction.ResidueDual.Node
