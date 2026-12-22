import HigherReconstruction.PeifferKoszulLinear
import HigherReconstruction.PeifferKoszulSigns
import HigherReconstruction.PeifferKoszulExt

/-! # A skew-equivariant projective Koszul resolution and its top quotient -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

open RegularOps PeifferBar.NCCR
namespace Semi
variable (Y : Auslander W r) (t : Semi r F) (d : RegularOps S F)

structure Augmentation (X : Type u) [AddCommGroup X] [Module Λᵐᵒᵖ X] where
  p : F →+ X
  linear : ∀ a x, p (a • x) = Y.coefficients a • p x
  sign : ∀ x, p (t.τ x) = op Y.z • p x
  onto : Function.Surjective p
  ker : ∀ x, p x = 0 ↔ ∃ y, d.first y = x

variable {Y t d} {X : Type u} [AddCommGroup X] [Module Λᵐᵒᵖ X]
  (o : t.Oriented d) (a : Augmentation Y t d X)

namespace Augmentation
set_option maxHeartbeats 1000000
def koszul :
    letI := Y.skewAction t
    letI := Y.skewAction t.wedge
    LengthThree Λᵐᵒᵖ X F (Three F) (Three F) F := by
  letI := Y.skewAction t
  letI := Y.skewAction t.wedge
  exact {
    aug := Y.towards t a.p a.linear a.sign
    d₁ := Y.equivariant t.wedge t d.first o.first
    d₂ := Y.equivariant t.wedge t.wedge (d.second.comp cycle) o.second
    d₃ := Y.equivariant t t.wedge ((rotate (S:=S)).comp d.third) o.third
    onto := a.onto
    first := a.ker
    second := by
      intro x
      change d.first x = 0 ↔ ∃ y, d.second (cycle (S:=S) y) = x
      rw [d.first_exact]
      exact ⟨fun ⟨y,e⟩ => ⟨rotate (S:=S) y,e⟩,fun ⟨y,e⟩ => ⟨cycle (S:=S) y,e⟩⟩
    third := by
      intro x
      change d.second (cycle (S:=S) x) = 0 ↔ ∃ z, rotate (S:=S) (d.third z) = x
      rw [d.second_exact]
      exact ⟨fun ⟨z,e⟩ => ⟨z,congrArg (rotate (S:=S)) e⟩,
        fun ⟨z,e⟩ => ⟨z,congrArg (cycle (S:=S)) e⟩⟩
    inject := fun _ _ e => d.third_injective (congrArg (cycle (S:=S)) e) }

variable [Module k X] [IsScalarTower k Λᵐᵒᵖ X] [IsScalarTower k S F]
    [Module.Projective S F] [NeZero (2:k)] [Nontrivial Λ]
    (V : Type u) [AddCommGroup V] [Module k V] [Module Λᵐᵒᵖ V] [IsScalarTower k Λᵐᵒᵖ V]

include a o in
theorem top :
    letI := Y.skewAction t
    letI := Y.skewAction t.wedge
    letI := Y.skewTower t
    letI := Y.skewTower t.wedge
    ∃ q : (F →ₗ[Λᵐᵒᵖ] V) →ₗ[k] Ext k Λ X V 3, Function.Surjective q ∧
      ∀ f, q f = 0 ↔ ∃ g : Three F →ₗ[Λᵐᵒᵖ] V,
        ∀ x, g (-d.y x,d.x x,d.z x) = f x := by
  letI := Y.skewAction t
  letI := Y.skewAction t.wedge
  letI := Y.skewTower t
  letI := Y.skewTower t.wedge
  letI := Y.skewProjective t
  letI := Y.skewProjective t.wedge
  let L := a.koszul o
  refine ⟨Ord.projectTop (k:=k) L V,Ord.projectTop_surjective L,fun f => ?_⟩
  rw [Ord.projectTop_zero L f]
  exact ⟨fun ⟨g,e⟩ => ⟨g,fun x => LinearMap.congr_fun e x⟩,
    fun ⟨g,e⟩ => ⟨g,LinearMap.ext e⟩⟩

#print axioms koszul
#print axioms top
end Augmentation
end Semi
end HigherReconstruction.ResidueDual.Node
