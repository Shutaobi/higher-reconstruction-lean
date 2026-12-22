import HigherReconstruction.D5GeoCompletedChartMarked
import HigherReconstruction.D5GeoCompletedChartTarget

/-! Factor out the original ordered augmentation as a dependent
implication. Its conclusion uses the vanishing on Γ deduced from
that particular augmentation's injectivity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

section
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    {m : ℕ} {E : Finset (Fin m) → Type u}
    [∀ s, Ring (E s)] [∀ s, Algebra (Cartan K) (E s)] [∀ s, Algebra (Ambient K) (E s)]
    [∀ s, IsScalarTower (Cartan K) (Ambient K) (E s)]
    (read : ∀ s : Intersection m 0, Γ →ₐ[Ambient K] E s.val)
    (ρ : StrictRestrictions (B:=Ambient K) (E:=E))
    (family : ∀ s : Finset (Fin m), s.Nonempty → OnFamily (K:=K) (E s))
    (T F : Finset (Fin m) → Type u) [∀ s, CommRing (T s)] [∀ s, Algebra (Cartan K) (T s)]
    [∀ s, AddCommGroup (F s)] [∀ s, Module (T s) (F s)]
    [∀ s, Module (Cartan K) (F s)] [∀ s, IsScalarTower (Cartan K) (T s) (F s)]
local notation "B" => Cartan K

def fromOriginalAugmentation (v : Option Moment.V → Γ) : Prop :=
  ∀ (ac : Augmented (M:=fun n => Slots E (n+1))
      ((augmentationAlg E read).restrictScalars B).toLinearMap ((Cech.delta ρ.edges 0).restrictScalars B)
      (fun n => (Cech.delta ρ.edges (n+1)).restrictScalars B)),
    nativeCoherent (M:=fun n => Slots E (n+1)) c mark (on_global read family ac.inject)
      (on_slots family 0) (fun n => on_slots family (n+1)) (augmentationAlg E read)
      (Cech.delta ρ.edges 0) (fun n => Cech.delta ρ.edges (n+1)) v

#print axioms fromOriginalAugmentation

include T F in
theorem carriesOnCover
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (T s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s))
    (chart : ∀ s : Finset (Fin m), s.Nonempty → E s ≃ₗ[B] Module.End (T s) (F s)) :
    fromOriginalAugmentation c mark read ρ family v :=
  fun ac => original_cover c mark read ρ family T F v idem flat fin proj chart ac

#print axioms carriesOnCover
end
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! No separate endomorphism-module frame: the original Čech terms
here really are the endomorphism rings of the projective chart
modules. The scalar relation is that of a chart over the marked
universal target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 11000
attribute [local instance high] Algebra.toModule

section
variable {K T F : Type u} [Field K] [CommRing T] [Algebra (Ambient K) T]
    [Algebra (Total K) T] [IsScalarTower (Ambient K) (Total K) T]
    [AddCommGroup F] [Module T F] [Module (Ambient K) F]
    [IsScalarTower (Ambient K) T F]

theorem chart_end_on_target :
    OnFamily (K:=K) (Module.End T F) := by
  intro f
  apply LinearMap.ext
  intro x
  change universalH K • f x = 0
  rw [← IsScalarTower.algebraMap_smul T (universalH K),
    IsScalarTower.algebraMap_apply (Ambient K) (Total K) T,universal_zero,map_zero,zero_smul]
#print axioms chart_end_on_target

end

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    {m : ℕ} (T F : Finset (Fin m) → Type u)
    [∀ s, CommRing (T s)] [∀ s, Algebra (Cartan K) (T s)] [∀ s, Algebra (Ambient K) (T s)]
    [∀ s, Algebra (Total K) (T s)] [∀ s, IsScalarTower (Ambient K) (Total K) (T s)]
    [∀ s, AddCommGroup (F s)] [∀ s, Module (T s) (F s)]
    [∀ s, Module (Cartan K) (F s)] [∀ s, IsScalarTower (Cartan K) (T s) (F s)]
    [∀ s, Module (Ambient K) (F s)] [∀ s, IsScalarTower (Ambient K) (T s) (F s)]
    [∀ s, IsScalarTower (Cartan K) (Ambient K) (F s)]
    (read : ∀ t : Intersection m 0, Γ →ₐ[Ambient K] Module.End (T t.val) (F t.val))
    (ρ : StrictRestrictions (B:=Ambient K) (E:=fun s => Module.End (T s) (F s)))
local notation "B" => Cartan K

def allChartEquations : ∀ s : Finset (Fin m), s.Nonempty → OnFamily (K:=K) (Module.End (T s) (F s)) :=
  fun s _ => chart_end_on_target (K:=K) (T:=T s) (F:=F s)

#print axioms allChartEquations

theorem end_cover
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (T s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s)) :
    fromOriginalAugmentation (E:=fun s => Module.End (T s) (F s)) c mark read ρ
      (allChartEquations (K:=K) T F) v :=
  carriesOnCover (E:=fun s => Module.End (T s) (F s)) c mark read ρ
    (allChartEquations (K:=K) T F) T F v idem flat fin proj (fun _ _ => LinearEquiv.refl B _)

#print axioms end_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
