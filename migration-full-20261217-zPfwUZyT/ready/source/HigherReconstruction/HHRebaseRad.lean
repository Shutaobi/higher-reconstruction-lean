import HigherReconstruction.HHRebaseSimple
import HigherReconstruction.HHPrimitiveRadical

/-!
# Functoriality of the two-sided radical under the specified φ

Neither ring is assumed commutative, and the central choices on the
two sides are irrelevant here. The generators of JM+MJ agree as
sets. The spans agree because φ ⊗ φᵒᵖ is surjective.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


def env : Env k R ≃ₐ[k] Env k S :=
  Algebra.TensorProduct.congr φ (AlgEquiv.op φ)

theorem env_tmul (x y : R) :
    env φ (x ⊗ₜ[k] op y) = φ x ⊗ₜ[k] op (φ y) := by
  rw [env,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
  rfl

theorem env_left (r : R) : env φ (leftIncl k R r) = leftIncl k S (φ r) := by
  change env φ (r ⊗ₜ[k] op (1:R)) = φ r ⊗ₜ[k] op (1:S)
  rw [env_tmul,map_one]

theorem env_right (r : R) : env φ (rightIncl k R (op r)) = rightIncl k S (op (φ r)) := by
  change env φ ((1:R) ⊗ₜ[k] op r) = (1:S) ⊗ₜ[k] op (φ r)
  rw [env_tmul,map_one]

theorem radical {r : R} (hr : r ∈ Ring.jacobson R) : φ r ∈ Ring.jacobson S := by
  letI : RingHomSurjective φ.toRingEquiv.toRingHom := ⟨φ.surjective⟩
  exact Ring.le_comap_jacobson φ.toRingEquiv.toRingHom hr

theorem radical_iff (r : R) : φ r ∈ Ring.jacobson S ↔ r ∈ Ring.jacobson R := by
  refine ⟨fun h => ?_,radical φ⟩
  simpa using radical φ.symm h

variable {X : Type u} [AddCommGroup X] [Module (Env k S) X]

theorem action_left (r : R) (x : X) :
    letI := restriction (env φ) X
    leftIncl k R r • x = leftIncl k S (φ r) • x := by
  change env φ (leftIncl k R r) • x = _
  rw [env_left]

theorem action_right (r : R) (x : X) :
    letI := restriction (env φ) X
    rightIncl k R (op r) • x = rightIncl k S (op (φ r)) • x := by
  change env φ (rightIncl k R (op r)) • x = _
  rw [env_right]

variable (X)
theorem generators :
    letI := restriction (env φ) X
    radGenerators k R X = radGenerators k S X := by
  letI := restriction (env φ) X
  apply Set.ext
  intro y
  constructor
  · rintro ⟨r,hr,x,l|l⟩
    · exact ⟨φ r,radical φ hr,x,.inl (l.trans (action_left φ r x))⟩
    · exact ⟨φ r,radical φ hr,x,.inr (l.trans (action_right φ r x))⟩
  · rintro ⟨s,hs,x,l⟩
    obtain ⟨r,rfl⟩ := φ.surjective s
    refine ⟨r,(radical_iff φ r).mp hs,x,?_⟩
    rwa [action_left φ, action_right φ]

theorem rad_map :
    letI := restriction (env φ) X
    letI : RingHomSurjective (env φ).toRingEquiv.toRingHom := ⟨(env φ).surjective⟩
    (bimRad k R X).map (forget (env φ) X) = bimRad k S X := by
  letI := restriction (env φ) X
  letI : RingHomSurjective (env φ).toRingEquiv.toRingHom := ⟨(env φ).surjective⟩
  rw [bimRad,Submodule.map_span,generators φ X]
  exact congrArg (Submodule.span (Env k S)) (Set.image_id _)

theorem mem_rad (x : X) :
    letI := restriction (env φ) X
    x ∈ bimRad k R X ↔ x ∈ bimRad k S X := by
  letI := restriction (env φ) X
  rw [← rad_map φ X]
  constructor
  · intro h
    exact ⟨x,h,rfl⟩
  · rintro ⟨y,hy,e⟩
    exact (show y = x from e) ▸ hy

end HigherReconstruction.HHPrimitive.Rebase
