import HigherReconstruction.IFResolved

/-!
# One right K-projective source for every target and every cohomological degree
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap HHArityCone
open FiniteQuotient Matlis IsLocalRing
universe u
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 35000
variable {k R Λ E : Type u} [Field k] [CommRing R] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]





section
variable (third : ThirdProjective Λᵐᵒᵖ)
  (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
  [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
  [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]

/-- This choice is independent of p and Y; X carries its original
right action (equivalently a left action by Λᵐᵒᵖ). -/
def sourceResolution : HHBarMap.Resolution (algebra k Λ) (rightAct k Λ X) :=
  Classical.choose (Ord.realize (Ord.shape k Λ) 3 (third X))

theorem bounded : Ord.Bounded (sourceResolution (k:=k) third X) 3 :=
  Classical.choose_spec (Ord.realize (Ord.shape k Λ) 3 (third X))

def viaSource (p : ℤ) :
    Ext k Λ X Y p ≃ₗ[k] ResolvedH (sourceResolution third X) (rightAct k Λ Y) p :=
  normalToResolved (sourceResolution third X) (rightAct k Λ Y) p

theorem source_above (p : ℤ) (hp : 3 < p) :
    Subsingleton (ResolvedH (sourceResolution third X) (rightAct k Λ Y) p) := by
  let D := sourceResolution (k:=k) third X
  let W := rightAct k Λ Y
  haveI : Subsingleton ((linearResolved D W).V (p-1+1)) :=
    Ord.cochains_zero W D (bounded third X) (by omega)
  change Subsingleton (ResolvedH D W p)
  unfold ResolvedH LinearSystem.H
  exact (Submodule.mkQ_surjective _).subsingleton

theorem source_three [FiniteDimensional k X] [FiniteDimensional k Y]
    (du : OnLengths R k Λ E) :
    letI := over R Λᵐᵒᵖ X
    letI := commute R Λᵐᵒᵖ X
    Nonempty (ResolvedH (sourceResolution third X) (rightAct k Λ Y) 3 ≃ₗ[k]
      ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[R] E)) := by
  letI := over R Λᵐᵒᵖ X
  letI := commute R Λᵐᵒᵖ X
  letI := over_tower (k:=k) R Λᵐᵒᵖ X
  letI := over R Λᵐᵒᵖ Y
  letI := over_tower (k:=k) R Λᵐᵒᵖ Y
  letI := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ X
  letI := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ Y
  have hx := ResidueDual.Series.finite_nil k (V:=X) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
  have hy := ResidueDual.Series.finite_nil k (V:=Y) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
  exact du X Y hx hy (sourceResolution third X) (bounded third X)

include third in
theorem bound : GlobalBound k Λ := by
  intro X Y _ _ _ _ _ _ _ _ p hp
  haveI := source_above (k:=k) third X Y p hp
  exact (viaSource third X Y p).injective.subsingleton

include third in
theorem matlis (du : OnLengths R k Λ E) : RightMatlisCY R k Λ E := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  obtain ⟨e⟩ := source_three third X Y du
  exact ⟨(viaSource third X Y 3).trans e⟩

#print axioms sourceResolution
#print axioms bounded
#print axioms viaSource
#print axioms source_above
#print axioms source_three
#print axioms bound
#print axioms matlis
end

end HigherReconstruction.PeifferBar.NCCR.IW

