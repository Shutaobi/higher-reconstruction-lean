import D5ActualWallCechTensorLadder

/-! An exact row with flat right term is pure. This checks arbitrary
tensor factors by a free presentation, not by assuming them flat. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B C : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)
variable [hC : Module.Flat R C]

include hC in
theorem actualTensor_injective_of_flatQuotient
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Injective (i.rTensor M) := by
  let F := M →₀ R
  let q : F →ₗ[R] M := Finsupp.linearCombination R (id : M → M)
  have hq : Function.Surjective q := by
    intro m
    exact ⟨Finsupp.single m 1, by simp [q]⟩
  let N := LinearMap.ker q
  let k : N →ₗ[R] F := N.subtype
  have hk : Function.Injective k := N.injective_subtype
  have hpres : Function.Exact k q := by
    intro f
    constructor
    · intro h
      exact ⟨⟨f, h⟩, rfl⟩
    · rintro ⟨⟨f, hf⟩, rfl⟩
      exact hf
  letI : Module.Flat R F := inferInstanceAs (Module.Flat R (M →₀ R))
  have hF : Function.Injective (i.rTensor F) :=
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  have hC : Function.Injective (k.lTensor C) :=
    Module.Flat.lTensor_preserves_injective_linearMap k hk
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  have hx0 : (i.rTensor M) x = 0 := hx
  obtain ⟨xF, hxF⟩ := LinearMap.lTensor_surjective A hq x
  have hqB : (q.lTensor B) ((i.rTensor F) xF) = 0 := by
    rw [← actualTensor_ladder i q xF, hxF, hx0]
  obtain ⟨yN, hyN⟩ := (_root_.lTensor_exact B hpres hq _).mp hqB
  have hpF : (p.rTensor F).comp (i.rTensor F) = 0 := by
    rw [← LinearMap.rTensor_comp, hex.linearMap_comp_eq_zero, LinearMap.rTensor_zero]
  have hy0 : (p.rTensor N) yN = 0 := by
    apply hC
    rw [map_zero, ← actualTensor_ladder p k yN, hyN]
    change ((p.rTensor F).comp (i.rTensor F)) xF = 0
    rw [hpF, LinearMap.zero_apply]
  obtain ⟨aN, haN⟩ := (_root_.rTensor_exact N hex hp _).mp hy0
  have hNF : k.lTensor A aN = xF := by
    apply hF
    rw [actualTensor_ladder i k aN, haN, hyN]
  calc
    x = q.lTensor A xF := hxF.symm
    _ = q.lTensor A (k.lTensor A aN) := congrArg (q.lTensor A) hNF.symm
    _ = 0 := (_root_.lTensor_exact A hpres hq _).mpr ⟨aN, rfl⟩

#print axioms actualTensor_injective_of_flatQuotient
end HigherReconstruction.D5ActualWallFlatCech
end
