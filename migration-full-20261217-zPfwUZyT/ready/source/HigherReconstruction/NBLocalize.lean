import HigherReconstruction.NBFrame

/-!
# A scalar factoring through a finite free module implies freeness after inversion
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T G Y : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  [AddCommGroup Y] [Module T Y] (S : Submonoid T)
  (D : Type u) [CommRing D] [Algebra T D] [IsLocalization S D]
  [Module D Y] [IsScalarTower T D Y] (i : G →ₗ[T] Y) [IsLocalizedModule S i]

include S i in
theorem localized_frame (L : Y →ₗ[D] Y) (h : ∀ x, L (i x) = i x) :
    ∀ y, L y = y := by
  intro y
  obtain ⟨⟨x,t⟩,e⟩ := IsLocalizedModule.surj S i y
  have H : algebraMap T D (t:T) • y = i x := by
    rw [IsScalarTower.algebraMap_smul]
    exact e
  apply (IsLocalization.map_units D t).smul_bijective.1
  change algebraMap T D (t:T) • L y = algebraMap T D (t:T) • y
  rw [←map_smul,H,h]

include S i in
theorem localize_factor [IsLocalRing D] (a : S) (h : Factors T G (a:T)) :
    Module.Free D Y := by
  obtain ⟨ι,fin,f,v,hf⟩ := h
  let g : ι → Y →ₗ[D] D := fun j =>
    IsLocalizedModule.mapExtendScalars S i (Algebra.linearMap T D) D (f j)
  have hg : ∀ j x, g j (i x) = algebraMap T D (f j x) :=
    fun j x => IsLocalizedModule.map_apply S i (Algebra.linearMap T D) (f j) x
  obtain ⟨b,hb⟩ := (IsLocalization.map_units D a).exists_left_inv
  let L : Y →ₗ[D] Y := ∑ j, (g j).smulRight (b • i (v j))
  have hL : ∀ x, L (i x) = i x := by
    intro x
    dsimp only [L]
    rw [LinearMap.sum_apply]
    calc
      _ = b • i (∑ j, f j x • v j) := by
        rw [map_sum,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [LinearMap.smulRight_apply,hg,map_smul,smul_comm,
          IsScalarTower.algebraMap_smul]
      _ = _ := by
        rw [hf,map_smul,← IsScalarTower.algebraMap_smul D (a:T),←mul_smul,hb,one_smul]
  apply frame_free (Finset.univ : Finset ι) Y g (fun j => b • i (v j))
  intro y
  have e := localized_frame S D i L hL y
  simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply] at e
  exact e

#print axioms localized_frame
#print axioms localize_factor
end HigherReconstruction.FiniteQuotient.Recognition
