import HigherReconstruction.PeifferOrdStep

/-! # Exactness and degree bounds for the enlarged resolution
The preliminary primitive on the tail must be corrected by its own
augmentation before lifting in the projective head. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable {F : Type u} [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  (i : X →ₗ[Λᵐᵒᵖ] F) (D : Resolution P (rightAct k Λ X))

theorem spans : (⨆ j, (prepend i D).weight j) = ⊤ := by
  let L := ⨆ j, (prepend i D).weight j
  have s : (⊤ : Submodule k D.X) ≤ L.comap (LinearMap.inr k F D.X) := by
    rw [← D.spans]
    refine iSup_le fun j z hz => ?_
    apply (le_iSup (prepend i D).weight (j-1))
    change (0,z) ∈ (prepend i D).weight (j-1)
    rw [grade_pair,sub_add_cancel]
    exact ⟨Submodule.zero_mem _,hz⟩
  apply top_unique
  rintro ⟨x,z⟩ _
  have a : (x,0) ∈ L := (le_iSup (prepend i D).weight 0)
    ((grade_pair i D 0 x 0).mpr ⟨at_zero _,Submodule.zero_mem _⟩)
  have b : (0,z) ∈ L := s (Submodule.mem_top (x:=z))
  simpa using L.add_mem a b

theorem bound {n : ℕ} (d : Bounded D n) (j : ℤ) (hj : j < -((n+1:ℕ):ℤ))
    (y : F × D.X) (hy : y ∈ (prepend i D).weight j) : y = 0 := by
  exact Prod.ext (off_zero (P:=P) (X:=F) (i:=j) (by omega) hy.1)
    (d (j+1) (by omega) _ hy.2)

theorem reflect (inj : Function.Injective i) (j : ℤ) (x : F) (z : D.X)
    (grade : (x,z) ∈ (prepend i D).weight j) (cyc : (prepend i D).δ (x,z) = 0)
    (ker : ∃ t, i t = x) : ∃ y ∈ (prepend i D).weight (j-1), (prepend i D).δ y = (x,z) := by
  rw [grade_pair] at grade
  obtain ⟨t,rfl⟩ := ker
  have gt : t ∈ (single P X).weight j := by
    by_cases hj : j=0
    · subst j; exact at_zero _
    · have e := off_zero (X:=F) (P:=P) hj grade.1
      rw [inj (e.trans (map_zero i).symm)]
      exact Submodule.zero_mem _
  rw [δ_pair] at cyc
  obtain ⟨he,hz⟩ := Prod.mk.inj
    (show (i (D.ε z),-D.dg.δ z) = (0,0) from cyc)
  obtain ⟨y,hy,dy⟩ := D.reflect (j+1) z grade.2 (neg_eq_zero.mp hz)
    (inj (he.trans (map_zero i).symm))
  rw [show j+1-1=j by omega] at hy
  obtain ⟨v,hv,dv,ev⟩ := D.lift_weight (i:=j) (s:=t+D.ε y)
    (Submodule.add_mem _ gt (D.ε_grade hy))
  refine ⟨(0,v-y),?_,?_⟩
  · rw [grade_pair,sub_add_cancel]
    exact ⟨Submodule.zero_mem _,Submodule.sub_mem _ hv hy⟩
  · rw [δ_pair,map_sub,ev,add_sub_cancel_right,map_sub,dv,dy,zero_sub,neg_neg]

#print axioms spans
#print axioms reflect
#print axioms bound
end HigherReconstruction.PeifferBar.NCCR.Ord

