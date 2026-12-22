import D5ActualModuleFixedSummandSplitTransport

/-! Actual arrows between different ambient sheaves induce inverse
maps of the fixed kernels when their two literal composites are
the very projectors. The comparison retains the inclusion read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {P Q : X.Modules}

def nativeActualModuleFixedSummandCompareRanks
    (a : P ⟶ Q) (b : Q ⟶ P) (e : P ⟶ P) (f : Q ⟶ Q)
    (he : e ≫ e = e) (hf : f ≫ f = f)
    (ab : a ≫ b = e) (ba : b ≫ a = f) :
    {g : nativeActualModuleFixedSummand e ≅ nativeActualModuleFixedSummand f //
      g.hom ≫ nativeActualModuleFixedInclusion f = nativeActualModuleFixedInclusion e ≫ a} := by
  let i := nativeActualModuleFixedInclusion e
  let p := nativeActualModuleFixedProjection e he
  have hfix : i ≫ e = i := nativeActualModuleFixedInclusion_reads e
  have hip : i ≫ p = 𝟙 (nativeActualModuleFixedSummand e) :=
    nativeActualModuleFixedInclusion_split e he
  have hpi : p ≫ i = e := nativeActualModuleFixedProjection_projector e he
  have hl : (i ≫ a) ≫ (b ≫ p) = 𝟙 (nativeActualModuleFixedSummand e) := by
    calc
      _ = i ≫ (a ≫ b) ≫ p := by simp only [Category.assoc]
      _ = (i ≫ e) ≫ p := by rw [ab, Category.assoc]
      _ = _ := by rw [hfix, hip]
  have hr : (b ≫ p) ≫ (i ≫ a) = f := by
    calc
      _ = b ≫ (p ≫ i) ≫ a := by simp only [Category.assoc]
      _ = b ≫ (a ≫ b) ≫ a := by rw [hpi, ab]
      _ = (b ≫ a) ≫ (b ≫ a) := by simp only [Category.assoc]
      _ = _ := by rw [ba, hf]
  exact nativeActualModuleFixedSummandFromSplit (i ≫ a) (b ≫ p) hl f hr

#print axioms nativeActualModuleFixedSummandCompareRanks
end HigherReconstruction.D5ActualAffine
end
