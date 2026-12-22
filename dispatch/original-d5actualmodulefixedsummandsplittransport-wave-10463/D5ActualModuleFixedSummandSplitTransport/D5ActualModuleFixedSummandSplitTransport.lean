import D5ActualModuleIdempotentFixedSummand

/-! An actual split summand has the native fixed kernel of its
projector as its unique realization with that inclusion. Such a
split can be reframed through an actual isomorphism of ambient
module sheaves, keeping the original inclusion read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {L P Q : X.Modules}

def nativeActualModuleFixedSummandFromSplit
    (a : L ⟶ P) (b : P ⟶ L) (split : a ≫ b = 𝟙 L)
    (e : P ⟶ P) (read : b ≫ a = e) :
    {f : L ≅ nativeActualModuleFixedSummand e // f.hom ≫ nativeActualModuleFixedInclusion e = a} := by
  have ha : a ≫ e = a := by rw [← read, ← Category.assoc, split, Category.id_comp]
  have he : e ≫ e = e := by
    calc
      _ = (b ≫ a) ≫ (b ≫ a) := by rw [read]
      _ = b ≫ (a ≫ b) ≫ a := by simp only [Category.assoc]
      _ = e := by rw [split, Category.id_comp, read]
  let i := nativeActualModuleFixedInclusion e
  let p := nativeActualModuleFixedProjection e he
  have hpi : p ≫ i = e := nativeActualModuleFixedProjection_projector e he
  have hip : i ≫ p = 𝟙 (nativeActualModuleFixedSummand e) :=
    nativeActualModuleFixedInclusion_split e he
  refine ⟨⟨a ≫ p, i ≫ b, ?_, ?_⟩, ?_⟩
  · calc
      _ = a ≫ (p ≫ i) ≫ b := by simp only [Category.assoc]
      _ = (a ≫ e) ≫ b := by rw [hpi, Category.assoc]
      _ = _ := by rw [ha, split]
  · calc
      _ = i ≫ (b ≫ a) ≫ p := by simp only [Category.assoc]
      _ = (i ≫ e) ≫ p := by rw [read, Category.assoc]
      _ = _ := by rw [nativeActualModuleFixedInclusion_reads e, hip]
  · change (a ≫ p) ≫ i = a
    rw [Category.assoc, hpi, ha]

def nativeActualModuleFixedSummandReframe
    (a : L ⟶ P) (b : P ⟶ L) (split : a ≫ b = 𝟙 L)
    (φ : P ≅ Q) (e : Q ⟶ Q) (square : (b ≫ a) ≫ φ.hom = φ.hom ≫ e) :
    {f : L ≅ nativeActualModuleFixedSummand e //
      f.hom ≫ nativeActualModuleFixedInclusion e = a ≫ φ.hom} := by
  have hl : (a ≫ φ.hom) ≫ (φ.inv ≫ b) = 𝟙 L := by
    calc
      _ = a ≫ (φ.hom ≫ φ.inv) ≫ b := by simp only [Category.assoc]
      _ = _ := by rw [φ.hom_inv_id, Category.id_comp, split]
  have hr : (φ.inv ≫ b) ≫ (a ≫ φ.hom) = e := by
    calc
      _ = φ.inv ≫ ((b ≫ a) ≫ φ.hom) := by simp only [Category.assoc]
      _ = φ.inv ≫ (φ.hom ≫ e) :=
        congrArg (fun g : P ⟶ Q => φ.inv ≫ g) square
      _ = _ := by rw [← Category.assoc, φ.inv_hom_id, Category.id_comp]
  exact nativeActualModuleFixedSummandFromSplit (a ≫ φ.hom) (φ.inv ≫ b) hl e hr

#print axioms nativeActualModuleFixedSummandFromSplit
#print axioms nativeActualModuleFixedSummandReframe
end HigherReconstruction.D5ActualAffine
end
