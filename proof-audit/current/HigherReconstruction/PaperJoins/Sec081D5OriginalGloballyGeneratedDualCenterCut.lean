import Mathlib.CategoryTheory.Category.Basic

/-! The exact centre-injectivity step on the globally generated dual
tautological bundle. The generating family lives in that same category.
No injectivity or surjectivity of the corner map is assumed. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open CategoryTheory
universe v u w
variable {C : Type u} [Category.{v} C] {O T : C}

/-- For a central endomorphism of T, the single free-corner read controls
its action on every geometric section O → T. -/
theorem originalCentralReadOnEverySection22
    (inc : O ⟶ T) (ret : T ⟶ O) (split : inc ≫ ret = 𝟙 O)
    (a b : T ⟶ T) (ca : ∀ h : T ⟶ T, h ≫ a = a ≫ h)
    (cb : ∀ h : T ⟶ T, h ≫ b = b ≫ h)
    (he : inc ≫ a ≫ ret = inc ≫ b ≫ ret) (s : O ⟶ T) :
    s ≫ a = s ≫ b := by
  have recover (q : T ⟶ T) (cq : ∀ h : T ⟶ T, h ≫ q = q ≫ h) :
      (inc ≫ q ≫ ret) ≫ inc = inc ≫ q := by
    calc
      _ = inc ≫ (q ≫ (ret ≫ inc)) := by simp only [Category.assoc]
      _ = inc ≫ ((ret ≫ inc) ≫ q) := congrArg (fun z => inc ≫ z) (cq _).symm
      _ = ((inc ≫ ret) ≫ inc) ≫ q := by simp only [Category.assoc]
      _ = inc ≫ q := by rw [split, Category.id_comp]
  have ev := (recover a ca).symm.trans ((congrArg (fun z => z ≫ inc) he).trans (recover b cb))
  have slide (q : T ⟶ T) (cq : ∀ h : T ⟶ T, h ≫ q = q ≫ h) :
      s ≫ q = (inc ≫ q) ≫ (ret ≫ s) := by
    calc
      _ = ((inc ≫ ret) ≫ s) ≫ q := by rw [split, Category.id_comp]
      _ = inc ≫ ((ret ≫ s) ≫ q) := by simp only [Category.assoc]
      _ = inc ≫ (q ≫ (ret ≫ s)) := congrArg (fun z => inc ≫ z) (cq _)
      _ = (inc ≫ q) ≫ (ret ≫ s) := by rw [Category.assoc]
  exact (slide a ca).trans ((congrArg (fun z => z ≫ (ret ≫ s)) ev).trans (slide b cb).symm)

/-- A generating family of sections of T (in the application T is the
*dual* tautological tilting bundle) separates central endomorphisms by
the original split free summand; joint epimorphy is only required of all
these sections, not of the one free-summand inclusion. -/
theorem originalGloballyGeneratedDualCenterCut22
    {I : Type w} (sections : I → (O ⟶ T))
    (joint : ∀ f g : T ⟶ T, (∀ i, sections i ≫ f = sections i ≫ g) → f = g)
    (inc : O ⟶ T) (ret : T ⟶ O) (split : inc ≫ ret = 𝟙 O)
    (a b : T ⟶ T) (ca : ∀ h : T ⟶ T, h ≫ a = a ≫ h)
    (cb : ∀ h : T ⟶ T, h ≫ b = b ≫ h)
    (he : inc ≫ a ≫ ret = inc ≫ b ≫ ret) : a = b :=
  joint a b (fun i => originalCentralReadOnEverySection22 inc ret split a b ca cb he (sections i))

#print axioms originalCentralReadOnEverySection22
#print axioms originalGloballyGeneratedDualCenterCut22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
