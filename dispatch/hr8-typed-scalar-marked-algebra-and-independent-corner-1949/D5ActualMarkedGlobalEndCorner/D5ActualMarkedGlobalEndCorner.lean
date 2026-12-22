import D5ActualMarkedUnitSplitSheafReadback

/-! The true corner of the endomorphism ring of the same T is cut out
by the originally specified O summand. Its corner unit is e₀, not
the ambient identity of End(T); this is not a subalgebra with the
ambient identity. This direction needs neither affineness of X nor
a new choice of a split bundle. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {T : X.Modules}
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)

def actualMarkedGlobalCornerLift (f : End (nativeStructureModule X)) : End T :=
  p ≫ f ≫ j

def actualMarkedGlobalCornerRead (f : End T) : End (nativeStructureModule X) :=
  j ≫ f ≫ p

theorem actualMarkedGlobalCorner_read_lift
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (f : End (nativeStructureModule X)) :
    actualMarkedGlobalCornerRead j p (actualMarkedGlobalCornerLift j p f) = f := by
  calc
    _ = (j ≫ p) ≫ f ≫ (j ≫ p) := by
      simp only [actualMarkedGlobalCornerRead, actualMarkedGlobalCornerLift, Category.assoc]
    _ = _ := by rw [split, Category.id_comp, Category.comp_id]

theorem actualMarkedGlobalCorner_lift_read (e₀ : End T) (mark : p ≫ j = e₀) (f : End T) :
    actualMarkedGlobalCornerLift j p (actualMarkedGlobalCornerRead j p f) = e₀ ≫ f ≫ e₀ := by
  calc
    _ = (p ≫ j) ≫ f ≫ (p ≫ j) := by
      simp only [actualMarkedGlobalCornerRead, actualMarkedGlobalCornerLift, Category.assoc]
    _ = _ := by rw [mark]

theorem actualMarkedGlobalCornerLift_id (e₀ : End T) (mark : p ≫ j = e₀) :
    actualMarkedGlobalCornerLift j p (𝟙 (nativeStructureModule X)) = e₀ := by
  change p ≫ 𝟙 (nativeStructureModule X) ≫ j = e₀
  rw [Category.id_comp, mark]

theorem actualMarkedGlobalCornerLift_comp
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (f g : End (nativeStructureModule X)) :
    actualMarkedGlobalCornerLift j p (f ≫ g) =
      actualMarkedGlobalCornerLift j p f ≫ actualMarkedGlobalCornerLift j p g := by
  calc
    _ = p ≫ f ≫ (j ≫ p) ≫ g ≫ j := by
      simp only [actualMarkedGlobalCornerLift, split, Category.id_comp, Category.assoc]
    _ = _ := by simp only [actualMarkedGlobalCornerLift, Category.assoc]

def actualMarkedGlobalCornerEquiv
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) :
    End (nativeStructureModule X) ≃ {f : End T // e₀ ≫ f ≫ e₀ = f} where
  toFun f :=
    ⟨actualMarkedGlobalCornerLift j p f,
      ((actualMarkedGlobalCorner_lift_read j p e₀ mark (actualMarkedGlobalCornerLift j p f)).symm).trans
        (congrArg (actualMarkedGlobalCornerLift j p) (actualMarkedGlobalCorner_read_lift j p split f))⟩
  invFun f := actualMarkedGlobalCornerRead j p f.val
  left_inv := actualMarkedGlobalCorner_read_lift j p split
  right_inv f := Subtype.ext ((actualMarkedGlobalCorner_lift_read j p e₀ mark f.val).trans f.property)

#print axioms actualMarkedGlobalCorner_read_lift
#print axioms actualMarkedGlobalCorner_lift_read
#print axioms actualMarkedGlobalCornerLift_id
#print axioms actualMarkedGlobalCornerLift_comp
#print axioms actualMarkedGlobalCornerEquiv
end HigherReconstruction.D5ActualAffine
end
