import HROriginalKMNativeBaseChangeAtlasSwap

/-! Construct the genuine three-open intersections for the same
base-changed atlas. The cyclic comparison is forced by the actual
three chart legs in the original scheme and the new base. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u v
variable {X S A W : Scheme.{u}} {C : Scheme.OpenCover.{v} X} {p : X ⟶ S} {q : A ⟶ S}
variable (D : ChartData C p q)

abbrev newTriple (a b c : C.I₀) : Scheme.{u} :=
  pullback (newPairLeft D a b) (newPairLeft D a c)

def newTripleZero (a b c : C.I₀) : newTriple D a b c ⟶ D.chart a :=
  pullback.fst (newPairLeft D a b) (newPairLeft D a c) ≫ newPairLeft D a b

def newTripleOne (a b c : C.I₀) : newTriple D a b c ⟶ D.chart b :=
  pullback.fst (newPairLeft D a b) (newPairLeft D a c) ≫ newPairRight D a b

def newTripleTwo (a b c : C.I₀) : newTriple D a b c ⟶ D.chart c :=
  pullback.snd (newPairLeft D a b) (newPairLeft D a c) ≫ newPairRight D a c

theorem newTripleZero_alt (a b c : C.I₀) :
    pullback.snd (newPairLeft D a b) (newPairLeft D a c) ≫ newPairLeft D a c = newTripleZero D a b c :=
  (pullback.condition (f := newPairLeft D a b) (g := newPairLeft D a c)).symm

private theorem newTriple_old_one (a b c : C.I₀) :
    newTripleZero D a b c ≫ chartIntoOld D a = newTripleOne D a b c ≫ chartIntoOld D b := by
  simp only [newTripleZero, newTripleOne, Category.assoc, newPair_agrees_in_old]

private theorem newTriple_old_two (a b c : C.I₀) :
    newTripleZero D a b c ≫ chartIntoOld D a = newTripleTwo D a b c ≫ chartIntoOld D c := by
  rw [← newTripleZero_alt]
  simp only [newTripleTwo, Category.assoc, newPair_agrees_in_old]

private theorem newTriple_scalar_one (a b c : C.I₀) :
    newTripleOne D a b c ≫ D.scalar b = newTripleZero D a b c ≫ D.scalar a := by
  simp only [newTripleOne, newTripleZero, Category.assoc, newPairRight_scalar]

private theorem newTriple_scalar_two (a b c : C.I₀) :
    newTripleTwo D a b c ≫ D.scalar c = newTripleZero D a b c ≫ D.scalar a := by
  rw [← newTripleZero_alt]
  simp only [newTripleTwo, Category.assoc, newPairRight_scalar]

private def newTripleRotateFirstPair (a b c : C.I₀) : newTriple D a b c ⟶ newPair D b c :=
  newPairLift D b c (newTripleOne D a b c) (newTripleTwo D a b c)
    ((newTriple_old_one D a b c).symm.trans (newTriple_old_two D a b c))

private def newTripleRotateSecondPair (a b c : C.I₀) : newTriple D a b c ⟶ newPair D b a :=
  pullback.fst (newPairLeft D a b) (newPairLeft D a c) ≫ newPairSwap D a b

private theorem newTripleRotateFirstPair_left (a b c : C.I₀) :
    newTripleRotateFirstPair D a b c ≫ newPairLeft D b c = newTripleOne D a b c :=
  newPairLift_left _ _ _ _ _ _

private theorem newTripleRotateFirstPair_right (a b c : C.I₀) :
    newTripleRotateFirstPair D a b c ≫ newPairRight D b c = newTripleTwo D a b c :=
  newPairLift_right _ _ _ _ _ _
    ((newTriple_scalar_one D a b c).trans (newTriple_scalar_two D a b c).symm)

private theorem newTripleRotateSecondPair_left (a b c : C.I₀) :
    newTripleRotateSecondPair D a b c ≫ newPairLeft D b a = newTripleOne D a b c := by
  simp only [newTripleRotateSecondPair, Category.assoc, newPairSwap_left, newTripleOne]

private theorem newTripleRotateSecondPair_right (a b c : C.I₀) :
    newTripleRotateSecondPair D a b c ≫ newPairRight D b a = newTripleZero D a b c := by
  simp only [newTripleRotateSecondPair, Category.assoc, newPairSwap_right, newTripleZero]

def newTripleRotate (a b c : C.I₀) : newTriple D a b c ⟶ newTriple D b c a :=
  pullback.lift (newTripleRotateFirstPair D a b c) (newTripleRotateSecondPair D a b c)
    ((newTripleRotateFirstPair_left D a b c).trans (newTripleRotateSecondPair_left D a b c).symm)

theorem newTripleRotate_fac (a b c : C.I₀) :
    newTripleRotate D a b c ≫ pullback.snd (newPairLeft D b c) (newPairLeft D b a) =
      pullback.fst (newPairLeft D a b) (newPairLeft D a c) ≫ newPairSwap D a b :=
  pullback.lift_snd _ _ _

theorem newTripleRotate_zero (a b c : C.I₀) :
    newTripleRotate D a b c ≫ newTripleZero D b c a = newTripleOne D a b c := by
  rw [newTripleZero, ← Category.assoc]
  have hh : newTripleRotate D a b c ≫ pullback.fst (newPairLeft D b c) (newPairLeft D b a) =
      newTripleRotateFirstPair D a b c := pullback.lift_fst _ _ _
  rw [hh, newTripleRotateFirstPair_left]

theorem newTripleRotate_one (a b c : C.I₀) :
    newTripleRotate D a b c ≫ newTripleOne D b c a = newTripleTwo D a b c := by
  rw [newTripleOne, ← Category.assoc]
  have hh : newTripleRotate D a b c ≫ pullback.fst (newPairLeft D b c) (newPairLeft D b a) =
      newTripleRotateFirstPair D a b c := pullback.lift_fst _ _ _
  rw [hh, newTripleRotateFirstPair_right]

theorem newTripleRotate_two (a b c : C.I₀) :
    newTripleRotate D a b c ≫ newTripleTwo D b c a = newTripleZero D a b c := by
  rw [newTripleTwo, ← Category.assoc]
  exact (congrArg (fun m => m ≫ newPairRight D b a) (newTripleRotate_fac D a b c)).trans
    (newTripleRotateSecondPair_right D a b c)

theorem newTriple_hom_ext (a b c : C.I₀) {m n : W ⟶ newTriple D a b c}
    (h₀ : m ≫ newTripleZero D a b c = n ≫ newTripleZero D a b c)
    (h₁ : m ≫ newTripleOne D a b c = n ≫ newTripleOne D a b c)
    (h₂ : m ≫ newTripleTwo D a b c = n ≫ newTripleTwo D a b c) : m = n := by
  apply pullback.hom_ext
  · apply newPair_hom_ext D a b
    · simpa only [Category.assoc, newTripleZero] using h₀
    · simpa only [Category.assoc, newTripleOne] using h₁
  · apply newPair_hom_ext D a c
    · simpa only [Category.assoc, newTripleZero_alt] using h₀
    · simpa only [Category.assoc, newTripleTwo] using h₂

theorem newTripleRotate_cocycle (a b c : C.I₀) :
    newTripleRotate D a b c ≫ newTripleRotate D b c a ≫ newTripleRotate D c a b = 𝟙 _ := by
  apply newTriple_hom_ext D a b c
  · simp only [Category.assoc, newTripleRotate_zero, newTripleRotate_one, newTripleRotate_two, Category.id_comp]
  · simp only [Category.assoc, newTripleRotate_zero, newTripleRotate_one, newTripleRotate_two, Category.id_comp]
  · simp only [Category.assoc, newTripleRotate_zero, newTripleRotate_one, newTripleRotate_two, Category.id_comp]

#print axioms newTripleRotate_fac
#print axioms newTripleRotate_zero
#print axioms newTripleRotate_one
#print axioms newTripleRotate_two
#print axioms newTripleRotate_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
