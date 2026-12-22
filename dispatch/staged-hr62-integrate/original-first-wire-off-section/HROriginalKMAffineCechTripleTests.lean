import HROriginalKMAffineCechTriangle

/-! The ordinary triple equation on the actual affine Čech
intersection is equivalent to the same equation on every
compatible affine test. Both directions use the actual pair
pullbacks; there is no assumption about affine-test detection. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HROriginalKMAffineSpecRead
universe u
variable {X : Scheme.{u}} (T : Diagram X)

def Diagram.NativeTripleEquation (x : T.AB) (y : T.BD) (z : T.AD) : Prop :=
  (nativeSpecMapRead T.toAB).hom x + (nativeSpecMapRead T.toBD).hom y = (nativeSpecMapRead T.toAD).hom z

def Diagram.TestTripleEquation (x : T.AB) (y : T.BD) (z : T.AD) : Prop :=
  ∀ {W : CommRingCat.{u}} (a : Spec W ⟶ Spec T.A) (b : Spec W ⟶ Spec T.B) (d : Spec W ⟶ Spec T.D)
    (hab : a ≫ T.iA = b ≫ T.iB) (hbd : b ≫ T.iB = d ≫ T.iD),
    (nativeSpecMapRead (T.pbAB.lift a b hab)).hom x + (nativeSpecMapRead (T.pbBD.lift b d hbd)).hom y =
      (nativeSpecMapRead (T.pbAD.lift a d (hab.trans hbd))).hom z

theorem Diagram.tripleThird_is_actualLift :
    T.pbAD.lift T.toA T.toD T.triple_ad = T.toAD := by
  apply T.pbAD.hom_ext
  · rw [T.pbAD.lift_fst]
    exact T.triple_isPullback.w
  · rw [T.pbAD.lift_snd]
    rfl

private theorem first_is_actualLift (h : T.toA ≫ T.iA = T.toB ≫ T.iB) :
    T.pbAB.lift T.toA T.toB h = T.toAB := by
  apply T.pbAB.hom_ext
  · rw [T.pbAB.lift_fst]; rfl
  · rw [T.pbAB.lift_snd]; rfl

theorem Diagram.testTripleEquation_iff (x : T.AB) (y : T.BD) (z : T.AD) :
    T.TestTripleEquation x y z ↔ T.NativeTripleEquation x y z := by
  constructor
  · intro h
    have hT := h T.toA T.toB T.toD T.triple_ab T.triple_bd
    have h₀ := first_is_actualLift T T.triple_ab
    have h₁ : T.pbBD.lift T.toB T.toD T.triple_bd = T.toBD := rfl
    have h₂ : T.pbAD.lift T.toA T.toD (T.triple_ab.trans T.triple_bd) = T.toAD :=
      T.tripleThird_is_actualLift
    rw [h₀,h₁,h₂] at hT
    exact hT
  · intro h W a b d hab hbd
    let w₀ := T.pbAB.lift a b hab
    let w₁ := T.pbAD.lift a d (hab.trans hbd)
    have hw : w₀ ≫ T.abA = w₁ ≫ T.adA :=
      (T.pbAB.lift_fst a b hab).trans (T.pbAD.lift_fst a d (hab.trans hbd)).symm
    let v := T.triple_isPullback.lift w₀ w₁ hw
    have e₀ : v ≫ T.toAB = w₀ := T.triple_isPullback.lift_fst w₀ w₁ hw
    have e₁ : v ≫ T.toAD = w₁ := T.triple_isPullback.lift_snd w₀ w₁ hw
    have e₂ : T.pbBD.lift b d hbd = v ≫ T.toBD := by
      apply T.pbBD.hom_ext
      · calc
          _ = b := T.pbBD.lift_fst b d hbd
          _ = w₀ ≫ T.abB := (T.pbAB.lift_snd a b hab).symm
          _ = (v ≫ T.toAB) ≫ T.abB := congrArg (fun u => u ≫ T.abB) e₀.symm
          _ = _ := by simp only [Category.assoc, T.toBD_fst, Diagram.toB]
      · calc
          _ = d := T.pbBD.lift_snd b d hbd
          _ = w₁ ≫ T.adD := (T.pbAD.lift_snd a d (hab.trans hbd)).symm
          _ = (v ≫ T.toAD) ≫ T.adD := congrArg (fun u => u ≫ T.adD) e₁.symm
          _ = _ := by simp only [Category.assoc, T.toBD_snd, Diagram.toD]
    change (nativeSpecMapRead w₀).hom x + (nativeSpecMapRead (T.pbBD.lift b d hbd)).hom y =
      (nativeSpecMapRead w₁).hom z
    rw [← e₀,← e₁,e₂]
    simp only [nativeSpecMapRead_comp]
    let φ := (nativeSpecMapRead v).hom
    change φ ((nativeSpecMapRead T.toAB).hom x) + φ ((nativeSpecMapRead T.toBD).hom y) =
      φ ((nativeSpecMapRead T.toAD).hom z)
    rw [← φ.map_add]
    exact congrArg φ h

#print axioms Diagram.tripleThird_is_actualLift
#print axioms Diagram.testTripleEquation_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
