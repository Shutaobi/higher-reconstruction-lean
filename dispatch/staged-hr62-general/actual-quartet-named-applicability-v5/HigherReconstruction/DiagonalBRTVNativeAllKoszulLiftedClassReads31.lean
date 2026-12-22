import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassValueMap31

/-! Read the same actual all-K degree-zero classes in the Hom-raised table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u t w
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

theorem nativeAllKoszulRawLiftedClass_surj31 {A B : KoszulBounded31 F} :
    Function.Surjective ((nativeAllKoszulFullRawLiftedHZero31 F).map (X:=A) (Y:=B)) := by
  intro x
  obtain ⟨f,hf⟩ := nativeAllKoszulLiftedStrictValue_surj31 (A:=A) (B:=B) x
  exact ⟨f,(nativeAllKoszulLiftedStrictValue_map31 f).trans hf⟩

theorem nativeAllKoszulLiftedConeOverRawClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (liftTable (L)).ConeOverClass31 (X:=A) (Y:=B)
      ((nativeAllKoszulFullRawLiftedHZero31 F).map f) (nativeKoszulCone31 f) := by
  rw [nativeAllKoszulLiftedStrictValue_map31]
  exact nativeAllKoszulLiftedStrictValue_cone31 f

def nativeAllKoszulLiftedHZeroDescendNatIso31 {C : Type t} [CategoryTheory.Category.{w} C]
    (G H : Table.OriginalHZeroObj31 (liftTable (L)) ⥤ C)
    (e : nativeAllKoszulFullRawLiftedHZero31 F ⋙ G ≅ nativeAllKoszulFullRawLiftedHZero31 F ⋙ H) :
    G ≅ H :=
  NatIso.ofComponents (fun A => e.app A.val) (by
    intro A B x
    obtain ⟨f,hf⟩ := nativeAllKoszulRawLiftedClass_surj31 (A:=A.val) (B:=B.val) x
    have h := e.hom.naturality f
    change G.map ((nativeAllKoszulFullRawLiftedHZero31 F).map f) ≫ (e.app B.val).hom =
      (e.app A.val).hom ≫ H.map ((nativeAllKoszulFullRawLiftedHZero31 F).map f) at h
    simpa only [hf] using h)

#print axioms nativeAllKoszulRawLiftedClass_surj31
#print axioms nativeAllKoszulLiftedConeOverRawClass31
#print axioms nativeAllKoszulLiftedHZeroDescendNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
