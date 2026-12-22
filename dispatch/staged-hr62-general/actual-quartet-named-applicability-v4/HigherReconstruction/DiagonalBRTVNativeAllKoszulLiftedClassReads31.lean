import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictClosedFac31

/-! Literal closed-map coverage and actual split cone tests in the
same Hom-raised source of the chosen common Drinfeld quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZeroStrictClosedFac_map_surj31 liftHZeroStrictClosedFac_cone31)
universe u t w
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

/-- The output type is the fixed-label specialization of the checked
closed factory, retaining the very map of the native lifted ingress. -/
def nativeAllKoszulRawLiftedClass_surj31 {A B : KoszulBounded31 F} :=
  liftHZeroStrictClosedFac_map_surj31 (T:=L) (A:=A) (B:=B) id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))

theorem nativeAllKoszulRawConeClosedClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L).ConeOverClass31 (X:=A) (Y:=B)
      (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) (nativeKoszulCone31 f) :=
  ⟨nativeAllKoszulConeTest31 f,
    congrArg (fun z : (L).ZMap A B 0 => Table.degreeZero z) (nativeAllKoszulConeTest_f31 f),
    nativeAllKoszulConeRepresents31 f⟩

def nativeAllKoszulLiftedConeOverRawClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :=
  liftHZeroStrictClosedFac_cone31 (T:=L) (A:=A) (B:=B) id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    f (nativeAllKoszulRawConeClosedClass31 f)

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
#print axioms nativeAllKoszulRawConeClosedClass31
#print axioms nativeAllKoszulLiftedConeOverRawClass31
#print axioms nativeAllKoszulLiftedHZeroDescendNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
