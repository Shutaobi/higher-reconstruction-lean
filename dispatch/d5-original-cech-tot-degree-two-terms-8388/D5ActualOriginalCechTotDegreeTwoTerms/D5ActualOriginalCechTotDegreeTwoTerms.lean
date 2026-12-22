import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws

/-! Actual ordered total degree one and two, with the sign (-1)^p on
the original vertical arrow in horizontal degree p. These are the same
products evaluated in the signed second-cokernel theorem, not a new
choice of differentials. The outgoing degree-two map is separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private def originalTotOnePair
    {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (db : A →+ C) (da : B →+ D) (u : A →+ D) (v : B →+ E) :
    A × B →+ C × D × E where
  toFun x := (db x.1, (da x.2 - u x.1, v x.2))
  map_zero' := Prod.ext (map_zero db)
    (Prod.ext ((congrArg₂ (fun s t : D => s - t) (map_zero da) (map_zero u)).trans (sub_self _))
      (map_zero v))
  map_add' x y := Prod.ext (map_add db x.1 y.1)
    (Prod.ext ((congrArg₂ (fun s t : D => s - t) (map_add da x.2 y.2) (map_add u x.1 y.1)).trans
      (add_sub_add_comm (da x.2) (da y.2) (u x.1) (u y.1))) (map_add v x.2 y.2))

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K) E)
variable (V : (literalSixChartScheme K).Opens)

abbrev NativeD5OriginalCechTotDegreeOne :=
  NativeD5OriginalCechSectionSlots K P.1.J V 1 × NativeD5OriginalCechSectionSlots K P.2.1.J V 0

abbrev NativeD5OriginalCechTotDegreeTwo :=
  NativeD5OriginalCechSectionSlots K P.1.J V 2 ×
    NativeD5OriginalCechSectionSlots K P.2.1.J V 1 ×
    NativeD5OriginalCechSectionSlots K P.2.2.J V 0

def nativeD5OriginalCechTotDifferentialOne :
    NativeD5OriginalCechTotDegreeOne K P V →+ NativeD5OriginalCechTotDegreeTwo K P V :=
  originalTotOnePair
    (nativeD5OriginalCechSectionDifferential K P.1.J V 1).toAddMonoidHom
    (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0).toAddMonoidHom
    (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1)
    (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0)

def nativeD5OriginalCechTotAlphaTwo :
    chartSections V P.2.2.J →+ NativeD5OriginalCechTotDegreeTwo K P V :=
  (AddMonoidHom.inr _ _).comp ((AddMonoidHom.inr _ _).comp
    (nativeD5OriginalCechSectionAugmentation K P.2.2.J V).toAddMonoidHom)

def nativeD5OriginalCechTotBetaTwo :
    NativeD5OriginalCechSectionSlots K E V 2 →+ NativeD5OriginalCechTotDegreeTwo K P V :=
  (AddMonoidHom.inl _ _).comp (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2)

#print axioms nativeD5OriginalCechTotDifferentialOne
#print axioms nativeD5OriginalCechTotAlphaTwo
#print axioms nativeD5OriginalCechTotBetaTwo
end HigherReconstruction.D5ActualAffine
end
