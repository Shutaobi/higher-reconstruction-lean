import D5ActualOriginalCechTotDegreeTwoTerms
import D5ActualInjectiveColumnSecondCokernelTail

/-! The outgoing map of the same original ordered total degree two.
The sign (-1)^p on the vertical arrow at horizontal degrees p=2,1,0
gives the signs +,-,+ below. The last arrow is the literal tail of P. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private def originalTotTwoTriple
    {A B C D E F G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    (dx : A →+ D) (dy : B →+ E) (u : A →+ E)
    (dz : C →+ F) (v : B →+ F) (w : C →+ G) :
    A × B × C →+ D × E × F × G where
  toFun x := (dx x.1, dy x.2.1 + u x.1, dz x.2.2 - v x.2.1, w x.2.2)
  map_zero' := Prod.ext (map_zero dx)
    (Prod.ext ((congrArg₂ (fun s t : E => s + t) (map_zero dy) (map_zero u)).trans (add_zero 0))
      (Prod.ext ((congrArg₂ (fun s t : F => s - t) (map_zero dz) (map_zero v)).trans (sub_self _))
        (map_zero w)))
  map_add' x y := Prod.ext (map_add dx x.1 y.1)
    (Prod.ext ((congrArg₂ (fun s t : E => s + t) (map_add dy x.2.1 y.2.1) (map_add u x.1 y.1)).trans
      (add_add_add_comm (dy x.2.1) (dy y.2.1) (u x.1) (u y.1)))
      (Prod.ext ((congrArg₂ (fun s t : F => s - t) (map_add dz x.2.2 y.2.2) (map_add v x.2.1 y.2.1)).trans
        (add_sub_add_comm (dz x.2.2) (dz y.2.2) (v x.2.1) (v y.2.1))) (map_add w x.2.2 y.2.2)))

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

abbrev NativeD5OriginalCechTotDegreeThree :=
  NativeD5OriginalCechSectionSlots K P.1.J V 3 ×
    NativeD5OriginalCechSectionSlots K P.2.1.J V 2 ×
    NativeD5OriginalCechSectionSlots K P.2.2.J V 1 ×
    NativeD5OriginalCechSectionSlots K next.J V 0

def nativeD5OriginalCechTotDifferentialTwo :
    NativeD5OriginalCechTotDegreeTwo K P V →+ NativeD5OriginalCechTotDegreeThree K P next V :=
  originalTotTwoTriple
    (nativeD5OriginalCechSectionDifferential K P.1.J V 2).toAddMonoidHom
    (nativeD5OriginalCechSectionDifferential K P.2.1.J V 1).toAddMonoidHom
    (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2)
    (nativeD5OriginalCechSectionDifferential K P.2.2.J V 0).toAddMonoidHom
    (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1)
    (nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0)

theorem nativeD5OriginalCechTotDifferentialOne_apply
    (w : NativeD5OriginalCechTotDegreeOne K P V) :
    nativeD5OriginalCechTotDifferentialOne K P V w =
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1 w.1,
       nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 w.2 -
         nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 w.1,
       nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 w.2) := rfl

theorem nativeD5OriginalCechTotDifferentialTwo_apply
    (w : NativeD5OriginalCechTotDegreeTwo K P V) :
    nativeD5OriginalCechTotDifferentialTwo K P next V w =
      (nativeD5OriginalCechSectionDifferential K P.1.J V 2 w.1,
       nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 w.2.1 +
         nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 w.1,
       nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 w.2.2 -
         nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 w.2.1,
       nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0 w.2.2) := rfl

#print axioms nativeD5OriginalCechTotDifferentialTwo
#print axioms nativeD5OriginalCechTotDifferentialOne_apply
#print axioms nativeD5OriginalCechTotDifferentialTwo_apply
end HigherReconstruction.D5ActualAffine
end
