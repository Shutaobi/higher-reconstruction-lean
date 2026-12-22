import D5ActualOriginalOldSameUEndDegreeTwoCokernel
import D5ActualModuleMonoSectionInjectivity

/-! The corrected difference of the two pair lifts lies in the first
literal cokernel kernel. All equalities use the original face maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechCochainsOnMorphism_injective_of_mono
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) [Mono q]
    (V : (literalSixChartScheme K).Opens) (n : ℕ) :
    Function.Injective (nativeD5OriginalCechCochainsOnMorphism K q V n) := by
  intro x y h
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  have hs : q.val.app (op W) (x s) = q.val.app (op W) (y s) :=
    (nativeD5OriginalCechCoefficientOnMorphism_read K q V s.val (x s)).symm.trans
      ((congrFun h s).trans (nativeD5OriginalCechCoefficientOnMorphism_read K q V s.val (y s)))
  exact nativeActualModuleMono_sectionInjective q (op W) hs

variable (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoChoicePairDifferenceKilled
    (a a' : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (b b' : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (t : NativeD5OriginalCechSectionSlots K P.1.J V 0)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (ha' : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a' =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b')
    (ht : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t = a' - a) :
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1
      (b' - b - nativeD5OriginalCechSectionDifferential K P.1.J V 0 t) = 0 := by
  let d := nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1
  let D := nativeD5OriginalCechSectionDifferential K P.2.1.J V 0
  let v := nativeD5OriginalCechSectionDifferential K P.1.J V 0 t
  let w : NativeD5OriginalCechSectionSlots K P.1.J V 1 := b' - b - v
  have hD : d v = d b' - d b := by
    calc
      _ = D (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t) :=
        nativeD5OriginalCechCochainsOnMorphism_differential K P.d₀ V 0 t
      _ = D (a' - a) := congrArg (fun x : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 =>
        D x) ht
      _ = D a' - D a := map_sub D a' a
      _ = _ := congrArg₂ (fun x y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 =>
        x - y) ha' ha
  have hw : d w = 0 := by
    calc
      _ = d (b' - b) - d v := map_sub d (b' - b) v
      _ = (d b' - d b) - (d b' - d b) := congrArg₂
        (fun x y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 => x - y)
        (map_sub d b' b) hD
      _ = _ := sub_self _
  let m := nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 1
  have hmw : m (nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 w) = 0 :=
    (nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead K U P V w).trans hw
  letI : Mono P.2.1.f := P.2.1.mono
  exact nativeD5OriginalCechCochainsOnMorphism_injective_of_mono K P.2.1.f V 1
    (hmw.trans (map_zero m).symm)

#print axioms nativeD5OriginalCechCochainsOnMorphism_injective_of_mono
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoChoicePairDifferenceKilled
end HigherReconstruction.D5ActualAffine
end
