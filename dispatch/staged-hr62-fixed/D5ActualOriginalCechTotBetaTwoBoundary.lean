import D5ActualOriginalCechTotDegreeTwoTerms

/-! The original signed Čech boundary enters total degree two with
primitive (C¹(j)e,0) in the same ordered total degree one. The mixed
coordinate vanishes by the actual j ≫ d₀, not by changing covers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotBetaTwo_boundary_read
    (e : NativeD5OriginalCechSectionSlots K E V 1) :
    nativeD5OriginalCechTotBetaTwo K P V
        (nativeD5OriginalCechSectionDifferential K E V 1 e) =
      nativeD5OriginalCechTotDifferentialOne K P V
        (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e, 0) := by
  let b : NativeD5OriginalCechSectionSlots K P.1.J V 1 :=
    nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e
  let x : NativeD5OriginalCechSectionSlots K P.1.J V 2 :=
    nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2
      (nativeD5OriginalCechSectionDifferential K E V 1 e)
  have hx : x = nativeD5OriginalCechSectionDifferential K P.1.J V 1 b :=
    nativeD5OriginalCechCochainsOnMorphism_differential K P.1.f V 1 e
  have hv : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b = 0 := by
    calc
      _ = nativeD5OriginalCechCochainsOnMorphism K (P.1.f ≫ P.d₀) V 1 e :=
        (nativeD5OriginalCechCochainsOnMorphism_comp K V P.1.f P.d₀ 1 e).symm
      _ = nativeD5OriginalCechCochainsOnMorphism K (0 : E ⟶ P.2.1.J) V 1 e :=
        congrArg (fun q : E ⟶ P.2.1.J => nativeD5OriginalCechCochainsOnMorphism K q V 1 e)
          P.comp_d₀_zero
      _ = 0 := nativeD5OriginalCechCochainsOnMorphism_zero K (M := E) (N := P.2.1.J) V 1 e
  have hmid : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 0 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b = 0 :=
    (congrArg₂ (fun r s : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 => r - s)
      (map_zero (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0)) hv).trans (sub_self 0)
  change (x, (0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1),
      (0 : NativeD5OriginalCechSectionSlots K P.2.2.J V 0)) =
    (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b,
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 0 -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b,
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 0)
  exact Prod.ext hx (Prod.ext hmid.symm
    (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0)).symm)

theorem nativeD5OriginalCechTotBetaTwo_boundary_mem
    (e : NativeD5OriginalCechSectionSlots K E V 1) :
    nativeD5OriginalCechTotBetaTwo K P V
        (nativeD5OriginalCechSectionDifferential K E V 1 e) ∈
      Set.range (nativeD5OriginalCechTotDifferentialOne K P V) :=
  ⟨(nativeD5OriginalCechCochainsOnMorphism K P.1.f V 1 e, 0),
    (nativeD5OriginalCechTotBetaTwo_boundary_read K P V e).symm⟩

#print axioms nativeD5OriginalCechTotBetaTwo_boundary_read
#print axioms nativeD5OriginalCechTotBetaTwo_boundary_mem
end HigherReconstruction.D5ActualAffine
end
