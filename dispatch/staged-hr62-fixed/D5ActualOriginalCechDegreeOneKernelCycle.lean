import D5ActualOriginalCechCochainKernelFromSections
import D5ActualOriginalCechSectionDifferentialSquare

/-! The actual ordered Čech connecting cocycle in degree one. If a
degree-one lift of a closed cochain is supplied, its differential is
the image of a closed degree-two cochain of the literal kernel.
This is not a claim about vanishing of the kernel cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules}
variable (g : M ⟶ N) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCochain_degreeOneLift_kernelCycle
    (b : NativeD5OriginalCechSectionSlots K M V 1)
    (c : NativeD5OriginalCechSectionSlots K N V 1)
    (hb : nativeD5OriginalCechCochainsOnMorphism K g V 1 b = c)
    (hc : nativeD5OriginalCechSectionDifferential K N V 1 c = 0) :
    ∃ z : NativeD5OriginalCechSectionSlots K (kernel g) V 2,
      nativeD5OriginalCechCochainsOnMorphism K (kernel.ι g) V 2 z =
        nativeD5OriginalCechSectionDifferential K M V 1 b ∧
      nativeD5OriginalCechSectionDifferential K (kernel g) V 2 z = 0 := by
  let f := nativeD5OriginalCechSectionDifferential K N V 1
  let x := nativeD5OriginalCechSectionDifferential K M V 1 b
  have hx : nativeD5OriginalCechCochainsOnMorphism K g V 2 x = 0 := by
    calc
      _ = f (nativeD5OriginalCechCochainsOnMorphism K g V 1 b) :=
        nativeD5OriginalCechCochainsOnMorphism_differential K g V 1 b
      _ = f c := congrArg (fun y : NativeD5OriginalCechSectionSlots K N V 1 => f y) hb
      _ = 0 := hc
  obtain ⟨z, hz⟩ := nativeD5OriginalCechCochainsOnMorphism_kernel_preimage K g V 2 x hx
  let j := kernel.ι g
  letI : Mono j := inferInstanceAs (Mono (kernel.ι g))
  let J := nativeD5OriginalCechCochainsOnMorphism K j V 3
  let d := nativeD5OriginalCechSectionDifferential K M V 2
  have dxb : d x = 0 :=
    DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K M V 1) b
  refine ⟨z, hz, nativeD5OriginalCechCochainsOnMorphism_injective_of_mono K j V 3 ?_⟩
  calc
    J (nativeD5OriginalCechSectionDifferential K (kernel g) V 2 z) =
        d (nativeD5OriginalCechCochainsOnMorphism K j V 2 z) :=
      nativeD5OriginalCechCochainsOnMorphism_differential K j V 2 z
    _ = d x := congrArg (fun y : NativeD5OriginalCechSectionSlots K M V 2 => d y) hz
    _ = 0 := dxb
    _ = J 0 := (map_zero J).symm

#print axioms nativeD5OriginalCechCochain_degreeOneLift_kernelCycle
end HigherReconstruction.D5ActualAffine
end
