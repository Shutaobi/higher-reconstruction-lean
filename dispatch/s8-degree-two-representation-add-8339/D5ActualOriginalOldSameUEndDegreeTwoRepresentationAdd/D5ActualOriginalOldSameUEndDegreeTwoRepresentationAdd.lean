import D5ActualOriginalOldSameUEndDegreeTwoRepresentation

/-! The actual witness equations on the original ordered cover are
additive. This concerns the same three cochain arrows and augmentation,
not a new choice of representing sections or a derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem degreeTwo_witness_sum {A B C : Type*} [AddMonoid A] [AddMonoid B] [AddMonoid C]
    (f : A →+ C) (g : B →+ C) (x x' : A) (y y' : B)
    (h : f x = g y) (h' : f x' = g y') : f (x + x') = g (y + y') :=
  (map_add f x x').trans
    ((congrArg₂ (fun s t : C => s + t) h h').trans (map_add g y y').symm)

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : @NativeActualModuleInjectiveCokernelColumn (literalSixChartScheme K) E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechDegreeTwoRepresentsOn_add
    (z z' : chartSections V (cokernel P.2.1.f))
    (c c' : NativeD5OriginalCechSectionSlots K E V 2)
    (h : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z c)
    (h' : nativeD5OriginalCechDegreeTwoRepresentsOn K P V z' c') :
    nativeD5OriginalCechDegreeTwoRepresentsOn K P V (z + z') (c + c') := by
  unfold nativeD5OriginalCechDegreeTwoRepresentsOn at h h' ⊢
  obtain ⟨a, b, hq, hd, hj⟩ := h
  obtain ⟨a', b', hq', hd', hj'⟩ := h'
  let Q := nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0
  let A := nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V
  let dA := nativeD5OriginalCechSectionDifferential K P.2.1.J V 0
  let D := nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1
  let dB := nativeD5OriginalCechSectionDifferential K P.1.J V 1
  let J := nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2
  exact ⟨a + a', b + b',
    degreeTwo_witness_sum Q A.toAddMonoidHom a a' z z' hq hq',
    degreeTwo_witness_sum dA.toAddMonoidHom D a a' b b' hd hd',
    degreeTwo_witness_sum dB.toAddMonoidHom J b b' c c' hj hj'⟩

#print axioms nativeD5OriginalCechDegreeTwoRepresentsOn_add
end HigherReconstruction.D5ActualAffine
end
