import D5ActualOriginalCechCokernelDegreeOneClosed

/-! Two lift choices for the same actual quotient section give degree-one
witnesses differing by a boundary in the very same original signed
Čech complex. No derived or sheaf-splitting premise is used. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {E I : (literalSixChartScheme K).Modules} (j : E ⟶ I) [Mono j]
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCokernelDegreeOne_independence
    (z : chartSections V (cokernel j))
    (b b' : NativeD5OriginalCechSectionSlots K I V 0)
    (hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z)
    (hb' : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π j) V 0 b' =
      nativeD5OriginalCechSectionAugmentation K (cokernel j) V z)
    (c c' : NativeD5OriginalCechSectionSlots K E V 1)
    (hc : nativeD5OriginalCechCochainsOnMorphism K j V 1 c =
      nativeD5OriginalCechSectionDifferential K I V 0 b)
    (hc' : nativeD5OriginalCechCochainsOnMorphism K j V 1 c' =
      nativeD5OriginalCechSectionDifferential K I V 0 b') :
    ∃ a : NativeD5OriginalCechSectionSlots K E V 0,
      nativeD5OriginalCechSectionDifferential K E V 0 a = c - c' := by
  let q := cokernel.π j
  let w : NativeD5OriginalCechSectionSlots K I V 0 := b - b'
  have hw : nativeD5OriginalCechCochainsOnMorphism K q V 0 w = 0 := by
    change nativeD5OriginalCechCochainsOnMorphism K q V 0 (b - b') = 0
    rw [map_sub, hb, hb', sub_self]
  have h (s : Intersection 6 0) :
      ∃ x : NativeD5OriginalCechSectionCoefficient K E V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K j V s.val x = w s := by
    let W := nativeD5OriginalCechWindow K V s.val
    have hz : q.val.app (op W) (w s) = 0 :=
      (nativeD5OriginalCechCoefficientOnMorphism_read K q V s.val (w s)).symm.trans (congrFun hw s)
    obtain ⟨x, hx⟩ := nativeActualModuleCokernel_sectionPreimage j (op W) (w s) hz
    exact ⟨x, (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val x).trans hx⟩
  choose a ha using h
  let d := nativeD5OriginalCechSectionDifferential K E V 0 a
  have hmap : nativeD5OriginalCechCochainsOnMorphism K j V 1 d =
      nativeD5OriginalCechCochainsOnMorphism K j V 1 (c - c') := by
    change nativeD5OriginalCechCochainsOnMorphism K j V 1
        (nativeD5OriginalCechSectionDifferential K E V 0 a) = _
    rw [nativeD5OriginalCechCochainsOnMorphism_differential, map_sub, hc, hc']
    exact (congrArg (nativeD5OriginalCechSectionDifferential K I V 0) (funext ha)).trans
      (map_sub (nativeD5OriginalCechSectionDifferential K I V 0) b b')
  refine ⟨a, ?_⟩
  change d = c - c'
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  exact nativeActualModuleMono_sectionInjective j (op W)
    ((nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val (d s)).symm.trans
      ((congrFun hmap s).trans (nativeD5OriginalCechCoefficientOnMorphism_read K j V s.val ((c - c') s))))

#print axioms nativeD5OriginalCechCokernelDegreeOne_independence
end HigherReconstruction.D5ActualAffine
end
