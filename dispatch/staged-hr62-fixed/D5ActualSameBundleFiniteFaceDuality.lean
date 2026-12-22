import D5ActualFiniteProjectiveDoubleDual
import D5ActualCechEndSectionFaces
import D5ActualDualBundleMarkedChartEnd

/-! Discharge the local double-dual hypothesis on every literal actual
nonempty face, using the actual same bundle's finite projectivity.
A genuine dual-bundle identification on the face is still supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}

theorem actualFace_reflexive (P : NativeActualCechLocalizedFaces U T)
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    Module.IsReflexive (X.presheaf.obj (op (nativeAtlasFiniteIntersection U s)))
      (chartSections (nativeAtlasFiniteIntersection U s) T) := by
  let W := nativeAtlasFiniteIntersection U s
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Module.Finite A (chartSections W T) := P.fin s hs
  letI : Module.Projective A (chartSections W T) := P.proj s hs
  exact actualFiniteProjective_reflexive A (chartSections W T)

def actualFace_dualChartEnd (P : NativeActualCechLocalizedFaces U T)
    (s : Finset (Fin m)) (hs : s.Nonempty)
    (d : NativeActualChartDualFrame (nativeAtlasFiniteIntersection U s) N T) :
    (NativeActualEndOnOpen T (nativeAtlasFiniteIntersection U s))ᵐᵒᵖ
      ≃ₐ[X.presheaf.obj (op (nativeAtlasFiniteIntersection U s))]
        NativeActualEndOnOpen N (nativeAtlasFiniteIntersection U s) := by
  letI := P.actualFace_reflexive s hs
  exact nativeActualDualChartEnd (nativeAtlasFiniteIntersection U s) d

#print axioms actualFace_reflexive
#print axioms actualFace_dualChartEnd
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
