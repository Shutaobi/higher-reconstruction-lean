import D5ActualSameBundleFiniteFaceDuality
import D5ActualSameBundleActualDualFaceCompatibility

/-! Exact restriction square on each ordered nonempty pair of the
same actual atlas for the specified bundle and its actual dual.
Both local double-dual witnesses are supplied by same-bundle
finite projectivity, not a separate reflexivity assumption. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}

theorem actualDualFace_commutes
    (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t)
    (dS : NativeActualChartDualFrame (nativeAtlasFiniteIntersection U s) N T)
    (dT : NativeActualChartDualFrame (nativeAtlasFiniteIntersection U t) N T)
    (e : ∀ (y : chartSections (nativeAtlasFiniteIntersection U s) N)
      (x : chartSections (nativeAtlasFiniteIntersection U s) T),
      dT (nativeActualSectionsRestriction _ _ (nativeAtlasFiniteIntersection_subset U h) N y)
        (nativeActualSectionsRestriction _ _ (nativeAtlasFiniteIntersection_subset U h) T x) =
      (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom (dS y x))
    (f : NativeActualEndOnOpen T (nativeAtlasFiniteIntersection U s)) :
    (Q.face hs h).map (P.actualFace_dualChartEnd s hs dS (MulOpposite.op f)) =
      P.actualFace_dualChartEnd t (hs.mono h) dT (MulOpposite.op ((P.face hs h).map f)) := by
  letI := P.actualFace_reflexive s hs
  letI := P.actualFace_reflexive t (hs.mono h)
  exact nativeActualDualChartEnd_commutes_face (nativeAtlasFiniteIntersection_subset U h)
    (P.denominators hs h) (Q.denominators hs h) (P.ringLoc hs h) (Q.ringLoc hs h)
    (P.modLoc hs h) (Q.modLoc hs h) (P.face hs h) (Q.face hs h) dS dT e f

#print axioms actualDualFace_commutes
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
