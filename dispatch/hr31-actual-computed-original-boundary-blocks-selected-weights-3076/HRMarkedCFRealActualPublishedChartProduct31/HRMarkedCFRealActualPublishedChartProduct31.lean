import HigherReconstruction.HRMarkedCFRealActualNormalizedBoundaryBlock31
import HigherReconstruction.HRMarkedCFRealFaceCanonicalRestriction31

/-! The actual CF compactified Type-(a) chart must read the same
regularized original rows. Once given that geometric identification,
pullback of the integral and Fubini, the two product factors and their
ordering are constructed, not supplied. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
  (V : F.Local (K:=K)) (A : Analytic K k)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

abbrev CFRealOriginalProductDomain31 :=
  (cfRealInnerActualGraph31 F L h).X (K:=K) × (cfRealOuterActualGraph31 F L h).X (K:=K)

structure CFRealActualChartIntegrals31 (C : Local.CFRealFaceActualColumns31 F L h V) where
  chart : CFRealOriginalProductDomain31 (K:=K) F L h → V.X
  integral : (CFRealOriginalProductDomain31 (K:=K) F L h → K) → K
  pullback : V.integrate (fun x => (V.rows x).det) = integral ((fun x => (V.rows x).det) ∘ chart)
  negative : integral (-(fun p => (cfRealInnerActualGraph31 F L h).density p.1 *
      (cfRealOuterActualGraph31 F L h).density p.2)) =
    -integral (fun p => (cfRealInnerActualGraph31 F L h).density p.1 *
      (cfRealOuterActualGraph31 F L h).density p.2)
  sameRows : ∀ x y, (V.rows (chart (x,y))).submatrix (cfRealActualAxes31 F L h) C.axes =
    cfRealActualNormalizedBoundaryRows31 F L h x y
  fubini : integral (fun p => (cfRealInnerActualGraph31 F L h).density p.1 *
      (cfRealOuterActualGraph31 F L h).density p.2) =
    (cfRealInnerActualGraph31 F L h).integral A (cfRealInnerActualGraph31 F L h).density *
      (cfRealOuterActualGraph31 F L h).integral A (cfRealOuterActualGraph31 F L h).density

def cfRealActualChartProduct31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (D : CFRealActualChartIntegrals31 F L h V A C) :
    V.Product A (cfRealInnerActualGraph31 F L h) (cfRealOuterActualGraph31 F L h) where
  axes := C.axes
  permutation := Local.cfRealActualRowPermutation31 F L h V C
  chart := D.chart
  integrate := D.integral
  pullback := D.pullback
  negative := D.negative
  restriction x y := by
    have e := (D.sameRows x y).trans (cfRealActualNormalizedBoundaryBlock31 F L h x y)
    exact Local.cfRealActualProductRestriction31 F L h V C (D.chart (x,y)) x y
      (fun i j => congrArg (fun M : Matrix (CFRealActualAxes31 F L h) (CFRealActualAxes31 F L h) K =>
        M (.inl i) (.inl j)) e)
      (fun i j => congrArg (fun M : Matrix (CFRealActualAxes31 F L h) (CFRealActualAxes31 F L h) K =>
        M (.inr i) (.inr j)) e)
  fubini := D.fubini

omit [LinearOrder K] in
theorem cfRealActualRowPerm_invRead31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (i : CFRealActualAxes31 F L h) :
    C.axes ((Local.cfRealActualRowPermutation31 F L h V C).symm i) =
      cfRealActualAxes31 F L h i := by
  have e := Local.cfRealActualRowPerm_read31 F L h V C ((Local.cfRealActualRowPermutation31 F L h V C).symm i)
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

#print axioms cfRealActualChartProduct31
#print axioms cfRealActualRowPerm_invRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
