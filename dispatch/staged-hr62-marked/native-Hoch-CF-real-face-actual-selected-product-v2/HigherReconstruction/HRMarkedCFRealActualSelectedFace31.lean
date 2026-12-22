import HigherReconstruction.HRMarkedCFRealActualPublishedChartProduct31

/-! The selected Type-(a) product is now the actual one on the original
two arc sets. The external chart integration is still explicitly named
and there is no new lemma asserted about unverified smooth corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
  (V : F.Local (K:=K)) (A : Analytic K k)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def cfRealActualSelectedFace31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (D : CFRealActualChartIntegrals31 F L h V A C) : Selected V A where
  S := cfRealInnerActualGraph31 F L h
  T := cfRealOuterActualGraph31 F L h
  L := L
  P := cfRealActualChartProduct31 F L h V A C D
  inner_edge i := by
    change (C.axes ((Local.cfRealActualRowPermutation31 F L h V C).symm (.inl i))).val =
      L.innerArc ((cfRealInnerActualGraph31 F L h).edge i)
    rw [cfRealActualRowPerm_invRead31]
    exact cfRealFactorAxis_inner31 F L h i
  outer_edge i := by
    change F.contracted (C.axes ((Local.cfRealActualRowPermutation31 F L h V C).symm (.inr i))) =
      L.outerArc ((cfRealOuterActualGraph31 F L h).edge i)
    rw [cfRealActualRowPerm_invRead31]
    exact cfRealFactorAxis_outer31 F L h i

theorem cfRealActualSelectedFace_value31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (D : CFRealActualChartIntegrals31 F L h V A C) :
    V.value A = A.scalar (HigherReconstruction.BarCoderivation.koszulSign K F.exponent *
        (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C) : ℤ)) *
      (cfRealInnerActualGraph31 F L h).weight A * (cfRealOuterActualGraph31 F L h).weight A :=
  (cfRealActualSelectedFace31 F L h V A C D).P.factor

#print axioms cfRealActualSelectedFace31
#print axioms cfRealActualSelectedFace_value31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
