import HROriginalKMClosedNormalizationCechFifthTorusReads

/-! The exact remaining fifth-component Laurent test vanishes on
the unreduced residual cochain, on both VV and V-to-sixth pairs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem fifthActualLift_v
    (s : ClosedNativeNormalizationZero K)
    (w : ClosedNativeNormalizationActualCochain K c i hi s)
    (hs₂ : s.fifthTorus 2 = closedVReferenceNegative K s.fifthTwo)
    (hs₃ : s.fifthTorus 3 = closedVReferenceNegative K s.fifthThree)
    (r : Fin 5) :
    closedNativeFifthTorusChartSection K c i hi (some r) (w.sections.v r) = s.fifthTorus r := by
  by_cases h₂ : r=2
  · subst r
    rw [closedNativeFifthTorusChartSection_two,w.fifthTwo,hs₂]
  · by_cases h₃ : r=3
    · subst r
      rw [closedNativeFifthTorusChartSection_three,w.fifthThree,hs₃]
    · have hr : r=0 ∨ r=1 ∨ r=4 := by fin_cases r <;> simp_all
      exact (closedNativeFifthTorusChartSection_v K c i hi r (w.sections.v r)).trans (w.fifthTorus r hr)

theorem closedNativeActualRemainder_fifth_torus_vv (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    (a b : Fin 5) (h : a<b) :
    fifthClosedTorusPairRead K c i hi (some a) (some b) ((closedNativeActualRemainder K c i hi z w.sections).vv a b h) = 0 := by
  unfold closedNativeActualRemainder actualClosedFibreCechVV
  rw [map_sub,map_sub,closedNativeFifthTorusPairRead_snd,closedNativeFifthTorusPairRead_fst,
    fifthActualLift_v K c i hi n.sections w n.torus₂ n.torus₃,
    fifthActualLift_v K c i hi n.sections w n.torus₂ n.torus₃, n.fifthVV a b h,sub_self]

theorem closedNativeActualRemainder_fifth_torus_sixth (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections) (a : Fin 5) :
    fifthClosedTorusPairRead K c i hi (some a) none ((closedNativeActualRemainder K c i hi z w.sections).sixth a) = 0 := by
  letI : CommRing (originalSixFieldPair K c i hi (residue c) (some a) none) :=
    originalChartFieldFibreCommRing c (originalSixSurfacePair K (some a) none) i hi (residue c)
  let E := fifthClosedTorusPairRead K c i hi (some a) none
  let f := originalSixFieldPairFst K c i hi (residue c) (some a) none
  let g := originalSixFieldPairSnd K c i hi (residue c) (some a) none
  change E (z.sixth a - (g w.sections.sixth - f (w.sections.v a))) = 0
  rw [E.map_sub,E.map_sub]
  have h₀ : E (f (w.sections.v a)) = n.sections.fifthTorus a :=
    (closedNativeFifthTorusPairRead_fst K c i hi (some a) none (w.sections.v a)).trans
      (fifthActualLift_v K c i hi n.sections w n.torus₂ n.torus₃ a)
  have h₁ : E (g w.sections.sixth) = closedVReferenceRead K n.sections.fifthLeft := by
    change fifthClosedTorusPairRead K c i hi (some a) none
      (originalSixFieldPairSnd K c i hi (residue c) (some a) none w.sections.sixth) = _
    rw [closedNativeFifthTorusPairRead_snd,closedNativeFifthTorusChartSection_sixth,w.fifthLeft]
  have h : closedVReferenceRead K n.sections.fifthLeft - n.sections.fifthTorus a = E (z.sixth a) := n.fifthSixth a
  rw [h₀,h₁,h,sub_self]

#print axioms closedNativeActualRemainder_fifth_torus_vv
#print axioms closedNativeActualRemainder_fifth_torus_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
