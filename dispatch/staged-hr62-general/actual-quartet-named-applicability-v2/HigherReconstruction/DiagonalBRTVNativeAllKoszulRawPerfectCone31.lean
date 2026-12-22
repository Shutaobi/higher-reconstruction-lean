import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveRawDenom31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullCones31

/-! The 4663 simultaneous strict projective lift gives both the exact
Arrow iso and a cone iso, hence reflects the original perfect marker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4700

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_on_raw31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeKoszulPerfectConeFamily31 s ((q31 F).map f) ↔
      nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) := by
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a f
  let g : r.left ⟶ r.right := r.arrow
  let e := nativeKoszulProjectiveLiftDerivedArrowIso31 r
  let c := nativeKoszulProjectiveArrowConeDerivedIso31 r
  exact (nativeKoszulPerfectFamily_arrowIso_iff31 s e).symm.trans
    ((nativeAllKoszulPerfectFamily_on_projective31 s Q₁ a h₁ g).trans
      (nativeAllKoszulPerfectLabel_iso31 s c))

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectLabel_cone31 (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    {A B : KoszulBounded31 F} (f : A ⟶ B)
    (hA : nativeAllKoszulPerfectLabel31 s A) (hB : nativeAllKoszulPerfectLabel31 s B) :
    nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) := by
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a f
  letI := q31_inverts r.p r.quasiP
  letI := q31_inverts r.q r.quasiQ
  have hL : nativeKoszulPerfectProjectiveLabel31 s r.left :=
    (nativeAllKoszulPerfectLabel_iso31 s (asIso ((q31 F).map r.p))).mpr hA
  have hR : nativeKoszulPerfectProjectiveLabel31 s r.right :=
    (nativeAllKoszulPerfectLabel_iso31 s (asIso ((q31 F).map r.q))).mpr hB
  let g : r.left ⟶ r.right := r.arrow
  let x : Q₁.dg.Hom r.left r.right 0 := (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁).map g
  let w := actualKoszulCohsSecondNativeW_of_PerfectEndpoints31 s Q₁ a h₁ hMap x hL hR
  let hc := actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q₁ g
  have hC : nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 r.arrow) :=
    (actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ x hc).mp w
  exact (nativeAllKoszulPerfectLabel_iso31 s (nativeKoszulProjectiveArrowConeDerivedIso31 r)).mp hC

#print axioms nativeAllKoszulPerfectFamily_on_raw31
#print axioms nativeAllKoszulPerfectLabel_cone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
