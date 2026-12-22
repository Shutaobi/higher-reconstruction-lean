import HigherReconstruction.HRMarkedCFRealActualPositiveCollarFaithful31

/-! Use the actual image of the positively parametrized original parent,
not an arbitrarily specified target. Its inverse coordinates are read
by the already checked literal center/scale and both factor decoders. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1400000

abbrev CFRealActualPositiveCollarRange31 :=
  Set.range (cfRealNearActualParentMap31 (K:=K) F h)

def cfRealNearActualParentRangeEquiv31 :
    CFRealActualPositiveCollarData31 (K:=K) F h ≃
      ↥(CFRealActualPositiveCollarRange31 (K:=K) F h) :=
  Equiv.ofInjective _ (cfRealNearActualParentMap_injective31 (K:=K) F h)

theorem cfRealNearActualParentRangeEquiv_fwd31 (q : CFRealActualPositiveCollarData31 (K:=K) F h) :
    (cfRealNearActualParentRangeEquiv31 F h q).val = cfRealNearActualParentMap31 F h q := rfl

theorem cfRealNearActualParentRangeEquiv_read31
    (p : ↥(CFRealActualPositiveCollarRange31 (K:=K) F h)) :
    cfRealNearActualParentMap31 F h ((cfRealNearActualParentRangeEquiv31 F h).symm p) = p.val :=
  congrArg Subtype.val ((cfRealNearActualParentRangeEquiv31 (K:=K) F h).apply_symm_apply p)

theorem cfRealNearActualParentRangeEquiv_scale31
    (p : ↥(CFRealActualPositiveCollarRange31 (K:=K) F h)) :
    let q := (cfRealNearActualParentRangeEquiv31 F h).symm p
    cfRealNearCenterScale31 F h p.val = (cfRealNearCenter31 F h q.1.2,q.2.val) := by
  let q := (cfRealNearActualParentRangeEquiv31 F h).symm p
  change cfRealNearCenterScale31 F h p.val = (cfRealNearCenter31 F h q.1.2,q.2.val)
  rw [← cfRealNearActualParentRangeEquiv_read31 F h p]
  exact cfRealNearCenterScale_read31 F h q.1.1 q.1.2 q.2.val

theorem cfRealNearActualParentRangeEquiv_inside31
    (p : ↥(CFRealActualPositiveCollarRange31 (K:=K) F h)) (v : CFRealInnerVertex31 F) :
    let q := (cfRealNearActualParentRangeEquiv31 F h).symm p
    cfAffinePointNormalize31 (cfRealNearCenterScale31 F h p.val).1
      (cfRealNearCenterScale31 F h p.val).2 (p.val (cfRealNearInnerOriginalVertex31 F v)) =
      cfRealFactorPoint31 (cfRealNearInner31 F h) q.1.1 v := by
  let q := (cfRealNearActualParentRangeEquiv31 F h).symm p
  change cfAffinePointNormalize31 (cfRealNearCenterScale31 F h p.val).1
      (cfRealNearCenterScale31 F h p.val).2 (p.val (cfRealNearInnerOriginalVertex31 F v)) =
      cfRealFactorPoint31 (cfRealNearInner31 F h) q.1.1 v
  rw [cfRealNearActualParentRangeEquiv_scale31 F h p,← cfRealNearActualParentRangeEquiv_read31 F h p]
  exact cfRealNearInnerOriginalInverse31 F h q.1.1 q.1.2 q.2.val (ne_of_gt q.2.property) v

theorem cfRealNearActualParentRangeEquiv_outside31
    (p : ↥(CFRealActualPositiveCollarRange31 (K:=K) F h)) (v : CFRealOuterVertex31 F) :
    cfRealNearOuterReadPoint31 F (cfRealNearCenterScale31 F h p.val).1 p.val v =
      cfRealFactorPoint31 (cfRealNearOuter31 F h)
        ((cfRealNearActualParentRangeEquiv31 F h).symm p).1.2 v := by
  let q := (cfRealNearActualParentRangeEquiv31 F h).symm p
  change cfRealNearOuterReadPoint31 F (cfRealNearCenterScale31 F h p.val).1 p.val v =
    cfRealFactorPoint31 (cfRealNearOuter31 F h) q.1.2 v
  rw [cfRealNearActualParentRangeEquiv_scale31 F h p,← cfRealNearActualParentRangeEquiv_read31 F h p]
  exact congrFun (cfRealNearOuterOriginalPoints31 F h q.1.1 q.1.2 q.2.val) v

#print axioms cfRealNearActualParentRangeEquiv_fwd31
#print axioms cfRealNearActualParentRangeEquiv_read31
#print axioms cfRealNearActualParentRangeEquiv_scale31
#print axioms cfRealNearActualParentRangeEquiv_inside31
#print axioms cfRealNearActualParentRangeEquiv_outside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
