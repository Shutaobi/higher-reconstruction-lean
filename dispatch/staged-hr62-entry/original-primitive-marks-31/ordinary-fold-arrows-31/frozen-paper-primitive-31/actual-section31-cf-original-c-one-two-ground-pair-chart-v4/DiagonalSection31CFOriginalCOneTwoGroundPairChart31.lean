import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleRead31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoThreeFactorProjection31
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.NormNum

/-! The genuine ground-pair chart between the actual compact all-subset
chamber with D<1/3 and its weak whole moment-one coordinates. Compactness
is used only after restricting to D≤2/5<1/2, and the two retained triples
are reconstructed before invoking the whole-carrier injectivity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairChartSource31 : Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  {w | cf31COneTwoParentD31 w.val < 1/3}

def cf31COneTwoGroundPairChartCap31 : Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  {w | cf31COneTwoParentD31 w.val ≤ 2/5}

def cf31COneTwoGroundPairChartTarget31 : Set CF31COneTwoGroundPairParentScalar31 :=
  {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1/3 ∧ p.1^2+2*p.2.1^2+p.2.2^2/2=1}

theorem cf31COneTwoGroundPairChartSource_isOpen31 : IsOpen cf31COneTwoGroundPairChartSource31 :=
  isOpen_lt cf31COneTwoGroundPairParentRead_continuous31.snd.snd continuous_const

private theorem cf31COneTwoGroundPairChartCap_isClosed31 : IsClosed cf31COneTwoGroundPairChartCap31 :=
  isClosed_le cf31COneTwoGroundPairParentRead_continuous31.snd.snd continuous_const

/-- Equality of all the original labelled factors follows from equality
of the parent scalars in this nontriple region. -/
theorem cf31COneTwoGroundPairChart_eqOfScalar31
    (w z : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hw : cf31COneTwoParentD31 w.val < 1/2) (hz : cf31COneTwoParentD31 z.val < 1/2)
    (h : cf31COneTwoGroundPairParentRead31 w = cf31COneTwoGroundPairParentRead31 z) :
    w = z := by
  have hX := congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.1) h
  have hH := congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.2.1) h
  have hD := congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.2.2) h
  have hP := cf31COneTwoParent_factorEqOfScalar31 w.val z.val w.property z.property hX hH hD
  have hT (j : Fin 2) := cf31COneTwoGroundPairTriple_eqOfScalar31 j w z hw hz h
  apply Subtype.ext
  exact cf31COneTwoThreeFactor_injOn31 w.property z.property (Prod.ext hP (funext hT))

private def cf31COneTwoGroundPairChartRead31 (w : cf31COneTwoGroundPairChartSource31) :
    cf31COneTwoGroundPairChartTarget31 :=
  ⟨cf31COneTwoGroundPairParentRead31 w.val, by
    obtain ⟨hH,hD,hM⟩ := cf31COneTwoParent_spherical31 w.val.val w.val.property
    exact ⟨hH,hD,w.property,hM⟩⟩

private theorem cf31COneTwoGroundPairChartRead_bijective31 :
    Function.Bijective cf31COneTwoGroundPairChartRead31 := by
  constructor
  · intro w z h
    apply Subtype.ext
    have hw : cf31COneTwoParentD31 w.val.val < 1/3 := w.property
    have hz : cf31COneTwoParentD31 z.val.val < 1/3 := z.property
    exact cf31COneTwoGroundPairChart_eqOfScalar31 w.val z.val
      (lt_trans hw (by norm_num)) (lt_trans hz (by norm_num)) (congrArg Subtype.val h)
  · intro p
    obtain ⟨hH,hD,hsmall,hM⟩ := p.property
    obtain ⟨w,hw⟩ := cf31COneTwoGroundPairParentRead_memRange31 p.val.1 p.val.2.1 p.val.2.2 hH hD hM
    have e : cf31COneTwoGroundPairParentRead31 w = p.val := hw
    have hd : cf31COneTwoParentD31 w.val = p.val.2.2 :=
      congrArg (fun x : CF31COneTwoGroundPairParentScalar31 => x.2.2) e
    have hwin : w ∈ cf31COneTwoGroundPairChartSource31 := by
      change cf31COneTwoParentD31 w.val < 1/3
      rw [hd]
      exact hsmall
    exact ⟨⟨w,hwin⟩,Subtype.ext e⟩

private def cf31COneTwoGroundPairChartCapRead31 (w : cf31COneTwoGroundPairChartCap31) :
    CF31COneTwoGroundPairParentScalar31 :=
  cf31COneTwoGroundPairParentRead31 w.val

private theorem cf31COneTwoGroundPairChartCap_embedding31 :
    Topology.IsClosedEmbedding cf31COneTwoGroundPairChartCapRead31 := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  letI : CompactSpace cf31COneTwoGroundPairChartCap31 :=
    isCompact_iff_compactSpace.mp cf31COneTwoGroundPairChartCap_isClosed31.isCompact
  have hC : Continuous cf31COneTwoGroundPairChartCapRead31 :=
    cf31COneTwoGroundPairParentRead_continuous31.comp continuous_subtype_val
  refine hC.isClosedEmbedding ?_
  intro w z h
  have hw : cf31COneTwoParentD31 w.val.val ≤ 2/5 := w.property
  have hz : cf31COneTwoParentD31 z.val.val ≤ 2/5 := z.property
  exact Subtype.ext (cf31COneTwoGroundPairChart_eqOfScalar31 w.val z.val
    (lt_of_le_of_lt hw (by norm_num)) (lt_of_le_of_lt hz (by norm_num)) h)

private def cf31COneTwoGroundPairIntoCap31 (w : cf31COneTwoGroundPairChartSource31) :
    cf31COneTwoGroundPairChartCap31 := by
  have hd : cf31COneTwoParentD31 w.val.val < 1/3 := w.property
  exact ⟨w.val,(lt_trans hd (by norm_num : (1/3:ℝ) < 2/5)).le⟩

def cf31COneTwoGroundPairChartHomeomorph31 :
    (cf31COneTwoGroundPairChartSource31) ≃ₜ (cf31COneTwoGroundPairChartTarget31) := by
  let f := Equiv.ofBijective cf31COneTwoGroundPairChartRead31
    cf31COneTwoGroundPairChartRead_bijective31
  refine ⟨f,?_,?_⟩
  · change Continuous cf31COneTwoGroundPairChartRead31
    exact (cf31COneTwoGroundPairParentRead_continuous31.comp continuous_subtype_val).subtype_mk _
  · have h : Continuous (fun p : cf31COneTwoGroundPairChartTarget31 =>
        cf31COneTwoGroundPairIntoCap31 (f.symm p)) := by
      apply cf31COneTwoGroundPairChartCap_embedding31.isEmbedding.continuous_iff.mpr
      have e : (fun p : cf31COneTwoGroundPairChartTarget31 =>
          cf31COneTwoGroundPairChartCapRead31 (cf31COneTwoGroundPairIntoCap31 (f.symm p))) =
          Subtype.val := by
        funext p
        exact congrArg Subtype.val (f.apply_symm_apply p)
      change Continuous (fun p : cf31COneTwoGroundPairChartTarget31 =>
        cf31COneTwoGroundPairChartCapRead31 (cf31COneTwoGroundPairIntoCap31 (f.symm p)))
      rw [e]
      exact continuous_subtype_val
    have h' : Continuous (fun p : cf31COneTwoGroundPairChartTarget31 => (f.symm p).val) :=
      (show Continuous (Subtype.val : cf31COneTwoGroundPairChartCap31 →
        cf31ARRTWOpenEllipsoidClosure31 0 2) from continuous_subtype_val).comp h
    exact h'.subtype_mk _

theorem cf31COneTwoGroundPairChartHomeomorph_nativeRead31
    (p : cf31COneTwoGroundPairChartTarget31) :
    cf31COneTwoGroundPairParentRead31 ((cf31COneTwoGroundPairChartHomeomorph31).symm p).val =
      p.val :=
  congrArg Subtype.val ((cf31COneTwoGroundPairChartHomeomorph31).apply_symm_apply p)

#print axioms cf31COneTwoGroundPairChartSource_isOpen31
#print axioms cf31COneTwoGroundPairChart_eqOfScalar31
#print axioms cf31COneTwoGroundPairChartHomeomorph31
#print axioms cf31COneTwoGroundPairChartHomeomorph_nativeRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
