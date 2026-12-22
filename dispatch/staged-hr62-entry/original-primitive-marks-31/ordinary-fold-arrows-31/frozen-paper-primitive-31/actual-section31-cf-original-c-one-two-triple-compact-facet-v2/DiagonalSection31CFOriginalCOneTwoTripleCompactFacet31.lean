import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSixNeighborhoodCover31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairLabelledOutwardRow31
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The genuine compactification of each of the two selected
aerial--ground faces on the original ordered carrier. The closed
interval is the *existing* zero-radius slice of the native angle
chart, including both corners. Its image is exactly the closure of
the corresponding original open boundary label; no atlas, measure
or geometry data are supplied as additional premises. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

open Set Topology

def cf31COneTwoTripleCompactAngleParameter31 (j : Fin 2)
    (θ : cf31COneTwoAngleInterval31) : cf31COneTwoAngleChartTarget31 j := by
  let u := cf31COneTwoCollarEllipseU31 θ.val
  let v := cf31COneTwoCollarEllipseV31 θ.val
  have hQ : cf31COneTwoCollarRadicand31 0 u v = 3 := by
    norm_num [cf31COneTwoCollarRadicand31,cf31COneTwoRadialRadicand31]
  have hD : cf31COneTwoCollarD31 j 0 u v = cf31COneTwoTripleFaceGroundGap31 := by
    unfold cf31COneTwoCollarD31 cf31COneTwoRadialRoot31 cf31COneTwoTripleFaceGroundGap31
    have h0 : cf31COneTwoRadialRadicand31 (0*u) (0*v) = 3 := hQ
    rw [h0]
    ring
  refine ⟨(0,θ.val),⟨⟨le_rfl,θ.property⟩,?_⟩⟩
  change 0 < cf31COneTwoCollarRadicand31 0 u v ∧
    |(0:ℝ)*u| < cf31COneTwoCollarD31 j 0 u v
  rw [hQ,hD,zero_mul,abs_zero]
  exact ⟨by norm_num,cf31COneTwoTripleFaceGroundGap_pos31⟩

def cf31COneTwoTripleCompactAnglePoint31 (j : Fin 2)
    (θ : cf31COneTwoAngleInterval31) : cf31ARRTWOpenEllipsoidClosure31 0 2 :=
  ((cf31COneTwoOriginalAngleChart31 j).symm
    (cf31COneTwoTripleCompactAngleParameter31 j θ)).val

theorem cf31COneTwoTripleCompactAnglePoint_reads31 (j : Fin 2)
    (θ : cf31COneTwoAngleInterval31) :
    let w := cf31COneTwoTripleCompactAnglePoint31 j θ
    cf31COneTwoActualTripleScale31 j w.val = 0 ∧
      cf31COneTwoTripleDirection31 j w.val = cf31COneTwoAngleEllipse31 θ.val := by
  intro w
  have h := cf31COneTwoOriginalAngleChart_ambientRead31 j
    (cf31COneTwoTripleCompactAngleParameter31 j θ)
  exact ⟨congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.2) h,
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.1) h⟩

theorem cf31COneTwoTripleCompactAnglePoint_closedEmbedding31 (j : Fin 2) :
    IsClosedEmbedding (cf31COneTwoTripleCompactAnglePoint31 j) := by
  let I := cf31COneTwoAngleInterval31
  letI : CompactSpace I :=
    isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  letI (S : CF31ARRTWRetainedSubset31 0 2) : T2Space (CF31ARRTWEllipsoid (↥S.val)) := by
    let f : CF31ARRTWEllipsoid (↥S.val) → (↥S.val → ℝ × ℝ) := fun z => z.val
    have hf : Continuous f := by
      unfold cf31ARRTWEllipsoidTopology31
      exact continuous_induced_dom
    exact T2Space.of_injective_continuous
      (show Function.Injective f from fun _ _ h => Subtype.ext h) hf
  letI : T2Space (CF31ARRTWEllipsoidProduct31 0 2) := Pi.t2Space
  letI : T2Space (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    (Topology.IsEmbedding.subtypeVal (p := cf31ARRTWOpenEllipsoidClosure31 0 2)).t2Space
  have hC : Continuous (cf31COneTwoTripleCompactAngleParameter31 j) := by
    have h : Continuous (fun θ : I => ((0:ℝ),θ.val)) :=
      continuous_const.prodMk continuous_subtype_val
    exact h.subtype_mk _
  have hW : Continuous (cf31COneTwoTripleCompactAnglePoint31 j) :=
    continuous_subtype_val.comp ((cf31COneTwoOriginalAngleChart31 j).symm.continuous.comp hC)
  apply hW.isClosedEmbedding
  intro θ φ e
  let w := (cf31COneTwoOriginalAngleChart31 j).symm (cf31COneTwoTripleCompactAngleParameter31 j θ)
  let z := (cf31COneTwoOriginalAngleChart31 j).symm (cf31COneTwoTripleCompactAngleParameter31 j φ)
  have ew : w=z := Subtype.ext e
  have h := (cf31COneTwoOriginalAngleChart31 j).symm.injective ew
  exact Subtype.ext (congrArg (fun p : cf31COneTwoAngleChartTarget31 j => p.val.2) h)

theorem cf31COneTwoTripleCompactAnglePoint_open_iff31 (j : Fin 2)
    (θ : cf31COneTwoAngleInterval31) :
    cf31COneTwoTripleCompactAnglePoint31 j θ ∈ cf31COneTwoLabelledOpenFace31
      (cf31OriginalCOneTwoBoundary_equiv31 (.aerialGround j)) ↔
      θ.val ∈ Set.Ioo (0:ℝ) Real.pi := by
  unfold cf31COneTwoLabelledOpenFace31
  rw [Equiv.symm_apply_apply]
  obtain ⟨hR,hv⟩ := cf31COneTwoTripleCompactAnglePoint_reads31 j θ
  constructor
  · intro h
    have hP : 0 < (cf31COneTwoAngleEllipse31 θ.val).2 := by
      rw [← hv]
      exact h.2
    have hs : 0 < Real.sin θ.val := by
      change 0 < Real.sqrt (1/2:ℝ)*Real.sin θ.val at hP
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hn)) hP
    have h₀ : 0 < θ.val := lt_of_le_of_ne θ.property.1 (fun e => by
      have he : θ.val = 0 := e.symm
      rw [he,Real.sin_zero] at hs
      exact (lt_irrefl (0:ℝ)) hs)
    have hπ : θ.val < Real.pi := lt_of_le_of_ne θ.property.2 (fun e => by
      rw [e,Real.sin_pi] at hs
      exact (lt_irrefl (0:ℝ)) hs)
    exact ⟨h₀,hπ⟩
  · intro h
    refine ⟨hR,?_⟩
    rw [hv]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

theorem cf31COneTwoTripleCompactAnglePoint_range31 (j : Fin 2) :
    Set.range (cf31COneTwoTripleCompactAnglePoint31 j) =
      {w : cf31ARRTWOpenEllipsoidClosure31 0 2 | cf31COneTwoActualTripleScale31 j w.val = 0} := by
  ext w
  constructor
  · rintro ⟨θ,rfl⟩
    exact (cf31COneTwoTripleCompactAnglePoint_reads31 j θ).1
  · intro hw
    have hr : cf31COneTwoActualTripleScale31 j w.val = 0 := hw
    obtain ⟨hD,hH,_⟩ := cf31COneTwoActualTripleScale_read31 j w.val w.property
    rw [hr,zero_mul] at hD hH
    have hG : cf31COneTwoParentGroundOffset31 j w.val = 0 := hD
    have hS : w ∈ cf31COneTwoTripleChartSource31 j :=
      cf31COneTwoOriginalTripleFacet_inSameChart31 w j hH hG
    let z := (cf31COneTwoOriginalAngleChart31 j) ⟨w,hS⟩
    have he : (cf31COneTwoOriginalAngleChart31 j).symm z =
        (⟨w,hS⟩ : cf31COneTwoTripleChartSource31 j) :=
      (cf31COneTwoOriginalAngleChart31 j).symm_apply_apply _
    have h := cf31COneTwoOriginalAngleChart_ambientRead31 j z
    rw [he] at h
    have eR : cf31COneTwoActualTripleScale31 j w.val = z.val.1 :=
      congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.2) h
    let θ : cf31COneTwoAngleInterval31 := ⟨z.val.2,z.property.1.2⟩
    have eP : cf31COneTwoTripleCompactAngleParameter31 j θ=z :=
      Subtype.ext (Prod.ext (hr.symm.trans eR) rfl)
    refine ⟨θ,?_⟩
    unfold cf31COneTwoTripleCompactAnglePoint31
    rw [eP,he]

/-- Endpoints are the *actual* two corners in the compact carrier, not
points appended to the affine factor. The closed planar image includes
the entire radius-zero face and no other facet. -/
theorem cf31COneTwoTripleCompactAnglePoint_closure31 (j : Fin 2) :
    closure (cf31COneTwoLabelledOpenFace31
      (cf31OriginalCOneTwoBoundary_equiv31 (.aerialGround j))) =
      Set.range (cf31COneTwoTripleCompactAnglePoint31 j) := by
  let I := cf31COneTwoAngleInterval31
  let S : Set I := Subtype.val ⁻¹' Set.Ioo (0:ℝ) Real.pi
  let f := cf31COneTwoTripleCompactAnglePoint31 j
  have hsub : (Subtype.val : I → ℝ) '' S = Set.Ioo (0:ℝ) Real.pi := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro h
      exact ⟨⟨a,h.1.le,h.2.le⟩,h,rfl⟩
  have hclS : closure S = Set.univ := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hsub,
      closure_Ioo (a := (0:ℝ)) (b := Real.pi) Real.pi_pos.ne]
    ext θ
    exact ⟨fun _ => Set.mem_univ _, fun _ => θ.property⟩
  have hOpen : f '' S = cf31COneTwoLabelledOpenFace31
      (cf31OriginalCOneTwoBoundary_equiv31 (.aerialGround j)) := by
    ext w
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      exact (cf31COneTwoTripleCompactAnglePoint_open_iff31 j θ).mpr hθ
    · intro hw
      have h' := hw
      unfold cf31COneTwoLabelledOpenFace31 at h'
      rw [Equiv.symm_apply_apply] at h'
      obtain ⟨θ,rfl⟩ := (show w ∈ Set.range f from by
        rw [cf31COneTwoTripleCompactAnglePoint_range31]
        exact h'.1)
      exact ⟨θ,(cf31COneTwoTripleCompactAnglePoint_open_iff31 j θ).mp hw,rfl⟩
  calc
    _ = closure (f '' S) := congrArg closure hOpen.symm
    _ = f '' closure S := (cf31COneTwoTripleCompactAnglePoint_closedEmbedding31 j).closure_image_eq S
    _ = _ := by rw [hclS,Set.image_univ]

#print axioms cf31COneTwoTripleCompactAnglePoint_reads31
#print axioms cf31COneTwoTripleCompactAnglePoint_closedEmbedding31
#print axioms cf31COneTwoTripleCompactAnglePoint_open_iff31
#print axioms cf31COneTwoTripleCompactAnglePoint_range31
#print axioms cf31COneTwoTripleCompactAnglePoint_closure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
