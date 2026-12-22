import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedGroundForgetOpenRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidClosure31
import Mathlib.Topology.Separation.Hausdorff

/-! On the actual ordered no-Clean collar the original codim arc
forgetful map is the true reduced C̄₁,₁ collar with the computed
one-dimensional coordinate. Density takes place in the explicit
same-source open neighborhood, not in the whole label product.
Both sides land in the actual ordered closure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5UnqualifiedGroundForget_closedLocal31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds})
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    let Z := CF31A5PositiveAmbient31 F
    let T := cf31A5UnqualifiedGroundForgetNormal31 F ha hAll e.val.1 j
    let l := cf31A5UnqualifiedGroundForgetRank31 F hTwo j
    let F' := cf31A5ReducedGroundFace31 l
    let ha' := cf31A5ReducedGroundFace_positive31 l
    let X' := cf31A5ReducedGroundInnerChart31 l
    ∃ (O : Set Z), IsOpen O ∧ (x.val,0) ∈ O ∧
      ContDiffOn ℝ 2 T O ∧
      ∀ (z : Z), z ∈ O → ∀ hr : 0 ≤ z.2,
        ∃ (u : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll)
          (v : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F' ha' rfl),
          u.val = z ∧ v.val = (X'.val,T z) ∧
          cf31ARRTWCodimGroundForget31 e j.val
            (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll u) =
          cf31A5AllAerialUnqualifiedEllipsoidClosure31 F' ha' rfl v := by
  intro Z T l F' ha' X'
  let P := cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll
  let P' := cf31A5AllAerialUnqualifiedCommonOpen31 F' ha' rfl
  let D := cf31A5UnqualifiedGroundForgetDomain31 F ha hAll e.val.1 j
  let B := P ∩ D
  let B' := (fun w : ℝ => (X'.val,w)) ⁻¹' P'
  have hB : IsOpen B := (cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 F ha hAll).inter
    (cf31A5UnqualifiedGroundForgetDomain_isOpen31 F ha hAll e.val.1 j)
  have hB' : IsOpen B' := (cf31A5AllAerialUnqualifiedCommonOpen_isOpen31 F' ha' rfl).preimage
    (continuous_const.prodMk continuous_id)
  have hT : ContDiffOn ℝ 2 T D :=
    cf31A5UnqualifiedGroundForgetNormal_contDiffOn31 F ha hAll e.val.1 j
  have e0 : T (x.val,(0:ℝ)) = 0 :=
    cf31A5UnqualifiedGroundForgetNormal_zero31 F ha hAll e.val.1 j x.val
  have hxB : (x.val,(0:ℝ)) ∈ B := by
    refine ⟨cf31A5AllAerialUnqualifiedCommonOpen_zero31 F ha hAll hTwo x,?_⟩
    change 0 < cf31A5UnqualifiedGroundForgetGap31 F ha hAll e.val.1 j (x.val,(0:ℝ))
    rw [cf31A5UnqualifiedGroundForgetGap_zero31 F ha hAll hTwo e.val.1 j x.val]
    exact zero_lt_one
  have hZ : (0:ℝ) ∈ B' :=
    cf31A5AllAerialUnqualifiedCommonOpen_zero31 F' ha' rfl (cf31A5ReducedGroundFace_two31 l) X'
  have htc : ContinuousOn T B := hT.continuousOn.mono (fun _ z => z.2)
  have ho : IsOpen ((fun z : B => T z.val) ⁻¹' B') :=
    hB'.preimage (continuousOn_iff_continuous_restrict.mp htc)
  obtain ⟨E,hE,he⟩ := isOpen_induced_iff.mp ho
  let O := B ∩ E
  have hO : IsOpen O := hB.inter hE
  have hzO : (x.val,(0:ℝ)) ∈ O := by
    have hh : (⟨(x.val,(0:ℝ)),hxB⟩ : B) ∈ (fun w : B => T w.val) ⁻¹' B' := by
      change T (x.val,(0:ℝ)) ∈ B'
      rw [e0]
      exact hZ
    change (x.val,(0:ℝ)) ∈ B ∩ E
    refine ⟨hxB,?_⟩
    change (⟨(x.val,(0:ℝ)),hxB⟩ : B) ∈ (Subtype.val : B → Z) ⁻¹' E
    rw [he]
    exact hh
  have htarget (z : Z) (hz : z ∈ O) : (X'.val,T z) ∈ P' := by
    have hm : (⟨z,hz.1⟩ : B) ∈ (Subtype.val : B → Z) ⁻¹' E := hz.2
    rw [he] at hm
    exact hm
  let C := O ∩ {z : Z | 0 ≤ z.2}
  let u (z : C) : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll :=
    ⟨z.val,z.property.1.1.1,z.property.2⟩
  have htpos (z : C) : 0 ≤ T z.val := by
    have hzr : (0:ℝ) ≤ (z.val.2 : ℝ) := z.property.2
    rcases lt_or_eq_of_le hzr with hp | eq
    · exact (cf31A5UnqualifiedGroundForgetNormal_inward_pos31 F ha hAll e.val.1 j
        ⟨z.val,z.property.1.1.1.1⟩ hp z.property.1.1.2).le
    · have hh : z.val = (z.val.1,(0:ℝ)) := Prod.ext rfl eq.symm
      rw [hh]
      exact (cf31A5UnqualifiedGroundForgetNormal_zero31 F ha hAll e.val.1 j z.val.1).ge
  let v (z : C) : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F' ha' rfl :=
    ⟨(X'.val,T z.val),htarget z.val z.property.1,htpos z⟩
  have huc : Continuous u := continuous_subtype_val.subtype_mk _
  have hvc : Continuous v := by
    have f : Continuous (fun z : C => T z.val) :=
      (continuousOn_iff_continuous_restrict.mp
        (htc.mono (show C ⊆ B from fun _ hz => hz.1.1)))
    exact (continuous_const.prodMk f).subtype_mk _
  let a (z : C) := cf31ARRTWCodimGroundForget31 e j.val
    (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll (u z))
  let β (z : C) := cf31A5AllAerialUnqualifiedEllipsoidClosure31 F' ha' rfl (v z)
  have hac : Continuous a := (cf31ARRTWCodimGroundForget_continuous31 e j.val).comp
    ((cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31 F ha hAll).comp huc)
  have hbc : Continuous β :=
    (cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31 F' ha' rfl).comp hvc
  have hin (z : C) (hp : 0 < z.val.2) : a z = β z := by
    let q : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll := ⟨z.val,z.property.1.1.1⟩
    let q' : cf31A5AllAerialUnqualifiedCommonOpen31 F' ha' rfl :=
      ⟨(X'.val,T z.val),htarget z.val z.property.1⟩
    let s : cf31A5OriginalUnqualifiedGapOpen31 F := ⟨z.val,z.property.1.1.1.1⟩
    let U := cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll s hp
    have hvp : 0 < T z.val :=
      cf31A5UnqualifiedGroundForgetNormal_inward_pos31 F ha hAll e.val.1 j s hp z.property.1.1.2
    have hs : cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll (u z) =
        (⟨cf31ARRTWOpenEllipsoid31 U,subset_closure ⟨U,rfl⟩⟩ :
          cf31ARRTWOpenEllipsoidClosure31 b m) := by
      apply Subtype.ext
      exact cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31 F ha hAll q hp
    apply Subtype.ext
    change (cf31ARRTWCodimGroundForget31 e j.val
      (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll (u z))).val =
      cf31A5AllAerialUnqualifiedEllipsoidProduct31 F' ha' rfl q'
    rw [hs,cf31ARRTWCodimGroundForget_open31]
    exact (cf31A5UnqualifiedGroundForget_sameOpenEllipsoid31 F ha hAll hTwo e j s hp
      z.property.1.1.2).trans
      (cf31A5AllAerialUnqualifiedEllipsoidProduct_inward31 F' ha' rfl q' hvp).symm
  have hDense : Dense {z : C | 0 < z.val.2} := by
    intro z
    rw [cf31A5JointAmbient_inwardDense31 F O hO]
    exact Set.mem_univ _
  have hand (z : C) : a z = β z := by
    apply Subtype.ext
    funext S
    apply Subtype.ext
    funext i
    let f (w : C) : ℝ × ℝ := ((a w).val S).val i
    let g (w : C) : ℝ × ℝ := ((β w).val S).val i
    have hval : Continuous (fun r : CF31ARRTWEllipsoid ↥S.val => r.val) := by
      unfold cf31ARRTWEllipsoidTopology31
      exact continuous_induced_dom
    have hproj : Continuous (fun y : cf31ARRTWOpenEllipsoidClosure31 0 1 => (y.val S).val i) :=
      (continuous_apply i).comp (hval.comp ((continuous_apply S).comp continuous_subtype_val))
    have hf : Continuous f := hproj.comp hac
    have hg : Continuous g := hproj.comp hbc
    exact congrFun (hf.ext_on hDense hg
      (fun w hw => congrArg (fun y : cf31ARRTWOpenEllipsoidClosure31 0 1 => (y.val S).val i)
        (hin w hw))) z
  refine ⟨O,hO,hzO,hT.mono (fun _ hz => hz.1.2),?_⟩
  intro z hz hr
  let w : C := ⟨z,hz,hr⟩
  exact ⟨u w,v w,rfl,rfl,hand w⟩

#print axioms cf31A5UnqualifiedGroundForget_closedLocal31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
