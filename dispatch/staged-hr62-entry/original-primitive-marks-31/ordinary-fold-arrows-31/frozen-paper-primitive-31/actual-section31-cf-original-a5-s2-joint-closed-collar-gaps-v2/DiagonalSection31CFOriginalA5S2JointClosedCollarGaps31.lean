import HigherReconstruction.DiagonalSection31CFOriginalA5S2PositiveAmbientGerm31

/-! A genuine joint admissibility neighborhood through the original
S₂ boundary, with the outer factor fixed. The raw cross-block gaps,
unlike within-cluster distances or heights, are strict already at
zero scale. The closed carrier keeps a zero normal coordinate; an
actual parent configuration is made only on its strictly inward
part. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

theorem cf31A5ActualRawGaps_zero31
    (X : (cfRealNearInner31 F h).X (K:=ℝ)) :
    cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      X y (cfRealExactGroundMark31 F) 0 := by
  unfold cfRealActualRawGaps31
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [zero_mul]
    exact cfRealActualFactorAirPositive31 (cfRealNearOuter31 F h) y j
  · intro i j hj
    rw [zero_mul,add_zero]
    exact cfRealActualFactorGroundIncreasing31 (cfRealNearOuter31 F h) y hj
  · intro i j hj
    rw [zero_mul,add_zero]
    exact cfRealActualFactorGroundIncreasing31 (cfRealNearOuter31 F h) y hj

/-- This domain puts no sign constraint on the ambient scale. The
boundary and inward parts are cut out by the actual scale projection. -/
def cf31A5JointAmbientOpenBase31 : Set (CF31A5PositiveAmbient31 F) :=
  (fun z : CF31A5PositiveAmbient31 F => z.1) ⁻¹'
    actualRealChartDomain31 (F.aerials.card-1) F.grounds.card

theorem cf31A5JointAmbientOpenBase_isOpen31 :
    IsOpen (cf31A5JointAmbientOpenBase31 F) :=
  (cf31ActualRealChartDomain_isOpen31 (F.aerials.card-1) F.grounds.card).preimage continuous_fst

def cf31A5JointAmbientInner31 (z : cf31A5JointAmbientOpenBase31 F) :
    (cfRealNearInner31 F h).X (K:=ℝ) :=
  cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha ⟨z.val.1,z.property⟩

/-- Exactly the original finite gap predicate on this signed ambient
domain, not combined with the strictly positive inward condition. -/
def cf31A5JointAmbientRawGap31 (z : cf31A5JointAmbientOpenBase31 F) : Prop :=
  cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
    (cf31A5JointAmbientInner31 F h ha z) y (cfRealExactGroundMark31 F) z.val.2

private theorem cf31A5JointAmbientInner_continuous31 :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
    Continuous (cf31A5JointAmbientInner31 F h ha) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  have hp : Continuous (fun z : cf31A5JointAmbientOpenBase31 F =>
      (⟨z.val.1,z.property⟩ : OpenChart ℝ (F.aerials.card-1) F.grounds.card)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property)
  exact (cf31A5PositiveFactorChart_continuous31 (cfRealNearInner31 F h) ha).comp hp

theorem cf31A5JointAmbientRawGap_isOpen31 :
    IsOpen {z : cf31A5JointAmbientOpenBase31 F | cf31A5JointAmbientRawGap31 F h ha y z} := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  let T := cf31A5JointAmbientOpenBase31 F
  let q := cfRealExactGroundMark31 F
  let P (v : CFRealInnerVertex31 F) (z : T) :=
    cfRealFactorPoint31 (cfRealNearInner31 F h) (cf31A5JointAmbientInner31 F h ha z) v
  let Q (v : CFRealOuterVertex31 F) := cfRealFactorPoint31 (cfRealNearOuter31 F h) y v
  let r (z : T) := z.val.2
  let shift (i : Fin F.grounds.card) (z : T) := (Q (.inr q)).1+r z*(P (.inr i) z).1
  have hr : Continuous r := continuous_snd.comp continuous_subtype_val
  have hp (v : CFRealInnerVertex31 F) : Continuous (P v) :=
    (cfRealActualFactorPoint_continuous31 (K:=ℝ) _ v).comp
      (cf31A5JointAmbientInner_continuous31 F h ha)
  have hs (i : Fin F.grounds.card) : Continuous (shift i) :=
    continuous_const.add (hr.mul (hp (.inr i)).fst)
  let IA := Fin F.aerials.card × Fin (b+1-F.aerials.card)
  let IL := Fin F.grounds.card × {i : Fin (m-F.grounds.card+1) // i < q}
  let IR := Fin F.grounds.card × {i : Fin (m-F.grounds.card+1) // q < i}
  let A (i : IA) : Set T := {z | r z*(P (.inl i.1) z).2 < (Q (.inl i.2)).2}
  let L (i : IL) : Set T := {z | (Q (.inr i.2.val)).1 < shift i.1 z}
  let R (i : IR) : Set T := {z | shift i.1 z < (Q (.inr i.2.val)).1}
  have hA (i : IA) : IsOpen (A i) := isOpen_lt (hr.mul (hp (.inl i.1)).snd) continuous_const
  have hL (i : IL) : IsOpen (L i) := isOpen_lt continuous_const (hs i.1)
  have hR (i : IR) : IsOpen (R i) := isOpen_lt (hs i.1) continuous_const
  have e : {z : T | cf31A5JointAmbientRawGap31 F h ha y z} =
      (⋂ i,A i) ∩ ((⋂ i,L i) ∩ (⋂ i,R i)) := by
    ext z
    constructor
    · rintro ⟨air,left,right⟩
      exact ⟨Set.mem_iInter.mpr (fun i => air i.1 i.2),
        Set.mem_iInter.mpr (fun i => left i.1 i.2.val i.2.property),
        Set.mem_iInter.mpr (fun i => right i.1 i.2.val i.2.property)⟩
    · rintro ⟨air,left,right⟩
      exact ⟨fun i j => Set.mem_iInter.mp air (i,j),
        fun i j hj => Set.mem_iInter.mp left (i,⟨j,hj⟩),
        fun i j hj => Set.mem_iInter.mp right (i,⟨j,hj⟩)⟩
  rw [e]
  exact (isOpen_iInter_of_finite hA).inter
    ((isOpen_iInter_of_finite hL).inter (isOpen_iInter_of_finite hR))

def cf31A5JointAmbientGapOpen31 : Set (CF31A5PositiveAmbient31 F) :=
  (Subtype.val : cf31A5JointAmbientOpenBase31 F → CF31A5PositiveAmbient31 F) ''
    {z | cf31A5JointAmbientRawGap31 F h ha y z}

theorem cf31A5JointAmbientGapOpen_isOpen31 :
    IsOpen (cf31A5JointAmbientGapOpen31 F h ha y) :=
  (cf31A5JointAmbientOpenBase_isOpen31 F).isOpenMap_subtype_val _
    (cf31A5JointAmbientRawGap_isOpen31 F h ha y)

theorem cf31A5JointAmbientGapOpen_zero31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5JointAmbientGapOpen31 F h ha y := by
  let z : cf31A5JointAmbientOpenBase31 F := ⟨(x.val,0),x.property⟩
  exact ⟨z,cf31A5ActualRawGaps_zero31 F h y (cf31A5JointAmbientInner31 F h ha z),rfl⟩

/-- Restrict the same ambient open set to the original nonnegative
normal direction. Its positive part reads the actual CF insertion. -/
def cf31A5JointAmbientClosedCollar31 : Set (CF31A5PositiveAmbient31 F) :=
  cf31A5JointAmbientGapOpen31 F h ha y ∩ {z | 0 ≤ z.2}

theorem cf31A5JointAmbientClosedCollar_zero31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5JointAmbientClosedCollar31 F h ha y :=
  ⟨cf31A5JointAmbientGapOpen_zero31 F h ha y x,show (0:ℝ) ≤ 0 from le_rfl⟩

theorem cf31A5JointAmbientGapOpen_inwardRead31
    (z : CF31A5PositiveAmbient31 F) (hz : z ∈ cf31A5JointAmbientGapOpen31 F h ha y) (hr : 0 < z.2) :
    ∃ hp : z ∈ cf31A5PositiveAmbientBasic31 F,
      cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y ⟨z,hp⟩) := by
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨⟨u.property,hr⟩,hu⟩

#print axioms cf31A5ActualRawGaps_zero31
#print axioms cf31A5JointAmbientRawGap_isOpen31
#print axioms cf31A5JointAmbientGapOpen_isOpen31
#print axioms cf31A5JointAmbientClosedCollar_zero31
#print axioms cf31A5JointAmbientGapOpen_inwardRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
