import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardOpposite31

/-! The actual whole and *both* triple factors of the same positive
inward path in one statement. This packs, without choosing a boundary
value, the explicit continuous right-hand representative of the triple
coordinates in their original slots. It has no assumed global range
identity, analytic form, or topology transport. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoInwardLabelledTripleCoords31 (j k : Fin 2) (u v r : ℝ) : ℝ × ℝ :=
  if k = j then cf31COneTwoInwardTripleCoordinates31 u v r
  else cf31COneTwoInwardOppositeCoordinates31 j k u v r

def cf31COneTwoInwardLabelledTripleLimit31 (j k : Fin 2) (u v : ℝ) : ℝ × ℝ :=
  if k = j then (u,v)
  else (cf31COneTwoGroundSide31 j*cf31COneTwoTripleFaceGroundGap31 / Real.sqrt (8/9:ℝ),0)

theorem cf31COneTwoInwardLabelledTripleCoords_tendsto31 (j : Fin 2) (u v : ℝ)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    Tendsto (fun r => fun k => cf31COneTwoInwardLabelledTripleCoords31 j k u v r)
      (𝓝[>] (0:ℝ)) (𝓝 (fun k => cf31COneTwoInwardLabelledTripleLimit31 j k u v)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hk : k = j
  · simpa only [cf31COneTwoInwardLabelledTripleCoords31,cf31COneTwoInwardLabelledTripleLimit31,if_pos hk]
      using cf31COneTwoInwardTripleCoordinates_tendsto31 u v hE
  · simpa only [cf31COneTwoInwardLabelledTripleCoords31,cf31COneTwoInwardLabelledTripleLimit31,if_neg hk]
      using cf31COneTwoInwardOppositeCoordinates_tendsto31 j k (Ne.symm hk) u v

theorem cf31COneTwoInward_samePositiveTripleTuple31 (j : Fin 2) (u v : ℝ) (hv : 0 ≤ v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ U : CFConfPlus31 ℝ 0 2,
      let s := cf31COneTwoGroundSide31 j
      let X := cf31COneTwoInwardX31 s u v r
      let H := cf31COneTwoInwardHeight31 v r
      let D := cf31COneTwoInwardGroundGap31 s u v r
      U.air 0 = (X/2,H) ∧ U.real = cf31COneTwoParentRawGround31 X D ∧
      (∀ i : CFDoubleLabels31 0 2,
        (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWWholeRetained31 0 2)).val
          ⟨i,Finset.mem_univ _⟩ = cf31DoubleOpenPoint U i) ∧
      ∀ k : Fin 2,
        let z := cf31ARRTWOpenEllipsoid31 U (cf31COneTwoTriple31 k)
        let uv := cf31COneTwoInwardLabelledTripleCoords31 j k u v r
        z.val (cf31COneTwoTripleUpper31 k) = (uv.1/3,uv.2) ∧
        z.val (cf31COneTwoTripleLower31 k) = (uv.1/3,-uv.2) ∧
        z.val (cf31COneTwoTripleGround31 k) = (-2*uv.1/3,0) := by
  let s := cf31COneTwoGroundSide31 j
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hin := cf31COneTwoInward_strictEventually31 s u v (cf31COneTwoGroundSide_square31 j) hv
  filter_upwards [hpos,hin] with r hr hi
  obtain ⟨hH,hD,hM⟩ := hi
  let X := cf31COneTwoInwardX31 s u v r
  let H := cf31COneTwoInwardHeight31 v r
  let D := cf31COneTwoInwardGroundGap31 s u v r
  let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
  refine ⟨U, rfl,rfl,(fun i => cf31COneTwoParentPositive_wholeRead31 X H D hH hD hM i),?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [cf31COneTwoInwardLabelledTripleCoords31,if_pos rfl]
      using cf31COneTwoInwardTripleRead31 j u v r hr hv hD hM
  · simpa only [cf31COneTwoInwardLabelledTripleCoords31,if_neg hk]
      using cf31COneTwoInwardOppositeTripleRead31 j k u v r hr hv hD hM

#print axioms cf31COneTwoInwardLabelledTripleCoords_tendsto31
#print axioms cf31COneTwoInward_samePositiveTripleTuple31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
