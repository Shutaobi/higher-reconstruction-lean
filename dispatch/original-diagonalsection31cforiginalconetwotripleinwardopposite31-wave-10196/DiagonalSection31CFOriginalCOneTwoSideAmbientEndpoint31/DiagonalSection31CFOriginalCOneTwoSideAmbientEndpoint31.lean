import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardTuple31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoThreeFactorProjection31
import Mathlib.Topology.Neighborhoods

/-! The same native whole factor and both retained triples converge
simultaneously along the indicated strict inward path. This installs the
literal endpoint in the ambient image closure of the genuine three-factor
graph. Transport back to the compact moment-one carrier is separate. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31COneTwoWholeSlots31 := ↥(cf31ARRTWWholeRetained31 0 2).val
abbrev CF31COneTwoTripleSlots31 (k : Fin 2) := ↥(cf31COneTwoTriple31 k).val
abbrev CF31COneTwoSideAmbient31 :=
  (CF31COneTwoWholeSlots31 → ℝ × ℝ) × ((k : Fin 2) → CF31COneTwoTripleSlots31 k → ℝ × ℝ)

def cf31COneTwoSideAmbientStrip31 (z : CF31COneTwoThreeCoordinates31) : CF31COneTwoSideAmbient31 :=
  (z.1.val, fun k => (z.2 k).val)

theorem cf31COneTwoSideAmbientStrip_continuous31 : Continuous cf31COneTwoSideAmbientStrip31 := by
  have h₀ : Continuous (Subtype.val :
      CF31ARRTWEllipsoid CF31COneTwoWholeSlots31 → CF31COneTwoWholeSlots31 → ℝ × ℝ) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have h₁ (k : Fin 2) : Continuous (Subtype.val :
      CF31ARRTWEllipsoid (CF31COneTwoTripleSlots31 k) → CF31COneTwoTripleSlots31 k → ℝ × ℝ) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  exact (h₀.comp continuous_fst).prodMk
    (continuous_pi (fun k => (h₁ k).comp ((continuous_apply k).comp continuous_snd)))

def cf31COneTwoSideTripleSlots31 (k : Fin 2) (p : ℝ × ℝ) (i : CF31COneTwoTripleSlots31 k) :
    ℝ × ℝ :=
  match i.val with
  | .inl _ => (p.1/3,p.2)
  | .inr (.inl _) => (p.1/3,-p.2)
  | .inr (.inr _) => (-2*p.1/3,0)

private theorem tripleSlotsAt_continuous31 (k : Fin 2) (i : CF31COneTwoTripleSlots31 k) :
    Continuous (fun p => cf31COneTwoSideTripleSlots31 k p i) := by
  rcases i with ⟨i,hi⟩
  rcases i with i | (i | i)
  · exact (continuous_fst.div_const _).prodMk continuous_snd
  · exact (continuous_fst.div_const _).prodMk continuous_snd.neg
  · exact ((continuous_const.mul continuous_fst).div_const _).prodMk continuous_const

def cf31COneTwoSideParentSlots31 (X H D : ℝ) (i : CF31COneTwoWholeSlots31) : ℝ × ℝ :=
  match i.val with
  | .inl _ => (X/2,H)
  | .inr (.inl _) => (X/2,-H)
  | .inr (.inr j) => (cf31COneTwoParentRawGround31 X D j,0)

private def ambientPath31 (j : Fin 2) (u v r : ℝ) : CF31COneTwoSideAmbient31 :=
  let s := cf31COneTwoGroundSide31 j
  let X := cf31COneTwoInwardX31 s u v r
  let H := cf31COneTwoInwardHeight31 v r
  let D := cf31COneTwoInwardGroundGap31 s u v r
  (cf31COneTwoSideParentSlots31 X H D,
    fun k i => cf31COneTwoSideTripleSlots31 k (cf31COneTwoInwardLabelledTripleCoords31 j k u v r) i)

def cf31COneTwoSideAmbientEndpoint31 (j : Fin 2) (u v : ℝ) : CF31COneTwoSideAmbient31 :=
  let s := cf31COneTwoGroundSide31 j
  (cf31COneTwoSideParentSlots31 (s*cf31COneTwoTripleFaceGroundGap31/2) 0 (cf31COneTwoTripleFaceGroundGap31),
    fun k i => cf31COneTwoSideTripleSlots31 k (cf31COneTwoInwardLabelledTripleLimit31 j k u v) i)

private theorem ambientPath_tendsto31 (j : Fin 2) (u v : ℝ)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    Tendsto (ambientPath31 j u v) (𝓝[>] (0:ℝ)) (𝓝 (cf31COneTwoSideAmbientEndpoint31 j u v)) := by
  let s := cf31COneTwoGroundSide31 j
  let X := cf31COneTwoInwardX31 s u v
  let H := cf31COneTwoInwardHeight31 v
  let D := cf31COneTwoInwardGroundGap31 s u v
  have hD : Continuous D := cf31COneTwoInwardGroundGap_continuous31 s u v
  have eD : D 0 = cf31COneTwoTripleFaceGroundGap31 := cf31COneTwoInwardGroundGap_zero31 s u v
  have hX : Continuous X := (continuous_id.mul continuous_const).add
    ((continuous_const.mul hD).div_const 2)
  have eX : X 0 = s*cf31COneTwoTripleFaceGroundGap31/2 := by
    change 0*u+s*D 0/2 = _
    rw [eD,zero_mul,zero_add]
  have hH : Continuous H := continuous_id.mul (continuous_const.add continuous_id)
  have eH : H 0 = 0 := zero_mul _
  have hP : Continuous (fun r => cf31COneTwoSideParentSlots31 (X r) (H r) (D r)) := by
    apply continuous_pi
    rintro ⟨i,hi⟩
    rcases i with i | (i | k)
    · exact (hX.div_const 2).prodMk hH
    · exact (hX.div_const 2).prodMk hH.neg
    · change Continuous (fun r : ℝ =>
        (-(X r)/2+(2*(k.val:ℝ)-1)*D r/2,(0:ℝ)))
      exact ((hX.neg.div_const 2).add ((continuous_const.mul hD).div_const 2)).prodMk
        continuous_const
  have hPt : Tendsto (fun r => cf31COneTwoSideParentSlots31 (X r) (H r) (D r)) (𝓝[>] (0:ℝ))
      (𝓝 (cf31COneTwoSideParentSlots31 (s*cf31COneTwoTripleFaceGroundGap31/2) 0 (cf31COneTwoTripleFaceGroundGap31))) := by
    have hp : Tendsto (fun r => cf31COneTwoSideParentSlots31 (X r) (H r) (D r)) (𝓝[>] (0:ℝ))
        (𝓝 (cf31COneTwoSideParentSlots31 (X 0) (H 0) (D 0))) := hP.continuousAt.continuousWithinAt
    rwa [eX,eH,eD] at hp
  have ht := cf31COneTwoInwardLabelledTripleCoords_tendsto31 j u v hE
  have hT : Tendsto (fun r => fun k i => cf31COneTwoSideTripleSlots31 k
        (cf31COneTwoInwardLabelledTripleCoords31 j k u v r) i)
      (𝓝[>] (0:ℝ))
      (𝓝 (fun k i => cf31COneTwoSideTripleSlots31 k (cf31COneTwoInwardLabelledTripleLimit31 j k u v) i)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tripleSlotsAt_continuous31 k i).continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht k)
  exact hPt.prodMk_nhds hT

private theorem ambientPath_eventually31 (j : Fin 2) (u v : ℝ) (hv : 0 ≤ v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ambientPath31 j u v r ∈ cf31COneTwoSideAmbientStrip31 ''
      Set.range (fun U : CFConfPlus31 ℝ 0 2 => cf31COneTwoThreeFactor31 (cf31ARRTWOpenEllipsoid31 U)) := by
  filter_upwards [cf31COneTwoInward_samePositiveTripleTuple31 j u v hv] with r hr
  obtain ⟨U,ha,hg,hw,ht⟩ := hr
  let z := cf31COneTwoThreeFactor31 (cf31ARRTWOpenEllipsoid31 U)
  refine ⟨z,⟨U,rfl⟩,?_⟩
  apply Prod.ext
  · funext i
    have h := hw i.val
    refine h.trans ?_
    rcases i with ⟨i,hi⟩
    rcases i with a | (a | k)
    · have e : a = 0 := Fin.ext (by omega)
      subst a
      exact ha
    · have e : a = 0 := Fin.ext (by omega)
      subst a
      exact congrArg bar ha
    · exact congrArg (fun f : Fin 2 → ℝ => (f k,(0:ℝ))) hg
  · funext k i
    obtain ⟨hp,hc,hg'⟩ := ht k
    have hslot : i.val ∈ ({(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr k)} :
        Finset (CFDoubleLabels31 0 2)) := i.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at hslot
    change (z.2 k).val i = cf31COneTwoSideTripleSlots31 k
      (cf31COneTwoInwardLabelledTripleCoords31 j k u v r) i
    rcases hslot with e | e | e
    · have e' : i = cf31COneTwoTripleUpper31 k := Subtype.ext e
      rw [e']
      exact hp
    · have e' : i = cf31COneTwoTripleLower31 k := Subtype.ext e
      rw [e']
      exact hc
    · have e' : i = cf31COneTwoTripleGround31 k := Subtype.ext e
      rw [e']
      exact hg'

theorem cf31COneTwoSideAmbientEndpoint_memClosure31 (j : Fin 2) (u v : ℝ) (hv : 0 ≤ v)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    cf31COneTwoSideAmbientEndpoint31 j u v ∈ closure (cf31COneTwoSideAmbientStrip31 ''
      Set.range (fun U : CFConfPlus31 ℝ 0 2 => cf31COneTwoThreeFactor31 (cf31ARRTWOpenEllipsoid31 U))) :=
  mem_closure_of_tendsto (ambientPath_tendsto31 j u v hE) (ambientPath_eventually31 j u v hv)

#print axioms cf31COneTwoSideAmbientStrip_continuous31
#print axioms cf31COneTwoSideAmbientEndpoint_memClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
