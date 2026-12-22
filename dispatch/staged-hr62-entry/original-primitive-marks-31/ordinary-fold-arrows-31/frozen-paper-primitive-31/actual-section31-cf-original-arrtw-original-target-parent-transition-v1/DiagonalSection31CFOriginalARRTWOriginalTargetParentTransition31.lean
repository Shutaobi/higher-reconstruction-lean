import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalNativeEdgeTransition31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalParentReserve31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterHemisphereSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChildReflection31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalChartRatiosNeighborhood31

/-! A true original chart-to-chart overlap component in the
same ambient Slot. Read all target child means and inward scales
through the actual source chart, then use the target's very same
weighted normalization and linear tangent chart. The positive
reserve is required at the overlap point, not positive target
collapsing scales. No full target atlas or orientation asserted. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalTargetParentTransition31 {k : WithTop ℕ∞}
    {C : Finset (Slot b n)} {N : Set (Chart ℝ b n)} {x₀ : Chart ℝ b n}
    {Z : CF31ARRTWOriginalTails31 b n}
    (F : CF31ARRTWOriginalShapeNeighborhood31 k N x₀ Z)
    (I : CF31ARRTWOriginalGraftIngress31 C N Z) (L : CF31ARRTWOriginalGraftClosure31 F I)
    (x : CF31ARRTWOriginalRelative31 C F.O) (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) :
    let J := CF31ARRTWNativeChildrenAt31 w₀ P.val
    let m (S : J) := S.val.card
    let h (S : J) := (cf31ARRTWOriginalChildren_proper31 _ _ _ S.property).2.1
    let a (w : CF31ARRTWEllipsoidProduct31 b n) (S : J) := cf31ARRTWChildCenterIn31 P S.val (h S) w
    let r (w : CF31ARRTWEllipsoidProduct31 b n) (S : J) := cf31ARRTWActualChildRadiusAll31 w P S.val (h S)
    ∀ u : J → ℝ × ℝ,
    0 < cf31ARRTWParentRadiusReserve31 (r (L.κ x).val) →
    ∃ (O : Set (Chart ℝ b n)) (q : Chart ℝ b n → J → ℝ × ℝ) (s : Chart ℝ b n → J → ℝ),
      IsOpen O ∧ x.val ∈ O ∧ O ⊆ F.O ∧ ContDiffOn ℝ k q O ∧ ContDiffOn ℝ k s O ∧
      ∀ y : CF31ARRTWOriginalRelative31 C F.O, y.val ∈ O →
        q y.val = cf31ARRTWCenterOrthogonal31 m u
          (cf31ARRTWRenormalizedChildCenters31 (a (L.κ y).val) (r (L.κ y).val)) ∧
        s y.val = r (L.κ y).val := by
  classical
  intro J m h a r u hxR
  have hS (S : J) : S.val.Nonempty :=
    cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P S.val S.property
  have e (S : J) := cf31ARRTWOriginalNativeEdgeTransition_read31 F I L x P S.val (hS S) (h S)
  let W (S : J) := Classical.choose (e S)
  let z (S : J) := Classical.choose (Classical.choose_spec (e S))
  have spec (S : J) := Classical.choose_spec (Classical.choose_spec (e S))
  let U := F.O ∩ ⋂ S : J, W S
  have hU : IsOpen U := F.isOpen_O.inter (isOpen_iInter_of_finite (fun S => (spec S).1))
  have hxU : x.val ∈ U := ⟨x.property.1,Set.mem_iInter.mpr (fun S => (spec S).2.1)⟩
  have sub (S : J) : U ⊆ W S := fun _ hy => Set.mem_iInter.mp hy.2 S
  let p (y : Chart ℝ b n) (S : J) := (z S y).1
  let s (y : Chart ℝ b n) (S : J) := (z S y).2
  have hp : ContDiffOn ℝ k p U :=
    contDiffOn_pi.mpr (fun S => ((spec S).2.2.2.1.fst).mono (sub S))
  have hs : ContDiffOn ℝ k s U :=
    contDiffOn_pi.mpr (fun S => ((spec S).2.2.2.1.snd).mono (sub S))
  have read (y : CF31ARRTWOriginalRelative31 C F.O) (hy : y.val ∈ U) :
      p y.val = a (L.κ y).val ∧ s y.val = r (L.κ y).val :=
    ⟨funext fun S => congrArg Prod.fst ((spec S).2.2.2.2 y (sub S hy)),
      funext fun S => congrArg Prod.snd ((spec S).2.2.2.2 y (sub S hy))⟩
  let reserve (y : Chart ℝ b n) := cf31ARRTWParentRadiusReserve31 (s y)
  have hreserve : ContDiffOn ℝ k reserve U := by
    unfold reserve cf31ARRTWParentRadiusReserve31
    exact contDiffOn_const.sub (ContDiffOn.sum (fun S _ => ((contDiffOn_pi.mp hs) S).pow 2))
  let O := U ∩ {y | 0 < reserve y}
  have hO : IsOpen O := hreserve.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hx : x.val ∈ O := by
    refine ⟨hxU,?_⟩
    change 0 < cf31ARRTWParentRadiusReserve31 (s x.val)
    rw [(read x hxU).2]
    exact hxR
  have hsqrt : ContDiffOn ℝ k (fun y => Real.sqrt (reserve y)) O :=
    (hreserve.mono Set.inter_subset_left).sqrt (fun y hy => (show 0 < reserve y from hy.2).ne')
  have hinv : ContDiffOn ℝ k (fun y => (Real.sqrt (reserve y))⁻¹) O :=
    hsqrt.inv (fun y hy => (Real.sqrt_pos.mpr (show 0 < reserve y from hy.2)).ne')
  let q (y : Chart ℝ b n) := cf31ARRTWCenterOrthogonal31 m u (cf31ARRTWRenormalizedChildCenters31 (p y) (s y))
  have hq : ContDiffOn ℝ k q O :=
    (cf31ARRTWCenterOrthogonal_contDiff31 m u).comp_contDiffOn (hinv.smul (hp.mono Set.inter_subset_left))
  refine ⟨O,q,s,hO,hx,fun _ hy => hy.1.1,hq,hs.mono Set.inter_subset_left,?_⟩
  intro y hy
  obtain ⟨eh,er⟩ := read y hy.1
  exact ⟨congrArg₂ (fun p s => cf31ARRTWCenterOrthogonal31 m u
      (cf31ARRTWRenormalizedChildCenters31 p s)) eh er,er⟩

#print axioms cf31ARRTWOriginalTargetParentTransition31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
