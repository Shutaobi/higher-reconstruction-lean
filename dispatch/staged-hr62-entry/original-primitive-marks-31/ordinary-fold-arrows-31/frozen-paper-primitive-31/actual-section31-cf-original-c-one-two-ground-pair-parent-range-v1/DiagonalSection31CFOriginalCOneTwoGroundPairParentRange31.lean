import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveRange31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureCompact31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual ground-pair collar range on the original ordered
one-aerial/two-ground all-subset closure. It uses only positive
representatives of the original chamber and compactness of that same
carrier. Both endpoint corners (zero height and zero ground gap) are
included, without assuming either invariant-triple chart or its range. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31COneTwoGroundPairParentScalar31 := ℝ × ℝ × ℝ

def cf31COneTwoGroundPairParentRead31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    CF31COneTwoGroundPairParentScalar31 :=
  (cf31COneTwoParentX31 w.val,cf31COneTwoParentH31 w.val,cf31COneTwoParentD31 w.val)

theorem cf31COneTwoGroundPairParentRead_continuous31 :
    Continuous cf31COneTwoGroundPairParentRead31 := by
  let C := cf31ARRTWOpenEllipsoidClosure31 0 2
  let p (i : CFDoubleLabels31 0 2) (w : C) := cf31COneTwoParentAt31 w.val i
  have hp (i : CFDoubleLabels31 0 2) : Continuous (p i) :=
    (cf31COneTwoParentAt_continuous31 i).comp continuous_subtype_val
  have hN : Continuous (p cf31COneTwoUpper31) := hp _
  have h₀ : Continuous (p (cf31COneTwoGround31 0)) := hp _
  have h₁ : Continuous (p (cf31COneTwoGround31 1)) := hp _
  have hX : Continuous (fun w : C => cf31COneTwoParentX31 w.val) :=
    hN.fst.sub ((h₀.fst.add h₁.fst).div_const 2)
  have hH : Continuous (fun w : C => cf31COneTwoParentH31 w.val) := hN.snd
  have hD : Continuous (fun w : C => cf31COneTwoParentD31 w.val) := h₁.fst.sub h₀.fst
  exact hX.prodMk (hH.prodMk hD)

private theorem cf31COneTwoGroundPairParentRead_closedRange31 :
    IsClosed (Set.range cf31COneTwoGroundPairParentRead31) := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  exact (isCompact_range cf31COneTwoGroundPairParentRead_continuous31).isClosed

private theorem cf31COneTwoGroundPairParentRead_positive31 (X H D : ℝ)
    (hH : 0 < H) (hD : 0 < D) (hM : X^2+2*H^2+D^2/2=1) :
    (X,H,D) ∈ Set.range cf31COneTwoGroundPairParentRead31 := by
  let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
  let w : cf31ARRTWOpenEllipsoidClosure31 0 2 :=
    ⟨cf31ARRTWOpenEllipsoid31 U,subset_closure ⟨U,rfl⟩⟩
  have hN : cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 = (X/2,H) :=
    cf31COneTwoParentPositive_wholeRead31 X H D hH hD hM _
  have hground (j : Fin 2) : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) =
      (cf31COneTwoParentRawGround31 X D j,0) :=
    cf31COneTwoParentPositive_wholeRead31 X H D hH hD hM _
  have g₀ : cf31COneTwoParentRawGround31 X D 0 = -X/2-D/2 := by
    unfold cf31COneTwoParentRawGround31
    have e : ((0:Fin 2).val : ℝ) = 0 := by norm_num
    rw [e]
    ring
  have g₁ : cf31COneTwoParentRawGround31 X D 1 = -X/2+D/2 := by
    unfold cf31COneTwoParentRawGround31
    have e : ((1:Fin 2).val : ℝ) = 1 := by norm_num
    rw [e]
    ring
  have h₀ := (hground 0).trans (congrArg (fun x : ℝ => (x,(0:ℝ))) g₀)
  have h₁ := (hground 1).trans (congrArg (fun x : ℝ => (x,(0:ℝ))) g₁)
  have hX : cf31COneTwoParentX31 w.val = X := by
    unfold cf31COneTwoParentX31
    rw [hN,h₀,h₁]
    change X/2-((-X/2-D/2)+(-X/2+D/2))/2 = X
    ring
  have hD' : cf31COneTwoParentD31 w.val = D := by
    unfold cf31COneTwoParentD31
    rw [h₀,h₁]
    change (-X/2+D/2)-(-X/2-D/2)=D
    ring
  have hH' : cf31COneTwoParentH31 w.val = H := congrArg Prod.snd hN
  exact ⟨w,Prod.ext hX (Prod.ext hH' hD')⟩

/-- Every ordered, correctly centered moment-one parent is the whole
factor of a genuine point in the original all-subset compactification.
The zero-zero endpoints use the very same inward ellipsoid limit, not
a fictitious strictly positive point or a disjoint-ratio blow-up. -/
theorem cf31COneTwoGroundPairParentRead_memRange31 (X H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hM : X^2+2*H^2+D^2/2=1) :
    (X,H,D) ∈ Set.range cf31COneTwoGroundPairParentRead31 := by
  let n (t : ℝ) := X^2+2*(H+t)^2+(D+t)^2/2
  let q (t : ℝ) := Real.sqrt (n t)
  let p (t : ℝ) : CF31COneTwoGroundPairParentScalar31 :=
    (X/q t,(H+t)/q t,(D+t)/q t)
  have hHc : Continuous (fun t : ℝ => H+t) := continuous_const.add continuous_id
  have hDc : Continuous (fun t : ℝ => D+t) := continuous_const.add continuous_id
  have hn : Continuous n :=
    (continuous_const.add (continuous_const.mul (hHc.pow 2))).add ((hDc.pow 2).div_const 2)
  have hq : Continuous q := Real.continuous_sqrt.comp hn
  have en : n 0 = 1 := by
    change X^2+2*(H+0)^2+(D+0)^2/2=1
    simpa only [add_zero] using hM
  have eq : q 0 = 1 := by
    change Real.sqrt (n 0) = 1
    rw [en,Real.sqrt_one]
  have hq₀ : q 0 ≠ 0 := by rw [eq]; exact one_ne_zero
  have hP : ContinuousAt p 0 :=
    (continuous_const.continuousAt.div hq.continuousAt hq₀).prodMk
      ((hHc.continuousAt.div hq.continuousAt hq₀).prodMk
        (hDc.continuousAt.div hq.continuousAt hq₀))
  have ep : p 0 = (X,H,D) := by
    change (X/q 0,(H+0)/q 0,(D+0)/q 0) = (X,H,D)
    simp only [eq,add_zero,div_one]
  have hlim : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 ((X,H,D) : CF31COneTwoGroundPairParentScalar31)) := by
    rw [← ep]
    exact hP.continuousWithinAt
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < n t :=
    nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage hn).mem_nhds (show 0 < n 0 by rw [en]; exact zero_lt_one))
  have hrange : ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ Set.range cf31COneTwoGroundPairParentRead31 := by
    filter_upwards [hpos,hne] with t ht hn'
    have hq' : 0 < q t := Real.sqrt_pos.mpr hn'
    have hqq : (q t)^2 = n t := Real.sq_sqrt hn'.le
    have bs : (X/q t)^2+2*((H+t)/q t)^2+((D+t)/q t)^2/2=1 := by
      calc
        _ = n t/(q t)^2 := by unfold n; ring
        _ = 1 := by rw [hqq,div_self hn'.ne']
    exact cf31COneTwoGroundPairParentRead_positive31 (X/q t) ((H+t)/q t) ((D+t)/q t)
      (div_pos (add_pos_of_nonneg_of_pos hH ht) hq')
      (div_pos (add_pos_of_nonneg_of_pos hD ht) hq') bs
  have h := mem_closure_of_tendsto hlim hrange
  rwa [cf31COneTwoGroundPairParentRead_closedRange31.closure_eq] at h

def cf31COneTwoGroundPairCollarRadius31 (d : ℝ) : ℝ := Real.sqrt (1-d^2/2)

def cf31COneTwoGroundPairCollarValue31 (d u v : ℝ) : CF31COneTwoGroundPairParentScalar31 :=
  (cf31COneTwoGroundPairCollarRadius31 d*u,cf31COneTwoGroundPairCollarRadius31 d*v,d)

/-- Collar read near the actual ordered ground-pair face D=0. The
cross-section uses the literal upper half of the parent ellipse, with
its two true zero-height endpoints. -/
theorem cf31COneTwoGroundPairCollarValue_memRange31 (d u v : ℝ)
    (hd : 0 ≤ d) (hsmall : d < 1/2) (hv : 0 ≤ v) (he : u^2+2*v^2=1) :
    cf31COneTwoGroundPairCollarValue31 d u v ∈ Set.range cf31COneTwoGroundPairParentRead31 := by
  let q := cf31COneTwoGroundPairCollarRadius31 d
  have hdd : d^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hd hsmall.le 2
  have hq : 0 ≤ 1-d^2/2 := by linarith only [hdd]
  have hq2 : q^2=1-d^2/2 := Real.sq_sqrt hq
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  change (q*u,q*v,d) ∈ Set.range cf31COneTwoGroundPairParentRead31
  apply cf31COneTwoGroundPairParentRead_memRange31 (q*u) (q*v) d (mul_nonneg hq₀ hv) hd
  calc
    _ = q^2*(u^2+2*v^2)+d^2/2 := by ring
    _ = 1 := by rw [he,mul_one,hq2]; ring

/-- No invariant triple is collapsed in this ground-pair region.
This quantitative separation uses only the original parent moment,
so it is independent of the pending triple import and uses neither an
assumed inverse nor a map to an alternative completion. -/
theorem cf31COneTwoGroundPair_parentNotTriple31
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (hD : cf31COneTwoParentD31 w.val < 1/2)
    (s : ℝ) (hs : s^2=1) :
    cf31COneTwoParentX31 w.val-s*cf31COneTwoParentD31 w.val/2 ≠ 0 ∨
      cf31COneTwoParentH31 w.val ≠ 0 := by
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  obtain ⟨_,h₀,hM⟩ := cf31COneTwoParent_spherical31 w.val w.property
  change X^2+2*H^2+D^2/2=1 at hM
  change 0 ≤ D at h₀
  change D < 1/2 at hD
  change X-s*D/2 ≠ 0 ∨ H ≠ 0
  by_cases h : X-s*D/2=0
  · apply Or.inr
    intro hv
    have e : X=s*D/2 := sub_eq_zero.mp h
    have hQ : X^2=D^2/4 := by
      calc
        X^2 = (s*D/2)^2 := congrArg (fun x : ℝ => x^2) e
        _ = s^2*D^2/4 := by ring
        _ = D^2/4 := by rw [hs,one_mul]
    have hB : D^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ h₀ hD.le 2
    rw [hQ,hv] at hM
    norm_num at hM
    linarith only [hB,hM]
  · exact Or.inl h

#print axioms cf31COneTwoGroundPairParentRead_continuous31
#print axioms cf31COneTwoGroundPairParentRead_memRange31
#print axioms cf31COneTwoGroundPairCollarValue_memRange31
#print axioms cf31COneTwoGroundPair_parentNotTriple31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
