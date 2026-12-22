import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapChartRead31
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-! Continuity of the inverse of the three original gap charts is
checked in the same all-factor compact chamber. For each gap the whole
factor and both native invariant triples have continuous Euclidean
point reads; the remaining topology follows from the existing
three-factor embedding. The boundaries b=0 are included. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private def cf31COneTwoAerialGapFactorSlots31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    ((↥(cf31ARRTWWholeRetained31 0 2).val) → ℝ × ℝ) ×
      ((j : Fin 2) → ↥(cf31COneTwoTriple31 j).val → ℝ × ℝ) :=
  ((w.val (cf31ARRTWWholeRetained31 0 2)).val,fun j => (w.val (cf31COneTwoTriple31 j)).val)

private theorem cf31COneTwoAerialGapFactorSlots_embedding31 :
    Topology.IsClosedEmbedding cf31COneTwoAerialGapFactorSlots31 := by
  let C := cf31ARRTWOpenEllipsoidClosure31 0 2
  let B := cf31ARRTWWholeRetained31 0 2
  letI : CompactSpace C := cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  have hval (S : CF31ARRTWRetainedSubset31 0 2) :
      Continuous (fun z : CF31ARRTWEllipsoid (↥S.val) => z.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have h (S : CF31ARRTWRetainedSubset31 0 2) :
      Continuous (fun w : C => (w.val S).val) := by
    have h' : Continuous (fun w : CF31ARRTWEllipsoidProduct31 0 2 => w S) := continuous_apply S
    exact ((hval S).comp h').comp continuous_subtype_val
  have hc : Continuous cf31COneTwoAerialGapFactorSlots31 :=
    (h B).prodMk (continuous_pi (fun j => h (cf31COneTwoTriple31 j)))
  refine hc.isClosedEmbedding ?_
  intro w z e
  have eB : w.val B = z.val B := Subtype.ext (congrArg Prod.fst e)
  have eT (j : Fin 2) : w.val (cf31COneTwoTriple31 j) = z.val (cf31COneTwoTriple31 j) :=
    Subtype.ext (congrArg (fun x : ((↥B.val) → ℝ × ℝ) ×
      ((k : Fin 2) → ↥(cf31COneTwoTriple31 k).val → ℝ × ℝ) => x.2 j) e)
  exact Subtype.ext (cf31COneTwoThreeFactor_injOn31 w.property z.property (Prod.ext eB (funext eT)))

private theorem cf31COneTwoAerialGapChartEquiv_invContinuous31 (i : Fin 3) :
    Continuous (cf31COneTwoAerialGapChartEquiv31 i).symm := by
  let C := cf31COneTwoAerialGapTarget31 i
  let f := cf31COneTwoAerialGapChartEquiv31 i
  let F (p : C) := (f.symm p).val
  let P (p : C) := cf31COneTwoAerialGapParent31 p.val
  have hp : Continuous P := cf31COneTwoAerialGapParent_continuous31.comp continuous_subtype_val
  have hX : Continuous (fun p : C => (P p).1) := hp.fst
  have hH : Continuous (fun p : C => (P p).2.1) := hp.snd.fst
  have hD : Continuous (fun p : C => (P p).2.2) := hp.snd.snd
  have eP (p : C) : cf31COneTwoGroundPairParentRead31 (F p) = P p :=
    cf31COneTwoAerialGapChartEquiv_nativeRead31 i p
  have hraw (j : Fin 2) (a : ↥(cf31COneTwoTriple31 j).val) :
      Continuous (fun p : C => cf31COneTwoGroundPairTriplePoints31 j (P p) a) := by
    rcases a with ⟨a,ha⟩
    rcases a with b | (b | k)
    · exact (hX.div_const 2).prodMk hH
    · exact (hX.div_const 2).prodMk hH.neg
    · change Continuous (fun p : C =>
        (-(P p).1/2+(2*(k.val:ℝ)-1)*(P p).2.2/2,(0:ℝ)))
      exact ((hX.neg.div_const 2).add ((continuous_const.mul hD).div_const 2)).prodMk continuous_const
  have hw (a : ↥(cf31ARRTWWholeRetained31 0 2).val) :
      Continuous (fun p : C => ((F p).val (cf31ARRTWWholeRetained31 0 2)).val a) := by
    have h := cf31COneTwoParent_readSlots31
    rcases a with ⟨a,ha⟩
    rcases a with k | (k | j)
    · have h0 : k=0 := Fin.ext (by omega)
      subst k
      have e : (fun p : C => ((F p).val (cf31ARRTWWholeRetained31 0 2)).val
          ⟨.inl 0,ha⟩) = fun p => ((P p).1/2,(P p).2.1) := by
        funext p
        obtain ⟨hN,_,_,_⟩ := h (F p).val (F p).property
        have ee := eP p
        exact hN.trans (congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => (q.1/2,q.2.1)) ee)
      rw [e]
      exact (hX.div_const 2).prodMk hH
    · have h0 : k=0 := Fin.ext (by omega)
      subst k
      have e : (fun p : C => ((F p).val (cf31ARRTWWholeRetained31 0 2)).val
          ⟨.inr (.inl 0),ha⟩) = fun p => ((P p).1/2,-(P p).2.1) := by
        funext p
        obtain ⟨_,hS,_,_⟩ := h (F p).val (F p).property
        exact hS.trans
          (congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => (q.1/2,-q.2.1)) (eP p))
      rw [e]
      exact (hX.div_const 2).prodMk hH.neg
    · rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
      · have e : (fun p : C => ((F p).val (cf31ARRTWWholeRetained31 0 2)).val
            ⟨.inr (.inr 0),ha⟩) = fun p => (-(P p).1/2-(P p).2.2/2,(0:ℝ)) := by
          funext p
          obtain ⟨_,_,h₀,_⟩ := h (F p).val (F p).property
          exact h₀.trans
            (congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => (-q.1/2-q.2.2/2,(0:ℝ))) (eP p))
        rw [e]
        exact ((hX.neg.div_const 2).sub (hD.div_const 2)).prodMk continuous_const
      · have e : (fun p : C => ((F p).val (cf31ARRTWWholeRetained31 0 2)).val
            ⟨.inr (.inr 1),ha⟩) = fun p => (-(P p).1/2+(P p).2.2/2,(0:ℝ)) := by
          funext p
          obtain ⟨_,_,_,h₁⟩ := h (F p).val (F p).property
          exact h₁.trans
            (congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => (-q.1/2+q.2.2/2,(0:ℝ))) (eP p))
        rw [e]
        exact ((hX.neg.div_const 2).add (hD.div_const 2)).prodMk continuous_const
  have ht (j : Fin 2) (a : ↥(cf31COneTwoTriple31 j).val) :
      Continuous (fun p : C => ((F p).val (cf31COneTwoTriple31 j)).val a) := by
    let T := ↥(cf31COneTwoTriple31 j).val
    let x (p : C) (b : T) := cf31COneTwoGroundPairTriplePoints31 j (P p) b
    let c (p : C) := cf31ARRTWClusterCenter31 Finset.univ (x p)
    let d (p : C) (b : T) := x p b-c p
    let r (p : C) := cf31ARRTWClusterRadius31 Finset.univ (x p)
    have hc₀ : Continuous (fun p : C => (c p).1) :=
      (continuous_finset_sum (Finset.univ : Finset T) (fun b _ => (hraw j b).fst)).div_const _
    have hc₁ : Continuous (fun p : C => (c p).2) :=
      (continuous_finset_sum (Finset.univ : Finset T) (fun b _ => (hraw j b).snd)).div_const _
    have hc : Continuous c := hc₀.prodMk hc₁
    have hd (b : T) : Continuous (fun p : C => d p b) := (hraw j b).sub hc
    have hr : Continuous r := Real.continuous_sqrt.comp
      (continuous_finset_sum (Finset.univ : Finset T) (fun b _ =>
        ((hd b).fst.pow 2).add ((hd b).snd.pow 2)))
    have hrp (p : C) : r p ≠ 0 := by
      have h := cf31COneTwoAerialGap_tripleRadius_pos31 i (f.symm p) j
      change 0 < cf31ARRTWClusterRadius31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 (F p))) at h
      rw [eP] at h
      exact h.ne'
    have er : (fun p : C => ((F p).val (cf31COneTwoTriple31 j)).val a) =
        fun p => ((d p a).1/r p,(d p a).2/r p) := by
      funext p
      have h := cf31COneTwoAerialGap_tripleNativeRead31 i (f.symm p) j a
      change ((F p).val (cf31COneTwoTriple31 j)).val a =
        cf31ARRTWClusterShape31 Finset.univ
          (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 (F p))) a at h
      rw [eP] at h
      refine h.trans ?_
      apply Prod.ext
      · change (r p)⁻¹*(d p a).1=(d p a).1/r p
        exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
      · change (r p)⁻¹*(d p a).2=(d p a).2/r p
        exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    rw [er]
    exact ((hd a).fst.div hr hrp).prodMk ((hd a).snd.div hr hrp)
  have hF : Continuous F := by
    apply cf31COneTwoAerialGapFactorSlots_embedding31.isEmbedding.continuous_iff.mpr
    exact (continuous_pi hw).prodMk (continuous_pi (fun j => continuous_pi (ht j)))
  exact hF.subtype_mk _

def cf31COneTwoAerialGapChartHomeomorph31 (i : Fin 3) :
    (cf31COneTwoAerialGapSource31 i) ≃ₜ (cf31COneTwoAerialGapTarget31 i) :=
  ⟨cf31COneTwoAerialGapChartEquiv31 i, cf31COneTwoAerialGapChartRead_continuous31 i,
    cf31COneTwoAerialGapChartEquiv_invContinuous31 i⟩

theorem cf31COneTwoAerialGapChartBoundary_height31 (i : Fin 3)
    (p : cf31COneTwoAerialGapTarget31 i) :
    cf31COneTwoParentH31 ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val.val = 0 ↔
      p.val.2=0 := by
  have h : cf31COneTwoParentH31 ((cf31COneTwoAerialGapChartHomeomorph31 i).symm p).val.val =
      p.val.2/cf31COneTwoAerialGapQ31 p.val :=
    congrArg (fun q : CF31COneTwoGroundPairParentScalar31 => q.2.1)
      (cf31COneTwoAerialGapChartEquiv_nativeRead31 i p)
  rw [h]
  constructor
  · intro hq
    have hq' := (div_eq_iff (cf31COneTwoAerialGapQ_pos31 p.val).ne').mp hq
    exact hq'.trans (zero_mul _)
  · intro e
    rw [e,zero_div]

#print axioms cf31COneTwoAerialGapChartHomeomorph31
#print axioms cf31COneTwoAerialGapChartBoundary_height31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
