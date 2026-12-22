import HigherReconstruction.HRMarkedCFOriginalS2RefilledArcs31
import HigherReconstruction.HRMarkedCFOriginalS2ColourSource31

/-! Every allowed reattachment yields a genuine clean Type-(a) face.
The original inside arrows remain literal, no inside source escapes,
and there are no extra parallel outside rows after contraction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

def cfOriginalS2RefilledFace31 (u : CFOriginalS2RefillSelection31 F L h) :
    RealFace (cfOriginalS2RefilledCodim31 F L h u) where
  aerials := F.aerials
  grounds := F.grounds
  before := F.before
  interval := F.interval
  prefix_bound := F.prefix_bound
  nontrivial := F.nontrivial
  quotient_nontrivial := F.quotient_nontrivial

theorem cfOriginalS2RefilledFace_inner31 (u : CFOriginalS2RefillSelection31 F L h) :
    (cfOriginalS2RefilledFace31 F L h u).inner = F.inner := by
  ext a
  constructor
  · intro ha
    have ha' := Finset.mem_filter.mp ha
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp ha'.1
    cases j with
    | inl j =>
      have he : ((cfRealActualAxes31 F L h) (.inl j)).val = a := e
      have he' : a ∈ G.arcs := he ▸ ((cfRealActualAxes31 F L h) (.inl j)).property
      exact Finset.mem_filter.mpr ⟨he',ha'.2⟩
    | inr j =>
      have he : cfOriginalS2RefillOutsideArc31 F L h j (u j) = a := e
      exact (cfOriginalS2RefillOutsideArc_outside31 F L h j (u j) (he.symm ▸ ha'.2.1)).elim
  · intro ha
    have hh := Finset.mem_filter.mp ha
    let a' : ↥G.arcs := ⟨a,hh.1⟩
    obtain ⟨j,e⟩ := cfOriginalS2Source_has_inner31 F L h a' hh.2.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨.inl j,Finset.mem_univ _,congrArg Subtype.val e⟩,hh.2⟩

theorem cfOriginalS2RefilledFace_noEscape31 (u : CFOriginalS2RefillSelection31 F L h)
    (a : ↥(cfOriginalS2RefilledCodim31 F L h u).arcs) :
    ¬(cfOriginalS2RefilledFace31 F L h u).escapes a := by
  obtain ⟨i,rfl⟩ := (cfOriginalS2RefilledAxisEquiv31 F L h u).surjective a
  intro ha
  cases i with
  | inl j => exact ha.2 (cfRealActualAxis_inside31 F L h j).2
  | inr j => exact cfOriginalS2RefillOutsideArc_outside31 F L h j (u j) ha.1

theorem cfOriginalS2RefilledFace_noParallel31 (u : CFOriginalS2RefillSelection31 F L h)
    (a b : ↥(cfOriginalS2RefilledCodim31 F L h u).arcs) :
    (cfOriginalS2RefilledFace31 F L h u).parallel a b → a=b := by
  let e := cfOriginalS2RefilledAxisEquiv31 F L h u
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨j,rfl⟩ := e.surjective b
  intro hp
  cases i with
  | inl i => exact (hp.1 (cfRealActualAxis_inside31 F L h i).1).elim
  | inr i =>
    cases j with
    | inl j => exact (hp.2.1 (cfRealActualAxis_inside31 F L h j).1).elim
    | inr j =>
      have he : cfOriginalS2CollapseArc31 F (cfOriginalS2RefillOutsideArc31 F L h i (u i)) =
          cfOriginalS2CollapseArc31 F (cfOriginalS2RefillOutsideArc31 F L h j (u j)) := hp.2.2
      rw [cfOriginalS2RefillOutsideArc_contract31,cfOriginalS2RefillOutsideArc_contract31] at he
      exact congrArg (fun z => e (.inr z)) (cfOriginalS2OutsidePair_injective31 F L h he)

theorem cfOriginalS2RefilledFace_clean31 (u : CFOriginalS2RefillSelection31 F L h) :
    (cfOriginalS2RefilledFace31 F L h u).Clean := by
  refine ⟨?_,cfOriginalS2RefilledFace_noEscape31 F L h u,cfOriginalS2RefilledFace_noParallel31 F L h u⟩
  rw [cfOriginalS2RefilledFace_inner31]
  exact h.1

#print axioms cfOriginalS2RefilledFace_inner31
#print axioms cfOriginalS2RefilledFace_noEscape31
#print axioms cfOriginalS2RefilledFace_noParallel31
#print axioms cfOriginalS2RefilledFace_clean31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
