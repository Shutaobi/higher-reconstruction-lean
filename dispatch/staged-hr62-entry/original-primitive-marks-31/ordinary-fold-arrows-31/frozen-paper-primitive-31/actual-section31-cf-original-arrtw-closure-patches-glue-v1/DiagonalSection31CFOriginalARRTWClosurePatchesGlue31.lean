import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenOrbitEllipsoid31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31
import Mathlib.Topology.Separation.Hausdorff

/-! The original labelled open inclusion in the same published corner
space supplies a single dense subset on every chart overlap. Any
continuous chart reads into the actual ARRTW closure then glue into
one continuous map. The full original tuple agrees on overlap, one
labelled Euclidean coordinate at a time. No smoothness or injectivity
of that topological map is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open Filter Topology
open private cf31ARRTWEllipsoid_evalContinuous31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31

variable {b n : ℕ}

private theorem cf31ARRTWOriginalClosurePatchCoordinateContinuous31
    {X : Type*} [TopologicalSpace X] {V : Set X}
    (f : V → cf31ARRTWOpenEllipsoidClosure31 b n) (hf : Continuous f)
    (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
    Continuous (fun y : V => ((f y).val S).val i) :=
  (cf31ARRTWEllipsoid_evalContinuous31 S i).comp (continuous_subtype_val.comp hf)

theorem cf31ARRTW_originalClosurePatches_overlap31
    {X : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (hj : DenseRange j) (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (f : V → cf31ARRTWOpenEllipsoidClosure31 b n)
    (g : W → cf31ARRTWOpenEllipsoidClosure31 b n)
    (hf : Continuous f) (hg : Continuous g)
    (rf : ∀ q (h : j q ∈ V), (f ⟨j q,h⟩).val = cf31ARRTWOpenOrbitEllipsoid31 q)
    (rg : ∀ q (h : j q ∈ W), (g ⟨j q,h⟩).val = cf31ARRTWOpenOrbitEllipsoid31 q) :
    ∀ (x : X) (v : x ∈ V) (w : x ∈ W), f ⟨x,v⟩ = g ⟨x,w⟩ := by
  let E : Set X := V ∩ W
  let D : Set E := {x | x.val ∈ Set.range j}
  have hd : Dense D := by
    intro x
    apply mem_closure_iff.mpr
    intro P hP hxp
    obtain ⟨Q,hQ,e⟩ := isOpen_induced_iff.mp hP
    have hqx : x.val ∈ Q := by
      change x ∈ (Subtype.val : E → X) ⁻¹' Q
      rw [e]
      exact hxp
    have hcx : x.val ∈ closure (Set.range j) := hj x.val
    obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp hcx (Q ∩ E)
      (hQ.inter (hV.inter hW)) ⟨hqx,x.property⟩
    refine ⟨⟨z,hz.2⟩,?_,hs⟩
    rw [← e]
    exact hz.1
  let l (x : E) : V := ⟨x.val,x.property.1⟩
  let r (x : E) : W := ⟨x.val,x.property.2⟩
  have hl : Continuous l := continuous_subtype_val.subtype_mk _
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  intro x v w
  apply Subtype.ext
  funext S
  apply Subtype.ext
  funext i
  let F (x : E) := ((f (l x)).val S).val i
  let H (x : E) := ((g (r x)).val S).val i
  have hF : Continuous F := (cf31ARRTWOriginalClosurePatchCoordinateContinuous31 f hf S i).comp hl
  have hH : Continuous H := (cf31ARRTWOriginalClosurePatchCoordinateContinuous31 g hg S i).comp hr
  have e : Set.EqOn F H D := by
    intro y hy
    obtain ⟨q,hq⟩ := hy
    have e₁ : (f (l y)).val = cf31ARRTWOpenOrbitEllipsoid31 q := by
      have hqV : j q ∈ V := hq.symm ▸ y.property.1
      have he : l y = (⟨j q,hqV⟩ : V) := Subtype.ext hq.symm
      rw [he]
      exact rf q hqV
    have e₂ : (g (r y)).val = cf31ARRTWOpenOrbitEllipsoid31 q := by
      have hqW : j q ∈ W := hq.symm ▸ y.property.2
      have he : r y = (⟨j q,hqW⟩ : W) := Subtype.ext hq.symm
      rw [he]
      exact rg q hqW
    exact congrArg (fun p : CF31ARRTWEllipsoidProduct31 b n => (p S).val i) (e₁.trans e₂.symm)
  exact congrFun (hF.ext_on hd hH e) (⟨x,v,w⟩ : E)

/-- The same published space X and its same labelled open embedding
appear in the conclusion. Each local closure map uses the chart read
at its literal point; no new topology on X is constructed. -/
theorem cf31ARRTW_originalClosurePatches_glue31
    {X ι : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (hj : DenseRange j)
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    (f : (i : ι) → V i → cf31ARRTWOpenEllipsoidClosure31 b n)
    (hf : ∀ i, Continuous (f i))
    (read : ∀ (i : ι) (q : cf31OriginalOpenOrbit b n) (h : j q ∈ V i),
      (f i ⟨j q,h⟩).val = cf31ARRTWOpenOrbitEllipsoid31 q) :
    ∃ κ : X → cf31ARRTWOpenEllipsoidClosure31 b n, Continuous κ ∧
      (∀ i (x : V i), κ x.val = f i x) ∧
      ∀ q, (κ (j q)).val = cf31ARRTWOpenOrbitEllipsoid31 q := by
  let I (x : X) := Classical.choose (cover x)
  let H (x : X) : x ∈ V (I x) := Classical.choose_spec (cover x)
  let κ (x : X) : cf31ARRTWOpenEllipsoidClosure31 b n := f (I x) ⟨x,H x⟩
  have hc (i : ι) (x : V i) : κ x.val = f i x :=
    cf31ARRTW_originalClosurePatches_overlap31 j hj (V (I x.val)) (V i)
      (hV (I x.val)) (hV i) (f (I x.val)) (f i) (hf (I x.val)) (hf i)
      (read (I x.val)) (read i) x.val (H x.val) x.property
  refine ⟨κ,?_,hc,?_⟩
  · have hs (x : X) : ∃ i, V i ∈ 𝓝 x := by
      obtain ⟨i,hi⟩ := cover x
      exact ⟨i,(hV i).mem_nhds hi⟩
    refine continuous_of_cover_nhds hs (fun i => continuousOn_iff_continuous_restrict.mpr ?_)
    have e : (V i).restrict κ = f i := funext (hc i)
    rw [e]
    exact hf i
  · intro q
    exact read (I (j q)) q (H (j q))

#print axioms cf31ARRTW_originalClosurePatches_overlap31
#print axioms cf31ARRTW_originalClosurePatches_glue31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
