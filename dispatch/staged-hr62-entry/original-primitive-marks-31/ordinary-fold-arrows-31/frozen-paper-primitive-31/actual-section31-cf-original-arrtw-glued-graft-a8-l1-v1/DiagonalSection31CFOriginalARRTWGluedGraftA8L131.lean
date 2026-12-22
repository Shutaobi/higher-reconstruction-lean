import HigherReconstruction.DiagonalSection31CFOriginalARRTWClosurePatchesGlue31
import HigherReconstruction.DiagonalSection31CFOriginalA8PointwiseC1CornerAtlasL131

/-! The A.8 phase on the same published corner atlas is the phase of
the actual original all-subset closure map, obtained by gluing its
local coordinate reads. The open AA and AG equations follow from
the original orbit, without assuming equality of phases or weights.
Each local C¹ lift is a chartwise output of the affine graft
construction. Signed integration and Stokes are separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
variable {b n : ℕ}

theorem cf31ARRTW_originalOpenOrbitEdgePhase31 (G : Graph b n) (e : Slot b n)
    (q : cf31OriginalOpenOrbit b n) :
    cf31ARRTWEdgePhase31 G e (cf31ARRTWOpenOrbitEllipsoid31 q) = cf31OrbitEdgePhase G e q := by
  refine Quotient.inductionOn q ?_
  intro U
  rw [cf31ARRTWOpenOrbitEllipsoid_mk31]
  exact cf31ARRTWEdgePhase_openChart31 G e U

theorem cf31ARRTW_originalA8L1_of_gluedGraftCharts31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X) (hj : DenseRange j)
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i))) (c : (i : ι) → V i ≃ₜ W i)
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i)) (hc : (⋃ i, V i) = Set.univ)
    (hint : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔
      z.val ∈ Set.range j)
    (hf : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      f i (c i ⟨j q,hq⟩).val.val =
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b) (m:=n)) q).val)
    (htrans : ∀ i y, y ∈ cf31A8CornerChartRange31 (C i) (W i) →
      y ∈ cf31A8CornerStrict (C i) → DifferentiableAt ℝ (f i) y)
    (κ : (i : ι) → V i → cf31ARRTWOpenEllipsoidClosure31 b n)
    (hκ : ∀ i, Continuous (κ i))
    (hread : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      (κ i ⟨j q,hq⟩).val = cf31ARRTWOpenOrbitEllipsoid31 q)
    (hgerm : ∀ i (x : V i) (e : Slot b n),
      ∃ (N : Set (Chart ℝ b n)) (Θ : Chart ℝ b n → ℝ × ℝ),
        IsOpen N ∧ (c i x).val.val ∈ N ∧ ContDiffOn ℝ 1 Θ N ∧
        (∀ z : V i, (c i z).val.val ∈ N →
          Θ (c i z).val.val = cf31ARRTWEdgePhase31 G e (κ i z).val)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  have cov (x : X) : ∃ i, x ∈ V i := by
    have hx : x ∈ ⋃ i, V i := by
      rw [hc]
      exact Set.mem_univ x
    exact Set.mem_iUnion.mp hx
  obtain ⟨K,_,hK,hKopen⟩ := cf31ARRTW_originalClosurePatches_glue31 j hj V hV cov κ hκ hread
  let θ (e : Slot b n) (x : X) : ℝ × ℝ := cf31ARRTWEdgePhase31 G e (K x).val
  have horb (e : Slot b n) (q : cf31OriginalOpenOrbit b n) :
      θ e (j q) = cf31OrbitEdgePhase G e q := by
    change cf31ARRTWEdgePhase31 G e (K (j q)).val = _
    rw [hKopen q]
    exact cf31ARRTW_originalOpenOrbitEdgePhase31 G e q
  have haa (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n) :
      θ e (j q) = cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q) :=
    (horb e q).trans (cf31ForgetAerialOrbit_phase G e i h q).symm
  have hag (e : Slot b n) (i : Fin n) (h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n) :
      θ e (j q) = cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q) :=
    (horb e q).trans (cf31ForgetGroundOrbit_phase G e i h q).symm
  refine cf31OriginalA8_nativeL1_of_pointwiseC1CornerAtlas31 G j θ haa hag
    V C W c f hV hW hc hint hf htrans ?_
  intro i x e
  obtain ⟨N,Θ,hN,hx,hΘ,hr⟩ := hgerm i x e
  refine ⟨N,Θ,hN,hx,hΘ,?_⟩
  intro z hz
  exact (hr z hz).trans (congrArg (fun a : cf31ARRTWOpenEllipsoidClosure31 b n =>
    cf31ARRTWEdgePhase31 G e a.val) (hK i z).symm)

#print axioms cf31ARRTW_originalOpenOrbitEdgePhase31
#print axioms cf31ARRTW_originalA8L1_of_gluedGraftCharts31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
