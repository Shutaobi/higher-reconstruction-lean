import HigherReconstruction.DiagonalSection31CFOriginalA8CornerLabelPatch31
import HigherReconstruction.DiagonalSection31CFOriginalA8CompactInteriorFiniteCover31

/-! Choose the finite family on the compact carrier, where each original
corner chart is shrunk at an actual center. The chosen label records
which unmodified original chart supplied its coordinates. A label can
recur at different centers; the phase table attached to it does not change. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_finiteCornerLabelCover31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (j : cf31OriginalOpenOrbit b n → X)
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i))) (c : (i : ι) → V i ≃ₜ W i)
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i)) (hc : (⋃ i, V i) = Set.univ)
    (hint : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔ z.val ∈ Set.range j)
    (hf : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      f i (c i ⟨j q, hq⟩).val.val =
        ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) q).val) :
    ∃ (m : ℕ) (k : Fin m → ι)
      (p : (i : Fin m) → CF31OriginalA8CornerLabelPatch j
        (V (k i)) (C (k i)) (W (k i)) (c (k i)) (f (k i))),
      (⋃ i, f (k i) '' (p i).domain) = actualRealChartDomain31 b n := by
  let σ := Σ i : ι, V i
  let p (a : σ) : CF31OriginalA8CornerLabelPatch j
      (V a.1) (C a.1) (W a.1) (c a.1) (f a.1) :=
    Classical.choose (cf31OriginalA8_shrinkCornerLabelPatch31 j (V a.1) (C a.1)
      (W a.1) (c a.1) (f a.1) a.2 (hV a.1) (hW a.1) (hint a.1) (hf a.1))
  have hcenter (a : σ) : a.2.val ∈ (p a).neighborhood :=
    Classical.choose_spec (cf31OriginalA8_shrinkCornerLabelPatch31 j (V a.1) (C a.1)
      (W a.1) (c a.1) (f a.1) a.2 (hV a.1) (hW a.1) (hint a.1) (hf a.1))
  have hcover : (⋃ a : σ, (p a).neighborhood) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    intro x _
    have hv : x ∈ ⋃ i, V i := by
      rw [hc]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    let a : σ := ⟨i, ⟨x, hi⟩⟩
    exact Set.mem_iUnion.2 ⟨a, hcenter a⟩
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  obtain ⟨m, k, _, hk⟩ := cf31OriginalA8_compactInteriorFiniteCover31
    (fun x => j (χ.symm x)) (fun a : σ => (p a).neighborhood) (fun a => (p a).domain)
    (fun a => f a.1) (fun a => (p a).neighborhood_open) hcover
    (fun a => (p a).incidence) (fun a => (p a).target)
  exact ⟨m, fun i => (k i).1, fun i => p (k i), hk⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_finiteCornerLabelCover31
