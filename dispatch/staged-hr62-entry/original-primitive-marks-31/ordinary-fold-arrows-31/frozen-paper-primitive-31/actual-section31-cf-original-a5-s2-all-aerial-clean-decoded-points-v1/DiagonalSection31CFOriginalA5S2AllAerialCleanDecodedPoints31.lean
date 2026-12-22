import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialCleanDecodedArc31

/-! Literal original inner doubled point reads for the frozen
decoded arc. The two copies of the aerial source both use the
same old inner index. The common target is relabelled only along
the true inside finite-label map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ)

include h hAll in
theorem cf31A5AllAerialOriginalInnerDirectSource_read31 (e : ↥G.arcs)
    (S : CF31ARRTWRetainedSubset31 b m) (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (i : ↥S.val) (hi : i.val = .inl e.val.1) (x : CF31A5InnerAmbient31 F) :
    cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS x i =
      aerial x (cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e).1 := by
  let k : ↥S.val := ⟨.inl e.val.1,hi ▸ i.property⟩
  have ek : i = k := Subtype.ext hi
  rw [ek]
  rfl

include h hAll in
theorem cf31A5AllAerialOriginalInnerReflectedSource_read31 (e : ↥G.arcs)
    (S : CF31ARRTWRetainedSubset31 b m) (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (i : ↥S.val) (hi : i.val = .inr (.inl e.val.1)) (x : CF31A5InnerAmbient31 F) :
    cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS x i =
      bar (aerial x (cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e).1) := by
  let k : ↥S.val := ⟨.inr (.inl e.val.1),hi ▸ i.property⟩
  have ek : i = k := Subtype.ext hi
  rw [ek]
  rfl

private theorem cf31A5AllAerialOriginalInnerTarget_castRead31
    (v : Vertex b m) (hv : inside F.aerials F.grounds v)
    (S : CF31ARRTWRetainedSubset31 b m) (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (j : ↥S.val) (hj : j.val = Sum.elim Sum.inl (fun i => .inr (.inr i)) v)
    (x : CF31A5InnerAmbient31 F) :
    cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS x j =
      point x (Sum.map (Fin.cast (Nat.sub_add_cancel ha).symm) id
        (cfInsideTarget31 F (cfActualRealFaceLabels31 F) v hv)) := by
  rcases v with i | i
  · change j.val = .inl i at hj
    let k : ↥S.val := ⟨.inl i,hj ▸ j.property⟩
    have ek : j = k := Subtype.ext hj
    rw [ek]
    rfl
  · change j.val = .inr (.inr i) at hj
    let k : ↥S.val := ⟨.inr (.inr i),hj ▸ j.property⟩
    have ek : j = k := Subtype.ext hj
    rw [ek]
    rfl

include h hAll in
theorem cf31A5AllAerialOriginalInnerTargetLabel_read31 (e : ↥G.arcs)
    (S : CF31ARRTWRetainedSubset31 b m) (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)
    (j : ↥S.val) (hj : j.val = cf31A5CodimTargetLabel31 e) (x : CF31A5InnerAmbient31 F) :
    cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS x j =
      point x (cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e).2 := by
  let r : ↥F.inner := ⟨e.val,cf31A5AllAerialOriginalInnerArc_mem31 F h hAll e⟩
  have ht : inside F.aerials F.grounds e.val.2 := (Finset.mem_filter.mp r.property).2.2
  apply cf31A5AllAerialOriginalInnerTarget_castRead31 F ha hAll e.val.2 ht S hS j
  exact hj.trans (by
    unfold cf31A5CodimTargetLabel31
    cases e.val.2 <;> rfl)

#print axioms cf31A5AllAerialOriginalInnerDirectSource_read31
#print axioms cf31A5AllAerialOriginalInnerReflectedSource_read31
#print axioms cf31A5AllAerialOriginalInnerTargetLabel_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
