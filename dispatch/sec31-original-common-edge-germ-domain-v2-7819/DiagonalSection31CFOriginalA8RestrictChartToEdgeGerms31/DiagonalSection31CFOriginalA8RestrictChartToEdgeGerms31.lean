import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.Topology.Constructions

/-! A simultaneous ambient germ neighborhood for the finitely many
original ordered edges. Its restriction is a homeomorphism in the
same given corner chart, with unchanged coordinates and actual inverse.
No global triangulation or partition of unity is involved. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_restrictGivenChartToEdgeGerms31
    {X : Type*} [TopologicalSpace X]
    (V : Set X) (C : Finset (Slot b n)) (W : Set (cf31A8CornerSector C))
    (c : V ≃ₜ W) (x : V) (hV : IsOpen V) (hW : IsOpen W)
    (N : Slot b n → Set (Chart ℝ b n)) (hN : ∀ e, IsOpen (N e))
    (hxN : ∀ e, (c x).val.val ∈ N e) :
    ∃ (V' : Set X) (W' : Set (cf31A8CornerSector C)) (c' : V' ≃ₜ W'),
      IsOpen V' ∧ IsOpen W' ∧ x.val ∈ V' ∧
      (∃ hVV : V' ⊆ V, (∀ z : V', (c' z).val = (c ⟨z.val, hVV z.property⟩).val)) ∧
      W' = W ∩ ((Subtype.val : cf31A8CornerSector C → Chart ℝ b n) ⁻¹' ⋂ e, N e) ∧
      (∀ e, (Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' W' ⊆ N e) := by
  let S : Set (Chart ℝ b n) := cf31A8CornerSector C
  let p : S → Chart ℝ b n := Subtype.val
  let O : Set (Chart ℝ b n) := ⋂ e, N e
  let W' : Set S := W ∩ (p ⁻¹' O)
  let T : Set V := {z | (c z).val.val ∈ O}
  let V' : Set X := (Subtype.val : V → X) '' T
  have hO : IsOpen O := isOpen_iInter_of_finite hN
  have hW' : IsOpen W' := hW.inter (hO.preimage continuous_subtype_val)
  have hT : IsOpen T :=
    hO.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp c.continuous))
  have hV' : IsOpen V' := hT.trans hV
  have hVV : V' ⊆ V := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let a : V' → V := fun z => ⟨z.val, hVV z.property⟩
  have ha (z : V') : (c (a z)).val.val ∈ O := by
    obtain ⟨v, h, e⟩ := z.property
    have he : v = a z := Subtype.ext e
    exact he ▸ h
  let b' : W' → W := fun w => ⟨w.val, w.property.1⟩
  let g : V' → W' := fun z => ⟨(c (a z)).val, (c (a z)).property, ha z⟩
  let inv : W' → V' := fun w =>
    ⟨(c.symm (b' w)).val, ⟨c.symm (b' w), by
      have he : (c (c.symm (b' w))).val.val = w.val.val :=
        congrArg (fun v : W => v.val.val) (c.apply_symm_apply (b' w))
      change (c (c.symm (b' w))).val.val ∈ O
      rw [he]
      exact w.property.2, rfl⟩⟩
  have hleft (z : V') : inv (g z) = z := by
    have e : b' (g z) = c (a z) := Subtype.ext rfl
    apply Subtype.ext
    change (c.symm (b' (g z))).val = z.val
    rw [e, c.symm_apply_apply]
  have hright (w : W') : g (inv w) = w := by
    have e : a (inv w) = c.symm (b' w) := Subtype.ext rfl
    apply Subtype.ext
    change (c (a (inv w))).val = w.val
    rw [e, c.apply_symm_apply]
  have hca : Continuous a := continuous_subtype_val.subtype_mk _
  have hcb : Continuous b' := continuous_subtype_val.subtype_mk _
  have hcg : Continuous g :=
    (continuous_subtype_val.comp (c.continuous.comp hca)).subtype_mk _
  have hci : Continuous inv :=
    (continuous_subtype_val.comp (c.symm.continuous.comp hcb)).subtype_mk _
  let c' : V' ≃ₜ W' :=
    ⟨⟨g, inv, hleft, hright⟩, hcg, hci⟩
  have hx : x.val ∈ V' := ⟨x, Set.mem_iInter.2 hxN, rfl⟩
  refine ⟨V', W', c', hV', hW', hx, ⟨hVV, fun _ => rfl⟩, rfl, ?_⟩
  intro e y hy
  obtain ⟨w, hw, eq⟩ := hy
  have hmem : w.val ∈ O := hw.2
  have he : w.val ∈ N e := Set.mem_iInter.1 hmem e
  exact eq ▸ he

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_restrictGivenChartToEdgeGerms31
