import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition
import HigherReconstruction.HR67SameFNativeFiniteGammaAffineCover

/-! This is the finite-support assembly of the binary affine-intersection
input [Stacks 01KP] for the original cover. The only geometric premise
is the named separated-over-affine binary conclusion, expressed by
genuine Spec isomorphisms of opens of the same X. The empty index set
is excluded; a nonempty index set can still have empty intersection.

The two outputs are the affine-preimage test for the actual inclusion
j_I and the actual original-base coordinate for j_I ≫ f. No result
about right-derived direct image is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]

variable (affinePair : ∀ U V : X.Opens,
    (∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U : Scheme))) →
    (∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (V : Scheme))) →
    ∃ C : CommRingCat.{u}, Nonempty (Spec C ≅ ((U ⊓ V : X.Opens) : Scheme)))

include affinePair

theorem nativeSameFFiniteCechStructureSlot_hasSpec
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) (hs : s.Nonempty) :
    ∃ A : CommRingCat.{u}, Nonempty
      (Spec A ≅ (nativeSameFFiniteCechStructureSlotOpen X s : Scheme)) := by
  revert hs
  induction s using Finset.induction_on with
  | empty =>
    intro h
    exact (Finset.not_nonempty_empty h).elim
  | @insert i s hi ih =>
    intro _
    let U := nativeSameFFiniteAffineOpen X i
    let V := nativeSameFFiniteCechStructureSlotOpen X s
    have hU : ∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U : Scheme)) :=
      ⟨nativeSameFFiniteAffineRing X i, ⟨nativeSameFFiniteAffineRangeIso X i⟩⟩
    have hInf : nativeSameFFiniteCechStructureSlotOpen X (insert i s) = U ⊓ V := by
      change (insert i s).inf (nativeSameFFiniteAffineOpen X) =
        nativeSameFFiniteAffineOpen X i ⊓ s.inf (nativeSameFFiniteAffineOpen X)
      exact Finset.inf_insert
    by_cases ht : s.Nonempty
    · rw [hInf]
      exact affinePair U V hU (ih ht)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hV : V = ⊤ := by
        change s.inf (nativeSameFFiniteAffineOpen X) = ⊤
        rw [he, Finset.inf_empty]
      rw [hInf, hV, inf_top_eq]
      exact hU

theorem nativeSameFFiniteCechStructureSlot_inclusion_affinePreimage
    {n : ℕ} (s : Intersection (nativeSameFFiniteAffineSize X) n)
    (W : X.Opens)
    (hW : ∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (W : Scheme))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s.val
    ∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U.ι ⁻¹ᵁ W).toScheme) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s.val
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos n)
  obtain ⟨A, ⟨e⟩⟩ := affinePair U W
    (nativeSameFFiniteCechStructureSlot_hasSpec X affinePair s.val hs) hW
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = U ⊓ W := by
    calc
      _ = U.ι.opensRange ⊓ W := U.ι.image_preimage_eq_opensRange_inter W
      _ = _ := congrArg (fun V : X.Opens => V ⊓ W) (Scheme.Opens.opensRange_ι U)
  let p : (U.ι ⁻¹ᵁ W).toScheme ≅ ((U ⊓ W : X.Opens) : Scheme) :=
    U.ι.isoImage (U.ι ⁻¹ᵁ W) ≪≫ X.isoOfEq he
  exact ⟨A, ⟨e ≪≫ p.symm⟩⟩

theorem nativeSameFFiniteCechStructureSlot_composite_spec
    {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    {n : ℕ} (s : Intersection (nativeSameFFiniteAffineSize X) n) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s.val
    ∃ e : Spec (Γ(X, U)) ≅ (U : Scheme),
      (e.hom ≫ U.ι) ≫ f = Spec.map (nativeSameFOpenChartScalarCat f U) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s.val
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos n)
  obtain ⟨A, ⟨e⟩⟩ := nativeSameFFiniteCechStructureSlot_hasSpec X affinePair s.val hs
  let c : Γ(X, U) ≅ A := nativeSameFOpenChartSectionIso U e
  let E : Spec (Γ(X, U)) ≅ Spec A :=
    { hom := Spec.map c.inv
      inv := Spec.map c.hom
      hom_inv_id := by rw [← Spec.map_comp, c.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, c.inv_hom_id, Spec.map_id] }
  refine ⟨E ≪≫ e, ?_⟩
  calc
    _ = nativeSameFOpenSpecGammaIncl U e ≫ f := by
      change ((Spec.map c.inv ≫ e.hom) ≫ U.ι) ≫ f =
        (Spec.map c.inv ≫ (e.hom ≫ U.ι)) ≫ f
      simp only [Category.assoc]
    _ = _ := nativeSameFOpenSpecGammaIncl_toBase f U e

#print axioms nativeSameFFiniteCechStructureSlot_hasSpec
#print axioms nativeSameFFiniteCechStructureSlot_inclusion_affinePreimage
#print axioms nativeSameFFiniteCechStructureSlot_composite_spec
end HigherReconstruction.D5ActualAffine
end
