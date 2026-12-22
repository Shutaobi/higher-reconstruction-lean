import HigherReconstruction.HR67SameFFiniteCechBaseCutCover
import HigherReconstruction.HR67SameFFiniteCechCompositeAffinePreimage

/-! The actual affine intersections required by [Stacks 01XD] on each
affine base open of the original map. Full tuple indices may repeat:
their support is still nonempty. The affine pullback supplied for
f ∘ j_I is identified with the literal intersection in the restricted
original cover by a canonical scheme isomorphism over X. This gives
the geometric applicability, not a native derived cohomology object
or a vanishing assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechBaseCutSlotIso (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    ((U.ι ≫ f) ⁻¹ᵁ W).toScheme ≅ (nativeSameFFiniteCechBaseCutSlotOpen f W s).toScheme :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let Y := f ⁻¹ᵁ W
  X.restrictRestrictComm U Y ≪≫
    (Y : Scheme).isoOfEq (nativeSameFFiniteCechBaseCutSlotOpen_preimage f W s).symm

theorem nativeSameFFiniteCechBaseCutSlotIso_overX (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s
    (nativeSameFFiniteCechBaseCutSlotIso f W s).hom ≫
        (nativeSameFFiniteCechBaseCutSlotOpen f W s).ι ≫ (f ⁻¹ᵁ W).ι =
      ((U.ι ≫ f) ⁻¹ᵁ W).ι ≫ U.ι := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let Y := f ⁻¹ᵁ W
  have hcomm : (X.restrictRestrictComm U Y).hom ≫ ((Y.ι ⁻¹ᵁ U).ι ≫ Y.ι) =
      (U.ι ⁻¹ᵁ Y).ι ≫ U.ι := by
    unfold Scheme.restrictRestrictComm
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  simpa only [nativeSameFFiniteCechBaseCutSlotIso, Iso.trans_hom, Category.assoc,
    Scheme.isoOfEq_hom_ι_assoc] using hcomm

theorem nativeSameFFiniteCechBaseCutSlot_hasSpec (f : X ⟶ Spec R)
    (affinePair : ∀ U V : X.Opens,
      (∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U : Scheme))) →
      (∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (V : Scheme))) →
      ∃ C : CommRingCat.{u}, Nonempty (Spec C ≅ ((U ⊓ V : X.Opens) : Scheme)))
    (W : (Spec R).Opens) (hW : ∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (W : Scheme)))
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) (hs : s.Nonempty) :
    ∃ T : CommRingCat.{u}, Nonempty (Spec T ≅ (nativeSameFFiniteCechBaseCutSlotOpen f W s).toScheme) := by
  have hc : 1 ≤ s.card := Finset.card_pos.mpr hs
  let q : Intersection (nativeSameFFiniteAffineSize X) (s.card - 1) :=
    ⟨s, (Nat.sub_add_cancel hc).symm⟩
  obtain ⟨T, ⟨e⟩⟩ := nativeSameFFiniteCechStructureSlot_composite_affinePreimage f affinePair q W hW
  exact ⟨T, ⟨e ≪≫ nativeSameFFiniteCechBaseCutSlotIso f W s⟩⟩

theorem nativeSameFFiniteCechBaseCutCover_01XD_geometric (f : X ⟶ Spec R)
    (affinePair : ∀ U V : X.Opens,
      (∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U : Scheme))) →
      (∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (V : Scheme))) →
      ∃ C : CommRingCat.{u}, Nonempty (Spec C ≅ ((U ⊓ V : X.Opens) : Scheme)))
    (W : (Spec R).Opens) (hW : ∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (W : Scheme))) :
    (⨆ i, nativeSameFFiniteCechBaseCutCoverOpen f W i) = ⊤ ∧
    ∀ (n : ℕ) (t : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)),
      ∃ T : CommRingCat.{u}, Nonempty (Spec T ≅
        (nativeSameFFiniteCechBaseCutSlotOpen f W (Finset.univ.image t)).toScheme) := by
  refine ⟨nativeSameFFiniteCechBaseCutCoverOpen_iSup f W, ?_⟩
  intro n t
  have ht : (Finset.univ.image t).Nonempty := ⟨t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  exact nativeSameFFiniteCechBaseCutSlot_hasSpec f affinePair W hW (Finset.univ.image t) ht

#print axioms nativeSameFFiniteCechBaseCutSlotIso_overX
#print axioms nativeSameFFiniteCechBaseCutSlot_hasSpec
#print axioms nativeSameFFiniteCechBaseCutCover_01XD_geometric
end HigherReconstruction.D5ActualAffine
end
