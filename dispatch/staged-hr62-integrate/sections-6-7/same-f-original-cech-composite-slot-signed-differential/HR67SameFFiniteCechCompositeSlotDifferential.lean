import HigherReconstruction.HR67SameFFiniteCechPushedToCompositeSlotProduct

/-! The original signed Čech differential, pushed along the same f,
commutes with the original product comparison. On each row the
differential in the product of composite slots is the literal signed
sum of the actual base-slot restrictions. No degreewise inverse or
derived comparison is used here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem originalCechCompositeFaceSubset {m n : ℕ}
    (q : Intersection m (n + 1)) (i : Face q.val) : (face q i).val ⊆ q.val := by
  change q.val.erase i.val ⊆ q.val
  exact Finset.erase_subset i.val q.val

def nativeSameFFiniteCechCompositeSlotDifferential (f : X ⟶ Spec R) (n : ℕ) :
    (∏ᶜ (nativeSameFFiniteCechCompositeSlotFamily f n)) ⟶
      (∏ᶜ (nativeSameFFiniteCechCompositeSlotFamily f (n + 1))) :=
  Pi.lift (f := nativeSameFFiniteCechCompositeSlotFamily f (n + 1))
    (fun q => ∑ i : Face q.val, sign q.val i.val •
      (Pi.π (nativeSameFFiniteCechCompositeSlotFamily f n) (face q i) ≫
        nativeSameFFiniteCechStructureBaseSlotRestriction f
          (originalCechCompositeFaceSubset (n := n) q i)))

theorem nativeSameFFiniteCechCompositeSlotDifferential_proj (f : X ⟶ Spec R)
    (n : ℕ) (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    nativeSameFFiniteCechCompositeSlotDifferential f n ≫
        Pi.π (nativeSameFFiniteCechCompositeSlotFamily f (n + 1)) q =
      ∑ i : Face q.val, sign q.val i.val •
        (Pi.π (nativeSameFFiniteCechCompositeSlotFamily f n) (face q i) ≫
          nativeSameFFiniteCechStructureBaseSlotRestriction f
            (originalCechCompositeFaceSubset (n := n) q i)) :=
  Pi.lift_π _ q

theorem nativeSameFFiniteCechPushedCompositeSlotDifferential_proj (f : X ⟶ Spec R)
    (n : ℕ) (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    (nativeSameFActualModuleDirectImageFunctor f).map
        (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
      (nativeSameFFiniteCechPushedToCompositeSlotProduct f (n + 1) ≫
        Pi.π (nativeSameFFiniteCechCompositeSlotFamily f (n + 1)) q) =
      ∑ i : Face q.val, sign q.val i.val •
        ((nativeSameFFiniteCechPushedToCompositeSlotProduct f n ≫
          Pi.π (nativeSameFFiniteCechCompositeSlotFamily f n) (face q i)) ≫
            nativeSameFFiniteCechStructureBaseSlotRestriction f
              (originalCechCompositeFaceSubset (n := n) q i)) := by
  let F : X.Modules ⥤ (Spec R).Modules := nativeSameFActualModuleDirectImageFunctor f
  let u (i : Face q.val) : nativeSameFFiniteStructureCechSheafCochains X n ⟶
      nativeSameFFiniteStructureCechSheafFamily X (n + 1) q :=
    nativeSameFFiniteStructureCechSheafProj X n (face q i) ≫
      nativeSameFFiniteCechStructureSlotRestriction X
        (originalCechCompositeFaceSubset (n := n) q i)
  let h := (nativeSameFFiniteCechStructureBaseSlotIso f q.val).hom
  have hd : nativeSameFFiniteStructureCechSheafDifferential X n ≫
      nativeSameFFiniteStructureCechSheafProj X (n + 1) q =
        ∑ i : Face q.val, sign q.val i.val • u i :=
    nativeSameFFiniteStructureCechSheafDifferential_proj X n q
  rw [nativeSameFFiniteCechPushedToCompositeSlotProduct_proj f (n + 1) q]
  change F.map (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
    (F.map (nativeSameFFiniteStructureCechSheafProj X (n + 1) q) ≫ h) = _
  rw [← Category.assoc, ← F.map_comp, hd, F.map_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  let a : (face q i).val ⊆ q.val := originalCechCompositeFaceSubset (n := n) q i
  let p := nativeSameFFiniteStructureCechSheafProj X n (face q i)
  let j := (nativeSameFFiniteCechStructureBaseSlotIso f (face q i).val).hom
  let v := nativeSameFFiniteCechStructureBaseSlotRestriction f a
  change F.map (sign q.val i.val • (p ≫ nativeSameFFiniteCechStructureSlotRestriction X a)) ≫ h = _
  rw [F.map_zsmul, Preadditive.zsmul_comp, F.map_comp, Category.assoc]
  have hface : F.map (nativeSameFFiniteCechStructureSlotRestriction X a) ≫ h = j ≫ v :=
    nativeSameFFiniteCechStructureBaseSlotRestriction_comm f a
  rw [hface, ← Category.assoc (F.map p) j v]
  have hp : nativeSameFFiniteCechPushedToCompositeSlotProduct f n ≫
      Pi.π (nativeSameFFiniteCechCompositeSlotFamily f n) (face q i) = F.map p ≫ j :=
    nativeSameFFiniteCechPushedToCompositeSlotProduct_proj f n (face q i)
  rw [← hp]

theorem nativeSameFFiniteCechPushedCompositeSlotDifferential_comm (f : X ⟶ Spec R) (n : ℕ) :
    (nativeSameFActualModuleDirectImageFunctor f).map
        (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
      nativeSameFFiniteCechPushedToCompositeSlotProduct f (n + 1) =
    nativeSameFFiniteCechPushedToCompositeSlotProduct f n ≫
      nativeSameFFiniteCechCompositeSlotDifferential f n := by
  apply Pi.hom_ext
  intro q
  simp only [Category.assoc, nativeSameFFiniteCechPushedCompositeSlotDifferential_proj,
    nativeSameFFiniteCechCompositeSlotDifferential_proj, Preadditive.comp_sum,
    Preadditive.comp_zsmul]

#print axioms nativeSameFFiniteCechCompositeSlotDifferential_proj
#print axioms nativeSameFFiniteCechPushedCompositeSlotDifferential_proj
#print axioms nativeSameFFiniteCechPushedCompositeSlotDifferential_comm
end HigherReconstruction.D5ActualAffine
end
