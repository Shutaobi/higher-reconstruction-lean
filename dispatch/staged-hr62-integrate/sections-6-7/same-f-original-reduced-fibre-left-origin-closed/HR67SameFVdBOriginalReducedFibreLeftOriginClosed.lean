import HigherReconstruction.HR67SameFVdBOriginalReducedFibreLeftOrigin
import HigherReconstruction.HR67SameFNativeMarkedP1LeftOriginClosed

/-! The actual origin transported to the exact glued reduced fibre
is a closed point on that curve. Its carrier is the one fixed by the
existing residue-point morphism, not an independently chosen point
or a different projective-line model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))

theorem nativeSameFVdBOriginalReducedFibreLeftOrigin_isClosed :
    IsClosed ({(nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a).base
      (IsLocalRing.closedPoint (NativeSameFClosedResidueRing R))} :
        Set (nativeSameFOriginalReducedClosedFibreGlued f)) := by
  let k := NativeSameFClosedResidueRing R
  letI : Field k := inferInstanceAs (Field (IsLocalRing.ResidueField R))
  let z : lineBase k := IsLocalRing.closedPoint k
  let e := nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a
  let o := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
  let y := o.base z
  let p := (nativeSameFMarkedP1LeftOriginMap k).base z
  letI : IsOpenImmersion e.hom := inferInstanceAs (IsOpenImmersion
    (nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a).hom)
  have he : e.hom.base y = p := by
    change e.hom.base (o.base z) = _
    rw [← Scheme.comp_base_apply]
    exact congrArg (fun m : lineBase k ⟶ markedP1 k => m.base z)
      (nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked f C j hC hj a)
  have hp : IsClosed ({p} : Set (markedP1 k)) := nativeSameFMarkedP1LeftOrigin_isClosed k
  have hpre : e.hom.base ⁻¹' ({p} : Set (markedP1 k)) = {y} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hv
      exact e.hom.isOpenEmbedding.injective (hv.trans he.symm)
    · rintro rfl
      exact he
  change IsClosed ({y} : Set (nativeSameFOriginalReducedClosedFibreGlued f))
  rw [← hpre]
  exact hp.preimage e.hom.base.continuous

#print axioms nativeSameFVdBOriginalReducedFibreLeftOrigin_isClosed
end HigherReconstruction.D5ActualAffine
end
