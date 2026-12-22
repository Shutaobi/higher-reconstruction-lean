import Mathlib.AlgebraicGeometry.Gluing

/-! A morphism into an affine scheme is detected by global sections.
This is the uniqueness half for the two literal affine base changes,
using pinned basic opens and not a new adjunction import. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

private theorem affineTarget_preimages (f g : X ⟶ Spec R) (h : f.appTop = g.appTop) (r : R) :
    f ⁻¹ᵁ (PrimeSpectrum.basicOpen r) = g ⁻¹ᵁ (PrimeSpectrum.basicOpen r) := by
  rw [← basicOpen_eq_of_affine r, Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top, h]

private theorem affineTarget_base (f g : X ⟶ Spec R) (h : f.appTop = g.appTop) :
    f.base = g.base := by
  ext1 x
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro r
  have hm : f.base x ∈ PrimeSpectrum.basicOpen r ↔ g.base x ∈ PrimeSpectrum.basicOpen r := by
    change x ∈ f ⁻¹ᵁ (PrimeSpectrum.basicOpen r) ↔ x ∈ g ⁻¹ᵁ (PrimeSpectrum.basicOpen r)
    rw [affineTarget_preimages f g h r]
  change (r ∉ (f.base x).asIdeal) ↔ (r ∉ (g.base x).asIdeal) at hm
  simpa only [not_not] using not_congr hm

private theorem affineTarget_basic_read (f : X ⟶ Spec R) (U : (Spec R).Opens) :
    StructureSheaf.toOpen R U ≫ f.app U =
      (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫
        X.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U))).op := by
  rw [Scheme.toOpen_eq R U, Category.assoc]
  exact congrArg (fun m => (Scheme.ΓSpecIso R).inv ≫ m)
    (f.naturality (homOfLE (le_top (a := U))).op)

theorem affineTarget_appTop_ext (f g : X ⟶ Spec R) (h : f.appTop = g.appTop) : f = g := by
  have hb := affineTarget_base f g h
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  refine Spec.basicOpen_hom_ext hb ?_
  intro r
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have he : op (f ⁻¹ᵁ U) = op (g ⁻¹ᵁ U) :=
    congrArg (fun k : X.carrier ⟶ (Spec R).carrier => op ((Opens.map k).obj U)) hb
  let k : op (f ⁻¹ᵁ U) ⟶ op (g ⁻¹ᵁ U) := eqToHom he
  let i : op (⊤ : X.Opens) ⟶ op (f ⁻¹ᵁ U) := (homOfLE le_top).op
  let j : op (⊤ : X.Opens) ⟶ op (g ⁻¹ᵁ U) := (homOfLE le_top).op
  have hk : X.presheaf.map i ≫ X.presheaf.map k = X.presheaf.map j :=
    (X.presheaf.map_comp i k).symm.trans
      (congrArg (fun v : op (⊤ : X.Opens) ⟶ op (g ⁻¹ᵁ U) => X.presheaf.map v) (Subsingleton.elim _ _))
  change (StructureSheaf.toOpen R U ≫ f.app U) ≫ X.presheaf.map k = StructureSheaf.toOpen R U ≫ g.app U
  rw [affineTarget_basic_read f U, affineTarget_basic_read g U, h]
  change ((Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ X.presheaf.map i) ≫ X.presheaf.map k =
    (Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ X.presheaf.map j
  simp only [Category.assoc, hk]

theorem affineTarget_coordinate_ext (f g : X ⟶ Spec R)
    (h : (Scheme.ΓSpecIso R).inv ≫ f.appTop = (Scheme.ΓSpecIso R).inv ≫ g.appTop) : f = g :=
  affineTarget_appTop_ext f g ((cancel_epi (Scheme.ΓSpecIso R).inv).mp h)

#print axioms affineTarget_appTop_ext
#print axioms affineTarget_coordinate_ext

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
