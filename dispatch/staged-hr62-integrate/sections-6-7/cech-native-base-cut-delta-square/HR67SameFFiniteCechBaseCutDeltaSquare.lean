import HigherReconstruction.HR67SameFFiniteCechBaseCutSectionCoherence
import HigherReconstruction.D5GeoCechSquare

/-! The cut cover of the same inverse image has a strict incidence
diagram in its actual section rings. Use the real section ring on its
empty intersection as scalars, and the old signed double-omission
theorem on these very faces. No derived assertion is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev NativeSameFFiniteCechBaseCutSections (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : Type u :=
  Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W s)

local instance nativeSameFCechCutSlotModule (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (NativeSameFFiniteCechBaseCutSections f W ∅)
      (NativeSameFFiniteCechBaseCutSections f W s) :=
  Module.compHom _
    (nativeSameFFiniteCechBaseCutFaceSectionMap f W (Finset.empty_subset s)).hom

private def nativeSameFCechCutRestrictionLinear (f : X ⟶ Spec R)
    (W : (Spec R).Opens) {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    NativeSameFFiniteCechBaseCutSections f W s →ₗ[NativeSameFFiniteCechBaseCutSections f W ∅]
      NativeSameFFiniteCechBaseCutSections f W t := by
  let Y := (f ⁻¹ᵁ W).toScheme
  let C₀ := nativeSameFFiniteCechBaseCutSlotOpen f W ∅
  let D := nativeSameFFiniteCechBaseCutSlotOpen f W t
  let b := nativeSameFFiniteCechBaseCutFaceSectionMap f W (Finset.empty_subset s)
  let c := nativeSameFFiniteCechBaseCutFaceSectionMap f W (Finset.empty_subset t)
  let e := (nativeSameFFiniteCechBaseCutFaceSectionMap f W a).hom
  refine { toFun := e, map_add' := e.map_add, map_smul' := ?_ }
  intro r x
  have h : e (b.hom r) = c.hom r :=
    congrArg (fun z : Γ(Y, C₀) ⟶ Γ(Y, D) => z.hom r)
      (nativeSameFFiniteCechBaseCutFaceSectionMap_comp f W (Finset.empty_subset s) a)
  change e (b.hom r * x) = c.hom r * e x
  exact (e.map_mul _ _).trans (congrArg (fun y => y * e x) h)

def nativeSameFFiniteCechBaseCutStrictRestrictions (f : X ⟶ Spec R)
    (W : (Spec R).Opens) :
    StrictRestrictions (B := NativeSameFFiniteCechBaseCutSections f W ∅)
      (E := NativeSameFFiniteCechBaseCutSections f W) where
  restrict := fun {_ _} a => nativeSameFCechCutRestrictionLinear f W a
  trans := by
    intro s t v a b x
    let Y := (f ⁻¹ᵁ W).toScheme
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W s
    let D := nativeSameFFiniteCechBaseCutSlotOpen f W v
    exact congrArg (fun z : Γ(Y, C) ⟶ Γ(Y, D) => z.hom x)
      (nativeSameFFiniteCechBaseCutFaceSectionMap_comp f W a b)

def nativeSameFFiniteCechBaseCutDelta (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    Slots (NativeSameFFiniteCechBaseCutSections f W) n
      →ₗ[NativeSameFFiniteCechBaseCutSections f W ∅]
      Slots (NativeSameFFiniteCechBaseCutSections f W) (n + 1) :=
  delta (nativeSameFFiniteCechBaseCutStrictRestrictions f W).edges n

theorem nativeSameFFiniteCechBaseCutDelta_square (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) (x : Slots (NativeSameFFiniteCechBaseCutSections f W) n) :
    nativeSameFFiniteCechBaseCutDelta f W (n + 1) (nativeSameFFiniteCechBaseCutDelta f W n x) = 0 :=
  DFunLike.congr_fun ((nativeSameFFiniteCechBaseCutStrictRestrictions f W).delta_square n) x

#print axioms nativeSameFFiniteCechBaseCutStrictRestrictions
#print axioms nativeSameFFiniteCechBaseCutDelta_square
end HigherReconstruction.D5ActualAffine
end
