import HigherReconstruction.HR67SameFFiniteAffineCechCover
import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition

/-! Restrict the actual original Fin-indexed cover, not a reselected
affine cover, to the actual preimage of an open in the original base.
Finite intersections and further inclusions of base opens use the
literal inverse-open maps. No derived comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechBaseCutCoverOpen (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (i : Fin (nativeSameFFiniteAffineSize X)) : (f ⁻¹ᵁ W).toScheme.Opens :=
  (f ⁻¹ᵁ W).ι ⁻¹ᵁ (nativeSameFFiniteAffineOpen X i)

abbrev nativeSameFFiniteCechBaseCutSlotOpen (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : (f ⁻¹ᵁ W).toScheme.Opens :=
  nativeAtlasFiniteIntersection (nativeSameFFiniteCechBaseCutCoverOpen f W) s

theorem nativeSameFFiniteCechBaseCutCoverOpen_iSup (f : X ⟶ Spec R) (W : (Spec R).Opens) :
    (⨆ i, nativeSameFFiniteCechBaseCutCoverOpen f W i) = ⊤ :=
  (f ⁻¹ᵁ W).ι.preimage_iSup_eq_top (nativeSameFFiniteAffineOpen_iSup X)

theorem nativeSameFFiniteCechBaseCutSlotOpen_preimage (f : X ⟶ Spec R) (W : (Spec R).Opens)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    nativeSameFFiniteCechBaseCutSlotOpen f W s =
      (f ⁻¹ᵁ W).ι ⁻¹ᵁ (nativeSameFFiniteCechStructureSlotOpen X s) := by
  let Y := f ⁻¹ᵁ W
  let U := nativeSameFFiniteAffineOpen X
  change s.inf (fun i => Y.ι ⁻¹ᵁ U i) = Y.ι ⁻¹ᵁ (s.inf U)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, TopologicalSpace.Opens.map_top]
  | @insert i s hi ih =>
    calc
      _ = (Y.ι ⁻¹ᵁ U i) ⊓ s.inf (fun j => Y.ι ⁻¹ᵁ U j) := Finset.inf_insert
      _ = (Y.ι ⁻¹ᵁ U i) ⊓ (Y.ι ⁻¹ᵁ (s.inf U)) :=
        congrArg (fun O : Y.toScheme.Opens => (Y.ι ⁻¹ᵁ U i) ⊓ O) ih
      _ = Y.ι ⁻¹ᵁ (U i ⊓ s.inf U) := rfl
      _ = _ := congrArg (fun O : X.Opens => Y.ι ⁻¹ᵁ O) Finset.inf_insert.symm

theorem nativeSameFFiniteCechBaseCutSlotOpen_preimage_change (f : X ⟶ Spec R)
    {W W' : (Spec R).Opens} (h : W' ≤ W) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    let g := X.homOfLE (f.preimage_le_preimage_of_le h)
    g ⁻¹ᵁ (nativeSameFFiniteCechBaseCutSlotOpen f W s) =
      nativeSameFFiniteCechBaseCutSlotOpen f W' s := by
  let Y := f ⁻¹ᵁ W
  let Y' := f ⁻¹ᵁ W'
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let p : Y' ≤ Y := f.preimage_le_preimage_of_le h
  let g := X.homOfLE p
  change g ⁻¹ᵁ (nativeSameFFiniteCechBaseCutSlotOpen f W s) =
    nativeSameFFiniteCechBaseCutSlotOpen f W' s
  calc
    _ = g ⁻¹ᵁ (Y.ι ⁻¹ᵁ U) :=
      congrArg (fun O : Y.toScheme.Opens => g ⁻¹ᵁ O)
        (nativeSameFFiniteCechBaseCutSlotOpen_preimage f W s)
    _ = (g ≫ Y.ι) ⁻¹ᵁ U := (Scheme.preimage_comp g Y.ι U).symm
    _ = Y'.ι ⁻¹ᵁ U := congrArg (fun k : Y'.toScheme ⟶ X => k ⁻¹ᵁ U) (Scheme.homOfLE_ι X p)
    _ = _ := (nativeSameFFiniteCechBaseCutSlotOpen_preimage f W' s).symm

#print axioms nativeSameFFiniteCechBaseCutCoverOpen_iSup
#print axioms nativeSameFFiniteCechBaseCutSlotOpen_preimage
#print axioms nativeSameFFiniteCechBaseCutSlotOpen_preimage_change
end HigherReconstruction.D5ActualAffine
end
