import HigherReconstruction.HR67SameFFiniteCechLocalHOneTriple
import HigherReconstruction.HR67SameFFiniteStructureCechSheafEvalTupleIso

/-! Exactness in the first positive degree on every W contained in one
of the very same finite affine charts. This is for the actually chosen
sheaf products and sheaf differentials, not merely a new tuple model.
It does not assert any higher direct-image vanishing. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)

local instance localExactRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance localExactSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

theorem nativeSameFFiniteCechSheafLocalDegreeOneExact
    (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 1))
    (hx : ((nativeSameFFiniteStructureCechSheafDifferential X 1).val.app (op W)).hom x = 0) :
    ∃ y : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 0),
      ((nativeSameFFiniteStructureCechSheafDifferential X 0).val.app (op W)).hom y = x := by
  let D (n : ℕ) := ((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom
  let x' := nativeSameFFiniteCechSheafSectionCoordinates X W 1 x
  let y' := nativeSameFFiniteCechLocalHOne X W e he x'
  let J := nativeSameFFiniteCechSheafEvalTupleIso X W 0
  let K := nativeSameFFiniteCechSheafEvalTupleIso X W 1
  let y : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 0) := J.inv.hom y'
  have hcyc (t : Intersection (nativeSameFFiniteAffineSize X) 2) :
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 1 x' t = 0 := by
    calc
      _ = nativeSameFFiniteCechSheafSectionCoordinates X W 2 (D 1 x) t :=
        (nativeSameFFiniteCechSheafSectionCoordinates_delta X W 1 x t).symm
      _ = _ := by
        change ((nativeSameFFiniteStructureCechSheafProj X 2 t).val.app (op W)).hom (D 1 x) = _
        change D 1 x = 0 at hx
        rw [hx, map_zero]
  have hcoord : nativeSameFFiniteCechSheafSectionCoordinates X W 0 y = y' := by
    let T := (nativeSameFFiniteCechSheafTupleFan X W 0).pt
    have hj : J.hom.hom y = y' :=
      DFunLike.congr_fun (congrArg (fun m : T ⟶ T => m.hom) J.inv_hom_id) y'
    funext q
    exact (nativeSameFFiniteCechSheafEvalTupleIso_apply X W 0 y q).symm.trans (congrFun hj q)
  have hprim (q : Intersection (nativeSameFFiniteAffineSize X) 1) :
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 0 y' q = x' q := by
    by_cases hq : e ∈ q.val
    · exact nativeSameFFiniteCechLocalHOne_delta_pair_mem X W e he x' q hq
    · exact nativeSameFFiniteCechLocalHOne_delta_pair_notMem X W e he x' hcyc q hq
  have hres : K.hom.hom (D 0 y) = K.hom.hom x := by
    funext q
    calc
      _ = nativeSameFFiniteCechSheafSectionCoordinates X W 1 (D 0 y) q :=
        nativeSameFFiniteCechSheafEvalTupleIso_apply X W 1 (D 0 y) q
      _ = delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) 0
          (nativeSameFFiniteCechSheafSectionCoordinates X W 0 y) q :=
        nativeSameFFiniteCechSheafSectionCoordinates_delta X W 0 y q
      _ = x' q := by rw [hcoord]; exact hprim q
      _ = _ := (nativeSameFFiniteCechSheafEvalTupleIso_apply X W 1 x q).symm
  let S := (nativeSameFFiniteCechSheafEvalFan X W 1).pt
  have hround (z : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 1)) :
      K.inv.hom (K.hom.hom z) = z :=
    DFunLike.congr_fun (congrArg (fun m : S ⟶ S => m.hom) K.hom_inv_id) z
  refine ⟨y, (hround (D 0 y)).symm.trans ?_⟩
  exact (congrArg
    (fun z : Slots (NativeSameFFiniteCechSheafSlotSections X W) 1 => K.inv.hom z) hres).trans (hround x)

#print axioms nativeSameFFiniteCechSheafLocalDegreeOneExact
end HigherReconstruction.D5ActualAffine
end
