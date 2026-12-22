import HigherReconstruction.HR67SameFFiniteCechLocalPositivePrimitiveNotMem
import HigherReconstruction.HR67SameFFiniteStructureCechSheafEvalTupleIso

/-! Exactness at every positive degree on the original site basis:
on W contained in one of the same original cover charts, transport
the actual insertion primitive through the original evaluated product
isomorphism. The source and both arrows are the original sheaf
Čech row. No right-derived vanishing is inferred. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens) (n : ℕ)

local instance localPositiveExactRing : CommRing (chartRing W) :=
  CommRingCat.commRing (X.presheaf.obj (op W))

local instance localPositiveExactSlotModule (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule

theorem nativeSameFFiniteCechSheafLocalPositiveExact
    (e : Fin (nativeSameFFiniteAffineSize X)) (he : W ≤ nativeSameFFiniteAffineOpen X e)
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X (n + 1)))
    (hx : ((nativeSameFFiniteStructureCechSheafDifferential X (n + 1)).val.app (op W)).hom x = 0) :
    ∃ y : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n),
      ((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom y = x := by
  let D (j : ℕ) := ((nativeSameFFiniteStructureCechSheafDifferential X j).val.app (op W)).hom
  let x' := nativeSameFFiniteCechSheafSectionCoordinates X W (n + 1) x
  let y' := nativeSameFFiniteCechLocalPositive X W n e he x'
  let J := nativeSameFFiniteCechSheafEvalTupleIso X W n
  let K := nativeSameFFiniteCechSheafEvalTupleIso X W (n + 1)
  let y : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n) := J.inv.hom y'
  have hcyc (t : Intersection (nativeSameFFiniteAffineSize X) ((n + 1) + 1)) :
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) (n + 1) x' t = 0 := by
    calc
      _ = nativeSameFFiniteCechSheafSectionCoordinates X W ((n + 1) + 1) (D (n + 1) x) t :=
        (nativeSameFFiniteCechSheafSectionCoordinates_delta X W (n + 1) x t).symm
      _ = _ := by
        change ((nativeSameFFiniteStructureCechSheafProj X ((n + 1) + 1) t).val.app (op W)).hom (D (n + 1) x) = _
        change D (n + 1) x = 0 at hx
        rw [hx, map_zero]
  have hcoord : nativeSameFFiniteCechSheafSectionCoordinates X W n y = y' := by
    let T := (nativeSameFFiniteCechSheafTupleFan X W n).pt
    have hj : J.hom.hom y = y' :=
      DFunLike.congr_fun (congrArg (fun m : T ⟶ T => m.hom) J.inv_hom_id) y'
    funext q
    exact (nativeSameFFiniteCechSheafEvalTupleIso_apply X W n y q).symm.trans (congrFun hj q)
  have hprim (q : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
      delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n y' q = x' q := by
    by_cases hq : e ∈ q.val
    · exact nativeSameFFiniteCechLocalPositive_delta_mem X W n e he x' q hq
    · exact nativeSameFFiniteCechLocalPositive_delta_notMem X W n e he x' hcyc q hq
  have hres : K.hom.hom (D n y) = K.hom.hom x := by
    funext q
    calc
      _ = nativeSameFFiniteCechSheafSectionCoordinates X W (n + 1) (D n y) q :=
        nativeSameFFiniteCechSheafEvalTupleIso_apply X W (n + 1) (D n y) q
      _ = delta (B := chartRing W) (nativeSameFFiniteCechSheafSectionRestrictions X W) n
          (nativeSameFFiniteCechSheafSectionCoordinates X W n y) q :=
        nativeSameFFiniteCechSheafSectionCoordinates_delta X W n y q
      _ = x' q := by rw [hcoord]; exact hprim q
      _ = _ := (nativeSameFFiniteCechSheafEvalTupleIso_apply X W (n + 1) x q).symm
  let S := (nativeSameFFiniteCechSheafEvalFan X W (n + 1)).pt
  have hround (z : chartSections W (nativeSameFFiniteStructureCechSheafCochains X (n + 1))) :
      K.inv.hom (K.hom.hom z) = z :=
    DFunLike.congr_fun (congrArg (fun m : S ⟶ S => m.hom) K.hom_inv_id) z
  refine ⟨y, (hround (D n y)).symm.trans ?_⟩
  exact (congrArg
    (fun z : Slots (NativeSameFFiniteCechSheafSlotSections X W) (n + 1) => K.inv.hom z) hres).trans (hround x)

#print axioms nativeSameFFiniteCechSheafLocalPositiveExact
end HigherReconstruction.D5ActualAffine
end
