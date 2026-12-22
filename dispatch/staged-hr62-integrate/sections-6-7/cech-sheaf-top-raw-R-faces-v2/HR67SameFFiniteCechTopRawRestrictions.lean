import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopLinearEquiv
import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation

/-! The existing evaluated Čech tuple faces, restricted to the
original base R. These are actual applications of the original
direct-image face maps on the top open; the signed differential
reads the same evaluated differential with unchanged coordinates.
No identification with sections of the total product is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} (f : X ⟶ Spec R)

def nativeSameFFiniteCechTopRawRestriction
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    NativeSameFFiniteCechStructureSlotTopSections X s →ₗ[R]
      NativeSameFFiniteCechStructureSlotTopSections X t := by
  letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  let p : NativeSameFFiniteCechStructureSlotTopSections X s →ₗ[chartRing (⊤ : X.Opens)]
      NativeSameFFiniteCechStructureSlotTopSections X t :=
    ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op (⊤ : X.Opens))).hom
  refine { toFun := p, map_add' := p.map_add, map_smul' := ?_ }
  intro r x
  change p (nativeActualContractionGammaHom f r • x) =
    nativeActualContractionGammaHom f r • p x
  exact p.map_smul _ _

def nativeSameFFiniteCechTopRawRestrictions :
    letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    NonemptyStrictRestrictions (B := R) (E := NativeSameFFiniteCechStructureSlotTopSections X) := by
  letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  refine
    { restrict := fun {s t} _ a =>
        nativeSameFFiniteCechTopRawRestriction f (s := s) (t := t) a
      trans := ?_ }
  intro s t v _ _ a b x
  let p := nativeSameFFiniteCechStructureSlotRestriction X a
  let q := nativeSameFFiniteCechStructureSlotRestriction X b
  let r := nativeSameFFiniteCechStructureSlotRestriction X (a.trans b)
  have h : p ≫ q = r := nativeSameFFiniteCechStructureSlotRestriction_comp X a b
  change (q.val.app (op (⊤ : X.Opens))).hom ((p.val.app (op (⊤ : X.Opens))).hom x) =
    (r.val.app (op (⊤ : X.Opens))).hom x
  exact DFunLike.congr_fun
    (congrArg (fun m : nativeSameFFiniteCechStructureSlot X s ⟶
      nativeSameFFiniteCechStructureSlot X v => (m.val.app (op (⊤ : X.Opens))).hom) h) x

local instance nativeSameFFiniteCechTopRawChartRing : CommRing (chartRing (⊤ : X.Opens)) :=
  CommRingCat.commRing (X.presheaf.obj (op (⊤ : X.Opens)))

local instance nativeSameFFiniteCechTopRawChartModule
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Module (chartRing (⊤ : X.Opens)) (NativeSameFFiniteCechStructureSlotTopSections X s) :=
  ((nativeSameFFiniteCechStructureSlot X s).val.obj (op (⊤ : X.Opens))).isModule

theorem nativeSameFFiniteCechTopRawRestrictions_delta
    (n : ℕ) (x : Slots (NativeSameFFiniteCechStructureSlotTopSections X) n) :
    letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    delta (B := R) (nativeSameFFiniteCechTopRawRestrictions f).asStrict.edges n x =
      delta (B := chartRing (⊤ : X.Opens))
        (nativeSameFFiniteCechSheafSectionRestrictions X ⊤) n x := by
  letI : ∀ v, Module R (NativeSameFFiniteCechStructureSlotTopSections X v) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  let D := nativeSameFFiniteCechTopRawRestrictions f
  funext q
  rw [delta_apply, delta_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : NativeSameFFiniteCechStructureSlotTopSections X q.val =>
    sign q.val i.val • z) (D.original_delta_only_nonempty n x q i)

#print axioms nativeSameFFiniteCechTopRawRestriction
#print axioms nativeSameFFiniteCechTopRawRestrictions
#print axioms nativeSameFFiniteCechTopRawRestrictions_delta
end HigherReconstruction.D5ActualAffine
end
