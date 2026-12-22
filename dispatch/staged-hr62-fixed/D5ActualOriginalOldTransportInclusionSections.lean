import D5ActualOriginalOldTransportQuotientSections

/-! For the same two original isomorphisms and the same old
open, transport section injectivity through the literal
reflected inclusion read. No exactness of global sections is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

local notation "e₀" => NativeD5NamedOldGraphInput.independentIso (nativeD5IndependentOldActualGraphInput K)
local notation "e₁" => nativeToIndependentOldRawIso K
local notation "F₀" =>
  (nativeActualBundleTransportAlongIso e₀) ⋙ (nativeActualBundleTransportAlongIso e₁)

theorem nativeD5OriginalOldTransport_inclusion_sectionInjective
    {U M : (independentOldRawScheme K).Modules} {P : (literalSixChartScheme K).Modules}
    (i : U ⟶ M) (w : (F₀).obj M ≅ P) (iNative : (F₀).obj U ⟶ P)
    (mapRead : (F₀).map i = iNative ≫ w.inv)
    (V : (literalSixChartScheme K).Opens)
    (inj : Function.Injective (fun z : chartSections V ((F₀).obj U) => iNative.val.app (op V) z)) :
    Function.Injective (fun z : chartSections (nativeD5OriginalOldOpenOfNative K V) U =>
      i.val.app (op (nativeD5OriginalOldOpenOfNative K V)) z) := by
  intro x y eq
  let x' : chartSections V ((F₀).obj U) := x
  let y' : chartSections V ((F₀).obj U) := y
  have h : ((F₀).map i).val.app (op V) x' = ((F₀).map i).val.app (op V) y' :=
    (nativeD5OriginalOldTransport_map_sections K i V x).trans
      (eq.trans (nativeD5OriginalOldTransport_map_sections K i V y).symm)
  have read (z : chartSections V ((F₀).obj U)) :
      ((F₀).map i).val.app (op V) z = w.inv.val.app (op V) (iNative.val.app (op V) z) :=
    congrArg (fun f : (F₀).obj U ⟶ (F₀).obj M => f.val.app (op V) z) mapRead
  have back (z : chartSections V P) :
      w.hom.val.app (op V) (w.inv.val.app (op V) z) = z :=
    congrArg (fun f : P ⟶ P => f.val.app (op V) z) w.inv_hom_id
  have hw : w.inv.val.app (op V) (iNative.val.app (op V) x') =
      w.inv.val.app (op V) (iNative.val.app (op V) y') :=
    (read x').symm.trans (h.trans (read y'))
  exact inj ((back (iNative.val.app (op V) x')).symm.trans
    ((congrArg (fun z : chartSections V ((F₀).obj M) => w.hom.val.app (op V) z) hw).trans
      (back (iNative.val.app (op V) y'))))

#print axioms nativeD5OriginalOldTransport_inclusion_sectionInjective
end HigherReconstruction.D5ActualAffine
end
