import D5ActualNamedOldClosureIndependentCartan
import D5ActualBundleTransportFaithful

/-! Section lifts for the ordinary quotient transport along the
two fixed original scheme isomorphisms. The old open is their
literal inverse image. The comparison of quotient arrows below
is the equation supplied by the actual inverse-quotient
construction, not a local or global splitting hypothesis. -/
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

def nativeD5OriginalOldOpenOfNative (V : (literalSixChartScheme K).Opens) :
    (independentOldRawScheme K).Opens :=
  (e₀).inv ⁻¹ᵁ ((e₁).inv ⁻¹ᵁ V)

theorem nativeD5OriginalOldTransport_map_sections
    {M N : (independentOldRawScheme K).Modules} (q : M ⟶ N)
    (V : (literalSixChartScheme K).Opens)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V) M) :
    ((F₀).map q).val.app (op V) x =
      q.val.app (op (nativeD5OriginalOldOpenOfNative K V)) x := by
  exact (nativeActualTransportMap_reads_section e₁
    ((nativeActualBundleTransportAlongIso e₀).map q) V x).trans
    (nativeActualTransportMap_reads_section e₀ q ((e₁).inv ⁻¹ᵁ V) x)

theorem nativeD5OriginalOldTransport_quotient_sectionSurjective
    {M U : (independentOldRawScheme K).Modules} {P : (literalSixChartScheme K).Modules}
    (q : M ⟶ U) (w : (F₀).obj M ≅ P) (qNative : P ⟶ (F₀).obj U)
    (read : (F₀).map q = w.hom ≫ qNative)
    (V : (literalSixChartScheme K).Opens)
    (surj : Function.Surjective (fun y : chartSections V P => qNative.val.app (op V) y)) :
    Function.Surjective (fun x : chartSections (nativeD5OriginalOldOpenOfNative K V) M =>
      q.val.app (op (nativeD5OriginalOldOpenOfNative K V)) x) := by
  intro z
  let z' : chartSections V ((F₀).obj U) := z
  obtain ⟨y, hy⟩ := surj z'
  let x : chartSections (nativeD5OriginalOldOpenOfNative K V) M := w.inv.val.app (op V) y
  have back : w.hom.val.app (op V) x = y :=
    congrArg (fun f : P ⟶ P => f.val.app (op V) y) w.inv_hom_id
  have hq : ((F₀).map q).val.app (op V) x =
      qNative.val.app (op V) (w.hom.val.app (op V) x) :=
    congrArg (fun f : (F₀).obj M ⟶ (F₀).obj U => f.val.app (op V) x) read
  refine ⟨x, (nativeD5OriginalOldTransport_map_sections K q V x).symm.trans (hq.trans ?_)⟩
  exact (congrArg (fun z₁ : chartSections V P => qNative.val.app (op V) z₁) back).trans hy

#print axioms nativeD5OriginalOldTransport_map_sections
#print axioms nativeD5OriginalOldTransport_quotient_sectionSurjective
end HigherReconstruction.D5ActualAffine
end
