import D5ActualOriginalOldSameUExtReflectedSectionRead

/-! Restriction of the fixed old reflected middle read. Both
old-to-native transports are the actual direct images along
the two original inverses, and the comparison is the very
counit used to define the reflected SES. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldOpenOfNative_mono_forSectionRead :
    Monotone (nativeD5OriginalOldOpenOfNative K) := by
  intro V W h x hx
  exact h hx

theorem nativeD5OriginalOldSameU_transport_restriction_read
    (M : (independentOldRawScheme K).Modules) {V W : (literalSixChartScheme K).Opens}
    (h : W ≤ V) (x : chartSections (nativeD5OriginalOldOpenOfNative K V) M) :
    let e := nativeD5OriginalOldSameUBundleEquivalence K
    let h' := nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h
    (e.functor.obj M).val.map (homOfLE h).op x = M.val.map (homOfLE h').op x := by
  let e₀ := NativeD5NamedOldGraphInput.independentIso (nativeD5IndependentOldActualGraphInput K)
  let e₁ := nativeToIndependentOldRawIso K
  let P₀ := (TopologicalSpace.Opens.map e₀.inv.base).op
  let P₁ := (TopologicalSpace.Opens.map e₁.inv.base).op
  let d : op V ⟶ op W := (homOfLE h).op
  let d' : op (nativeD5OriginalOldOpenOfNative K V) ⟶ op (nativeD5OriginalOldOpenOfNative K W) :=
    (homOfLE (nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h)).op
  change M.val.presheaf.map (P₀.map (P₁.map d)) x = M.val.presheaf.map d' x
  exact congrArg
    (fun k : op (nativeD5OriginalOldOpenOfNative K V) ⟶ op (nativeD5OriginalOldOpenOfNative K W) =>
      M.val.presheaf.map k x)
    (Subsingleton.elim (P₀.map (P₁.map d)) d')

theorem nativeD5OriginalOldSameUExtReflectedSectionRead_restrict
    (U : (independentOldRawScheme K).Modules)
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U)) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K
      (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U) 1 c = 0)
    {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).middle) :
    let T := NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
    let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T c closed
    let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let h' := nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h
    nativeD5OriginalOldSameUExtReflectedSectionRead K U c closed W
        (R.middle.val.map (homOfLE h').op x) =
      S.middle.val.map (homOfLE h).op (nativeD5OriginalOldSameUExtReflectedSectionRead K U c closed V x) := by
  let T := NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T c closed
  let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let ψ : e.functor.obj R.middle ≅ S.middle := e.counitIso.app S.middle
  let d : op V ⟶ op W := (homOfLE h).op
  let d' : op (nativeD5OriginalOldOpenOfNative K V) ⟶ op (nativeD5OriginalOldOpenOfNative K W) :=
    (homOfLE (nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h)).op
  have hr : (e.functor.obj R.middle).val.map d x = R.middle.val.map d' x :=
    nativeD5OriginalOldSameU_transport_restriction_read K R.middle h x
  change ψ.hom.val.app (op W) (R.middle.val.map d' x) =
    S.middle.val.map d (ψ.hom.val.app (op V) x)
  calc
    _ = ψ.hom.val.app (op W) ((e.functor.obj R.middle).val.map d x) :=
      congrArg (fun z : chartSections W (e.functor.obj R.middle) => ψ.hom.val.app (op W) z) hr.symm
    _ = _ := PresheafOfModules.naturality_apply ψ.hom.val d x

#print axioms nativeD5OriginalOldOpenOfNative_mono_forSectionRead
#print axioms nativeD5OriginalOldSameU_transport_restriction_read
#print axioms nativeD5OriginalOldSameUExtReflectedSectionRead_restrict
end HigherReconstruction.D5ActualAffine
end
