import HigherReconstruction.HR67SameFOriginalVdBRestrictedQuotient

/-! The fixed epimorphism in Van den Bergh (3.10) is still an epimorphism
on the actual named reduced fibre, including into the marked O(1)
target under the given degree-one comparison. This is categorical
surjectivity in the module sheaves, not surjectivity of sections.
The proof uses exactly the two given canonical restriction units. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

private theorem nativeSameFVdBQuotient_precompose_toDirectImageHom
    {X C : Scheme.{u}} {i : C ⟶ X} {S L : X.Modules} {P : C.Modules}
    (ξ : NativeActualRelativeSectionUnit i L P) (q : S ⟶ L) :
    (ξ.precomposeOriginalModule q).toDirectImageHom = q ≫ ξ.toDirectImageHom := by
  apply SheafOfModules.hom_ext
  ext W x
  rfl

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) {C : Scheme.{u}} (j : C ⟶ nativeSameFOriginalClosedFibre f)
  {S L : X.Modules} {SC LC : C.Modules}
  (ηS : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) S SC)
  (ηL : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) L LC)
  (q : S ⟶ L) (hS : ηS.IsCanonicalPullbackUnit)

theorem nativeSameFOriginalVdBRestrictedQuotient_epi
    (hL : ηL.IsCanonicalPullbackUnit) (hq : Epi q) :
    Epi (nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS) := by
  letI : Epi q := hq
  let i := j ≫ nativeSameFOriginalClosedFibre_toX f
  let qC : SC ⟶ LC := nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS
  have hC : ηS.postcompose qC = ηL.precomposeOriginalModule q :=
    nativeSameFOriginalVdBRestrictedQuotient_reads f j ηS ηL q hS
  constructor
  intro P m n h
  change qC ≫ m = qC ≫ n at h
  have read (w : LC ⟶ P) :
      ηS.postcompose (qC ≫ w) = (ηL.postcompose w).precomposeOriginalModule q := by
    calc
      _ = (ηS.postcompose qC).postcompose w := ηS.postcompose_comp qC w
      _ = (ηL.precomposeOriginalModule q).postcompose w :=
        congrArg (fun ξ : NativeActualRelativeSectionUnit i S LC => ξ.postcompose w) hC
      _ = _ := by
        apply eq_of_nat
        ext W z
        rfl
  have h₁ : (ηL.postcompose m).precomposeOriginalModule q =
      (ηL.postcompose n).precomposeOriginalModule q :=
    (read m).symm.trans ((congrArg (fun w : SC ⟶ P => ηS.postcompose w) h).trans (read n))
  have h₂ : q ≫ (ηL.postcompose m).toDirectImageHom =
      q ≫ (ηL.postcompose n).toDirectImageHom :=
    (nativeSameFVdBQuotient_precompose_toDirectImageHom (ηL.postcompose m) q).symm.trans
      ((congrArg (fun ξ : NativeActualRelativeSectionUnit i S P => ξ.toDirectImageHom) h₁).trans
        (nativeSameFVdBQuotient_precompose_toDirectImageHom (ηL.postcompose n) q))
  let e : NativeActualRelativeSectionUnit i L P ≃ (L ⟶ nativeActualModuleDirectImage i P) :=
    actualDirectImageHomEquiv
  exact (hL P).1 (e.injective ((cancel_epi q).mp h₂))

variable (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))
  (uOne : LC ≅ nativeActualModuleDirectImage a.inv
    (nativeSameFMarkedP1OOneGlued (NativeSameFClosedResidueRing R)))

theorem nativeSameFOriginalVdBRestrictedQuotient_degreeOne_epi
    (hL : ηL.IsCanonicalPullbackUnit) (hq : Epi q) :
    Epi (ηS.fromCanonical ((ηL.postcompose uOne.hom).precomposeOriginalModule q) hS) := by
  rw [← nativeSameFOriginalVdBRestrictedQuotient_degreeOne f j ηS ηL q hS a uOne]
  letI : Epi (nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS) :=
    nativeSameFOriginalVdBRestrictedQuotient_epi f j ηS ηL q hS hL hq
  infer_instance

#print axioms nativeSameFOriginalVdBRestrictedQuotient_epi
#print axioms nativeSameFOriginalVdBRestrictedQuotient_degreeOne_epi
end HigherReconstruction.D5ActualAffine
end
