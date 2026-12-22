import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import HigherReconstruction.HR67NativeMarkedP1OOneGlued
import D5ActualRelativeSectionUnitMarkedSummand

/-! Compare the two routes for the restriction of Van den Bergh's fixed
quotient S → L₁ to the named reduction j of the original closed fibre.
First pull back the given quotient and then identify its target with the
literal glued O(1); alternatively lift the original quotient directly
along the marked positive line unit. The comparison is on the actual
sheaf maps and their original section values. The chosen geometric
degree-one line comparison is explicitly retained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) {C : Scheme.{u}} (j : C ⟶ nativeSameFOriginalClosedFibre f)
  {S L : X.Modules} {SC LC : C.Modules}
  (ηS : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) S SC)
  (ηL : NativeActualRelativeSectionUnit (j ≫ nativeSameFOriginalClosedFibre_toX f) L LC)
  (q : S ⟶ L) (hS : ηS.IsCanonicalPullbackUnit)

def nativeSameFOriginalVdBRestrictedQuotient : SC ⟶ LC :=
  ηS.fromCanonical (ηL.precomposeOriginalModule q) hS

theorem nativeSameFOriginalVdBRestrictedQuotient_reads :
    ηS.postcompose (nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS) =
      ηL.precomposeOriginalModule q :=
  ηS.fromCanonical_reads _ hS

variable (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))
  (uOne : LC ≅ nativeActualModuleDirectImage a.inv
    (nativeSameFMarkedP1OOneGlued (NativeSameFClosedResidueRing R)))

theorem nativeSameFOriginalVdBRestrictedQuotient_degreeOne :
    nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS ≫ uOne.hom =
      ηS.fromCanonical ((ηL.postcompose uOne.hom).precomposeOriginalModule q) hS := by
  let i := j ≫ nativeSameFOriginalClosedFibre_toX f
  let P := nativeActualModuleDirectImage a.inv
    (nativeSameFMarkedP1OOneGlued (NativeSameFClosedResidueRing R))
  let qC := nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS
  let σ := (ηL.postcompose uOne.hom).precomposeOriginalModule q
  apply (hS P).1
  change ηS.postcompose (qC ≫ uOne.hom) = ηS.postcompose (ηS.fromCanonical σ hS)
  calc
    _ = (ηS.postcompose qC).postcompose uOne.hom := ηS.postcompose_comp qC uOne.hom
    _ = (ηL.precomposeOriginalModule q).postcompose uOne.hom :=
      congrArg (fun w : NativeActualRelativeSectionUnit i S LC => w.postcompose uOne.hom)
        (nativeSameFOriginalVdBRestrictedQuotient_reads f j ηS ηL q hS)
    _ = σ := by
      apply eq_of_nat
      ext W z
      rfl
    _ = _ := (ηS.fromCanonical_reads σ hS).symm

theorem nativeSameFOriginalVdBRestrictedQuotient_degreeOne_app
    (W : X.Opens) (z : chartSections W S) :
    let i := j ≫ nativeSameFOriginalClosedFibre_toX f
    (nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS ≫ uOne.hom).val.app
        (op (i ⁻¹ᵁ W)) (ηS.nat.app (op W) z) =
      uOne.hom.val.app (op (i ⁻¹ᵁ W))
        (ηL.nat.app (op W) (q.val.app (op W) z)) := by
  let i := j ≫ nativeSameFOriginalClosedFibre_toX f
  let P := nativeActualModuleDirectImage a.inv
    (nativeSameFMarkedP1OOneGlued (NativeSameFClosedResidueRing R))
  let σ := (ηL.postcompose uOne.hom).precomposeOriginalModule q
  have e : ηS.postcompose
      (nativeSameFOriginalVdBRestrictedQuotient f j ηS ηL q hS ≫ uOne.hom) = σ := by
    calc
      _ = ηS.postcompose (ηS.fromCanonical σ hS) :=
        congrArg (fun w : SC ⟶ P => ηS.postcompose w)
          (nativeSameFOriginalVdBRestrictedQuotient_degreeOne f j ηS ηL q hS a uOne)
      _ = σ := ηS.fromCanonical_reads σ hS
  exact congrArg (fun ξ : NativeActualRelativeSectionUnit i S P => ξ.nat.app (op W) z) e

#print axioms nativeSameFOriginalVdBRestrictedQuotient_reads
#print axioms nativeSameFOriginalVdBRestrictedQuotient_degreeOne
#print axioms nativeSameFOriginalVdBRestrictedQuotient_degreeOne_app
end HigherReconstruction.D5ActualAffine
end
