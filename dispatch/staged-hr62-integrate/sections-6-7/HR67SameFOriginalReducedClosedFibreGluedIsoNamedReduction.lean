import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedUniversal
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedIsReduced

/-! Comparison with the named reduction of the same original ordinary F.
The external input is that reduction's universal property on reduced
schemes (Stacks 01J3–01J4), not an isomorphism to the glued scheme.
The resulting identification is over the original X and residue field;
it does not supply the one-component projective-line identification or
Van den Bergh's degree-one line. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)

private def nativeSameFOriginalReducedClosedFibreGluedToNamedReduction
    (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
      ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g) :
    nativeSameFOriginalReducedClosedFibreGlued f ⟶ C :=
  Classical.choose
    (hj (nativeSameFOriginalReducedClosedFibreGlued_isReduced f)
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f))

private theorem nativeSameFOriginalReducedClosedFibreGluedToNamedReduction_reads
    (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
      ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g) :
    nativeSameFOriginalReducedClosedFibreGluedToNamedReduction f C j hj ≫ j =
      nativeSameFOriginalReducedClosedFibreGluedToOrdinary f :=
  (Classical.choose_spec
    (hj (nativeSameFOriginalReducedClosedFibreGlued_isReduced f)
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f))).1

variable (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)

def nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction :
    nativeSameFOriginalReducedClosedFibreGlued f ≅ C where
  hom := nativeSameFOriginalReducedClosedFibreGluedToNamedReduction f C j hj
  inv := nativeSameFOriginalReducedClosedFibreGluedFactor f hC j
  hom_inv_id := by
    let i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
    let m := nativeSameFOriginalReducedClosedFibreGluedToNamedReduction f C j hj
    let n := nativeSameFOriginalReducedClosedFibreGluedFactor f hC j
    letI : Mono i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary_mono f
    have hm : m ≫ j = i := nativeSameFOriginalReducedClosedFibreGluedToNamedReduction_reads f C j hj
    have hn : n ≫ i = j := nativeSameFOriginalReducedClosedFibreGluedFactor_reads f hC j
    change m ≫ n = 𝟙 _
    apply (cancel_mono i).mp
    rw [Category.assoc, hn, hm, Category.id_comp]
  inv_hom_id := by
    let m := nativeSameFOriginalReducedClosedFibreGluedToNamedReduction f C j hj
    let n := nativeSameFOriginalReducedClosedFibreGluedFactor f hC j
    have hnm : (n ≫ m) ≫ j = j := by
      rw [Category.assoc, nativeSameFOriginalReducedClosedFibreGluedToNamedReduction_reads f C j hj,
        nativeSameFOriginalReducedClosedFibreGluedFactor_reads f hC j]
    obtain ⟨p, _, hu⟩ := hj hC j
    change n ≫ m = 𝟙 C
    exact (hu _ hnm).trans (hu (𝟙 C) (Category.id_comp j)).symm

theorem nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overOrdinary :
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).hom ≫ j =
      nativeSameFOriginalReducedClosedFibreGluedToOrdinary f :=
  nativeSameFOriginalReducedClosedFibreGluedToNamedReduction_reads f C j hj

theorem nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overResidue :
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).hom ≫
        (j ≫ nativeSameFOriginalClosedFibre_toResidue f) =
      nativeSameFOriginalReducedClosedFibreGluedToResidue f :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ nativeSameFOriginalClosedFibre_toResidue f)
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overOrdinary f C j hC hj))

theorem nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overX :
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).hom ≫
        (j ≫ nativeSameFOriginalClosedFibre_toX f) =
      nativeSameFOriginalReducedClosedFibreGluedToX f :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ nativeSameFOriginalClosedFibre_toX f)
    (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overOrdinary f C j hC hj))

#print axioms nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overOrdinary
#print axioms nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overResidue
#print axioms nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction_overX
end HigherReconstruction.D5ActualAffine
end
