import HROriginalKMMarkedP1StandardCartesian
import HROriginalKMMarkedP1TestMap
import HROriginalKMAffineSpecRead

/-! Reading a genuine projective factor on an affine test object
through two actual scalar changes fixes both its standard chart
and the same labelled coordinate, not just its set map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
universe u
variable {R S B A : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing A]

theorem actualLineTestFactor_over_base (p : B →+* A) (x : A) (b : Bool) :
    (lineTestChart p x ≫ lineInclude B b) ≫ lineToBase B = exactSpecMap p := by
  rw [Category.assoc, lineInclude_toBase, lineTestChart_toBase]

theorem actualLineTestFactor_standardBase (s : S →+* B) (p : B →+* A) (x : A) (b : Bool) :
    (lineTestChart p x ≫ lineInclude B b) ≫ lineStandardBaseChangeMap s =
      lineTestChart (p.comp s) x ≫ lineInclude S b := by
  have h : (lineRead p x).comp (lineAffineBaseMap s) = lineRead (p.comp s) x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change lineRead p x (lineAffineBaseMap s (MvPolynomial.C a)) =
        lineRead (p.comp s) x (MvPolynomial.C a)
      simp only [lineAffineBaseMap, MvPolynomial.map_C, lineRead_C, RingHom.comp_apply]
    · intro a
      cases a
      change lineRead p x (lineAffineBaseMap s (lineX S)) = lineRead (p.comp s) x (lineX S)
      rw [lineAffineBaseMap_x, lineRead_x, lineRead_x]
  rw [Category.assoc, lineStandardBaseChangeMap_chart, ← Category.assoc]
  simp only [lineTestChart, lineStdAffineMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem actualLineTestFactor_recognize_twice (t : R →+* S) (s : S →+* B)
    (q : R →+* A) (p : B →+* A) (x : A) (b : Bool) (f : Spec (CommRingCat.of A) ⟶ markedP1 B)
    (hOld : f ≫ lineStandardBaseChangeMap s ≫ lineStandardBaseChangeMap t =
      lineTestChart q x ≫ lineInclude R b)
    (hBase : f ≫ lineToBase B = exactSpecMap p) :
    f = lineTestChart p x ≫ lineInclude B b := by
  have hOldBase :
      (f ≫ lineStandardBaseChangeMap s ≫ lineStandardBaseChangeMap t) ≫ lineToBase R =
        exactSpecMap ((p.comp s).comp t) := by
    calc
      _ = f ≫ lineStandardBaseChangeMap s ≫ lineToBase S ≫ exactSpecMap t := by
        simp only [Category.assoc, lineStandardBaseChangeMap_toBase]
      _ = f ≫ (lineStandardBaseChangeMap s ≫ lineToBase S) ≫ exactSpecMap t := by
        simp only [Category.assoc]
      _ = (f ≫ lineToBase B) ≫ exactSpecMap s ≫ exactSpecMap t := by
        rw [lineStandardBaseChangeMap_toBase]
        simp only [Category.assoc]
      _ = _ := by
        rw [hBase]
        simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]
  have hz : exactSpecMap q = exactSpecMap ((p.comp s).comp t) :=
    (actualLineTestFactor_over_base q x b).symm.trans
      ((congrArg (fun g => g ≫ lineToBase R) hOld).symm.trans hOldBase)
  have hza := congrArg nativeSpecMapRead hz
  change nativeSpecMapRead (Spec.map (CommRingCat.ofHom q)) =
    nativeSpecMapRead (Spec.map (CommRingCat.ofHom ((p.comp s).comp t))) at hza
  rw [nativeSpecMapRead_specMap, nativeSpecMapRead_specMap] at hza
  have hq : q = (p.comp s).comp t :=
    congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of A => g.hom) hza
  have hb : f ≫ lineToBase B = (lineTestChart p x ≫ lineInclude B b) ≫ lineToBase B :=
    hBase.trans (actualLineTestFactor_over_base p x b).symm
  apply (lineStandardBaseChange_isPullback s).hom_ext
  · apply (lineStandardBaseChange_isPullback t).hom_ext
    · rw [actualLineTestFactor_standardBase, actualLineTestFactor_standardBase]
      simpa only [Category.assoc, hq] using hOld
    · simpa only [Category.assoc, lineStandardBaseChangeMap_toBase] using
        congrArg (fun g => g ≫ exactSpecMap s) hb
  · exact hb

#print axioms actualLineTestFactor_over_base
#print axioms actualLineTestFactor_standardBase
#print axioms actualLineTestFactor_recognize_twice
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
