import D5ActualLineTestFactorAfterBaseChange

/-! A true affine test chart of the original relative P¹ with standard
coordinate, whose base map is given, is exactly that leg of the
native scalar-change map. The coefficient map is determined on
the entire ring by the actual composite to the affine base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

theorem actualLineTestChart_standard_X (s : R →+* S) :
    lineTestChart ((MvPolynomial.C : S →+* LineAffineRing S).comp s) (lineX S) = lineStdAffineMap s := by
  have h : lineRead ((MvPolynomial.C : S →+* LineAffineRing S).comp s) (lineX S) =
      lineAffineBaseMap s := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [lineRead_C, RingHom.comp_apply, lineAffineBaseMap, MvPolynomial.map_C]
    · intro a
      cases a
      change lineRead ((MvPolynomial.C : S →+* LineAffineRing S).comp s) (lineX S) (lineX R) =
        lineAffineBaseMap s (lineX R)
      rw [lineRead_x, lineAffineBaseMap_x]
  exact congrArg (fun f : LineAffineRing R →+* LineAffineRing S => exactSpecMap f) h

theorem actualLineTestFactor_standard_of_its_base
    (s : R →+* S) (q : R →+* LineAffineRing S) (b : Bool)
    (h : (lineTestChart q (lineX S) ≫ lineInclude R b) ≫ lineToBase R =
      exactSpecMap ((MvPolynomial.C : S →+* LineAffineRing S).comp s)) :
    lineTestChart q (lineX S) ≫ lineInclude R b =
      lineInclude S b ≫ lineStandardBaseChangeMap s := by
  have he := (actualLineTestFactor_over_base q (lineX S) b).symm.trans h
  have hf := congrArg nativeSpecMapRead he
  change nativeSpecMapRead (Spec.map (CommRingCat.ofHom q)) =
    nativeSpecMapRead (Spec.map (CommRingCat.ofHom ((MvPolynomial.C : S →+* LineAffineRing S).comp s))) at hf
  rw [nativeSpecMapRead_specMap, nativeSpecMapRead_specMap] at hf
  have hq : q = (MvPolynomial.C : S →+* LineAffineRing S).comp s :=
    congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of (LineAffineRing S) => g.hom) hf
  calc
    _ = lineStdAffineMap s ≫ lineInclude R b := by
      rw [hq, actualLineTestChart_standard_X]
    _ = _ := (lineStandardBaseChangeMap_chart s b).symm

#print axioms actualLineTestChart_standard_X
#print axioms actualLineTestFactor_standard_of_its_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
