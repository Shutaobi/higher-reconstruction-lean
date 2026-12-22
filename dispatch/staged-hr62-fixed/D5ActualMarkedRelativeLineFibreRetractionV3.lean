import HROriginalKMMarkedP1StandardCartesian

/-! Restriction to a specified affine base-square cone of the same
projective factor. Only the P¹ scalar-change square is used as a
pullback; any actual Wire-fibre cone can be supplied to this lemma. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R W B : Type u} [CommRing R] [CommRing W] [CommRing B]
variable {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of W))
  (q : R →+* W) (s : W →+* B) (F : X ⟶ markedP1 R)
  (hF : F ≫ lineToBase R = p ≫ exactSpecMap q)
  (f : Y ⟶ X) (g : Y ⟶ Spec (CommRingCat.of B)) (h : f ≫ p = g ≫ exactSpecMap s)

include p hF h in
private theorem nativeLineFibreFactor_agrees :
    (f ≫ F) ≫ lineToBase R = g ≫ exactSpecMap (s.comp q) := by
  calc
    _ = (f ≫ p) ≫ exactSpecMap q := by
      simp only [Category.assoc]
      exact congrArg (fun a => f ≫ a) hF
    _ = (g ≫ exactSpecMap s) ≫ exactSpecMap q := congrArg (fun a => a ≫ exactSpecMap q) h
    _ = _ := by
      simp only [Category.assoc, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

def nativeLineFibreFactor : Y ⟶ markedP1 B :=
  (lineStandardBaseChange_isPullback (s.comp q)).lift (f ≫ F) g
    (nativeLineFibreFactor_agrees p q s F hF f g h)

theorem nativeLineFibreFactor_reads_marked :
    nativeLineFibreFactor p q s F hF f g h ≫ lineStandardBaseChangeMap (s.comp q) = f ≫ F := by
  simp only [nativeLineFibreFactor, IsPullback.lift_fst]

theorem nativeLineFibreFactor_reads_base :
    nativeLineFibreFactor p q s F hF f g h ≫ lineToBase B = g := by
  simp only [nativeLineFibreFactor, IsPullback.lift_snd]

theorem nativeLineFibreFactor_retracts (G : markedP1 B ⟶ Y)
    (hm : G ≫ f ≫ F = lineStandardBaseChangeMap (s.comp q))
    (hb : G ≫ g = lineToBase B) :
    G ≫ nativeLineFibreFactor p q s F hF f g h = 𝟙 (markedP1 B) := by
  apply (lineStandardBaseChange_isPullback (s.comp q)).hom_ext
  · simpa only [Category.assoc, nativeLineFibreFactor_reads_marked, Category.id_comp] using hm
  · simpa only [Category.assoc, nativeLineFibreFactor_reads_base, Category.id_comp] using hb

#print axioms nativeLineFibreFactor_reads_marked
#print axioms nativeLineFibreFactor_reads_base
#print axioms nativeLineFibreFactor_retracts
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
