import HROriginalKMMarkedP1StandardCartesian

/-! A map to the actual marked relative line over an affine Ring map
restricts to the same projective factor after a further affine fibre.
A given line in that fibre is retracted only when both its given
projection to the original marked P1 and its scalar leg are exact. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R W B : Type u} [CommRing R] [CommRing W] [CommRing B]
variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of W))
  (q : R →+* W) (s : W →+* B) (F : X ⟶ markedP1 R)
  (hF : F ≫ lineToBase R = p ≫ exactSpecMap q)

private theorem nativeLineFibreFactor_agrees :
    (pullback.fst p (exactSpecMap s) ≫ F) ≫ lineToBase R =
      pullback.snd p (exactSpecMap s) ≫ exactSpecMap (s.comp q) := by
  calc
    _ = (pullback.fst p (exactSpecMap s) ≫ p) ≫ exactSpecMap q := by
      simp only [Category.assoc, hF]
    _ = (pullback.snd p (exactSpecMap s) ≫ exactSpecMap s) ≫ exactSpecMap q :=
      congrArg (fun f => f ≫ exactSpecMap q) pullback.condition
    _ = _ := by
      simp only [Category.assoc, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

def nativeLineFibreFactor :
    pullback p (exactSpecMap s) ⟶ markedP1 B :=
  (lineStandardBaseChange_isPullback (s.comp q)).lift
    (pullback.fst p (exactSpecMap s) ≫ F) (pullback.snd p (exactSpecMap s))
    (nativeLineFibreFactor_agrees p q s F hF)

theorem nativeLineFibreFactor_reads_marked :
    nativeLineFibreFactor p q s F hF ≫ lineStandardBaseChangeMap (s.comp q) =
      pullback.fst p (exactSpecMap s) ≫ F := by
  simp only [nativeLineFibreFactor, IsPullback.lift_fst]

theorem nativeLineFibreFactor_reads_base :
    nativeLineFibreFactor p q s F hF ≫ lineToBase B = pullback.snd p (exactSpecMap s) := by
  simp only [nativeLineFibreFactor, IsPullback.lift_snd]

theorem nativeLineFibreFactor_retracts (G : markedP1 B ⟶ pullback p (exactSpecMap s))
    (hm : G ≫ pullback.fst p (exactSpecMap s) ≫ F = lineStandardBaseChangeMap (s.comp q))
    (hb : G ≫ pullback.snd p (exactSpecMap s) = lineToBase B) :
    G ≫ nativeLineFibreFactor p q s F hF = 𝟙 (markedP1 B) := by
  apply (lineStandardBaseChange_isPullback (s.comp q)).hom_ext
  · simpa only [Category.assoc, nativeLineFibreFactor_reads_marked, Category.id_comp] using hm
  · simpa only [Category.assoc, nativeLineFibreFactor_reads_base, Category.id_comp] using hb

#print axioms nativeLineFibreFactor_reads_marked
#print axioms nativeLineFibreFactor_reads_base
#print axioms nativeLineFibreFactor_retracts
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
