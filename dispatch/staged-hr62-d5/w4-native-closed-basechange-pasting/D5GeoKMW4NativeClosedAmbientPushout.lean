import D5GeoKMW4NativeClosedAmbientSquare
import D5GeoKMW4NativeCategoricalPushout

/-!
Cancel the actual old v-chart base-change square. The affine scheme
opposite to the native W4 closed ring square is a pullback of the same
universal closed W4, not a fresh closure after specialization. The
ring-category statement does not require flatness of the marked base map.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal CategoryTheory CategoryTheory.Limits
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private theorem w4NativeClosedAmbient_scalar :
    CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i) ≫
        CommRingCat.ofHom (w4NativeAmbientEval c i) =
      CommRingCat.ofHom (fourthPivotScalar c i) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change fourthPivotMk c i (w4NativeEliminate c i (MvPolynomial.C a)) =
    fourthPivotMk c i (MvPolynomial.C a)
  rw [w4NativeEliminate, MvPolynomial.eval₂Hom_C]

/-- Actual native base change of the universal W4 closed presentation in its affine ambient. -/
theorem w4NativeClosedAmbientCategoricalPushout :
    IsPushout (CommRingCat.ofHom (ambientToE4 K)) (CommRingCat.ofHom (w4NativeAmbientBaseChange c i))
      (CommRingCat.ofHom (w4PivotNative c i)) (CommRingCat.ofHom (w4NativeAmbientEval c i)) := by
  have hOuter :
      IsPushout (CommRingCat.ofHom (w4ProductOldBase K) ≫ CommRingCat.ofHom (ambientToE4 K))
        (CommRingCat.ofHom (w4OldNative c i)) (CommRingCat.ofHom (w4PivotNative c i))
        (CommRingCat.ofHom (MvPolynomial.C : VChart c i →+* W4MarkedAmbientPoly c i) ≫
          CommRingCat.ofHom (w4NativeAmbientEval c i)) := by
    rw [w4NativeClosedAmbient_scalar]
    exact w4NativeIsPushoutCommRingCat c i
  have hComm :
      CommRingCat.ofHom (ambientToE4 K) ≫ CommRingCat.ofHom (w4PivotNative c i) =
        CommRingCat.ofHom (w4NativeAmbientBaseChange c i) ≫ CommRingCat.ofHom (w4NativeAmbientEval c i) :=
    congrArg (fun f : B4 K →+* FourthPivot c i => CommRingCat.ofHom f)
      (w4NativeAmbientOriginalSquare c i).symm
  exact IsPushout.of_left hOuter hComm (w4NativeAmbientCategoricalPushout c i)

#print axioms w4NativeClosedAmbientCategoricalPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
