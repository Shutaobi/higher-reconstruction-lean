import HigherReconstruction.HR67SameFFiniteStructureCechSheafPairFaces

/-! On every ambient open, the actual singleton-to-pair sheaf face
uses the original structure sheaf restriction of X, with only the
preimage retag from the open inclusion square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (q : Intersection (nativeSameFFiniteAffineSize X) 1) (i : Face q.val)

theorem nativeSameFFiniteStructureCechSheafFace_ambient_read
    (W : X.Opens) (x : chartSections W (nativeSameFFiniteStructureCechSheafZeroTerm X (face q i))) :
    let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
    let B := nativeSameFFiniteStructureCechSheafPairOpen X q
    let h := nativeSameFFiniteStructureCechSheafFace_le X q i
    let p := X.homOfLE h
    let K := A.ι ⁻¹ᵁ W
    let w : B.ι ⁻¹ᵁ W = (p ≫ A.ι) ⁻¹ᵁ W :=
      congrArg (fun t : (B : Scheme) ⟶ X => t ⁻¹ᵁ W) (Scheme.homOfLE_ι X h).symm
    ((nativeSameFFiniteStructureCechSheafFace X q i).val.app (op W)).hom x =
      ((B : Scheme).presheaf.map (eqToHom w).op).hom
        (nativeActualSectionsRestriction (A.ι ''ᵁ K) (B.ι ''ᵁ (p ⁻¹ᵁ K))
          (X.ι_image_homOfLE_le_ι_image h K) (nativeStructureModule X) x) := by
  let A := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) (face q i)
  let B := nativeSameFFiniteStructureCechSheafPairOpen X q
  let h := nativeSameFFiniteStructureCechSheafFace_le X q i
  let p := X.homOfLE h
  let K := A.ι ⁻¹ᵁ W
  let w : B.ι ⁻¹ᵁ W = (p ≫ A.ι) ⁻¹ᵁ W :=
    congrArg (fun t : (B : Scheme) ⟶ X => t ⁻¹ᵁ W) (Scheme.homOfLE_ι X h).symm
  let E := ((B : Scheme).presheaf.map (eqToHom w).op).hom
  change ((nativeSameFFiniteStructureCechSheafFace X q i).val.app (op W)).hom x =
    E (nativeActualSectionsRestriction (A.ι ''ᵁ K) (B.ι ''ᵁ (p ⁻¹ᵁ K))
      (X.ι_image_homOfLE_le_ι_image h K) (nativeStructureModule X) x)
  calc
    _ = E ((p.app K).hom x) := nativeSameFFiniteStructureCechSheafFace_read X q i W x
    _ = _ := by
      have eq : (p.app K).hom x =
          nativeActualSectionsRestriction (A.ι ''ᵁ K) (B.ι ''ᵁ (p ⁻¹ᵁ K))
            (X.ι_image_homOfLE_le_ι_image h K) (nativeStructureModule X) x :=
        DFunLike.congr_fun
          (congrArg (fun k : Γ(A, K) ⟶ Γ(B, p ⁻¹ᵁ K) => k.hom) (Scheme.homOfLE_app h K)) x
      exact congrArg (fun y : Γ(B, p ⁻¹ᵁ K) => E y) eq

#print axioms nativeSameFFiniteStructureCechSheafFace_ambient_read
end HigherReconstruction.D5ActualAffine
end
