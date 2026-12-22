import HigherReconstruction.HR67SameFFiniteStructureCechSheafDoubleFaceCancellation

/-! The actual signed degree-zero and degree-one sheaf differentials
compose to zero. Project onto an original triple, distribute the finite
sums of morphisms, and use the already isolated double-face
cancellation. No section comparison or exactness is presupposed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (Q : Intersection (nativeSameFFiniteAffineSize X) 2)

theorem nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero_proj :
    (nativeSameFFiniteStructureCechSheafDifferential X 0 ≫
        nativeSameFFiniteStructureCechSheafDifferential X 1) ≫
      nativeSameFFiniteStructureCechSheafProj X 2 Q =
        ∑ p : Pairs Q.val, nativeSameFFiniteStructureCechSheafDoubleSummand X Q p := by
  rw [Category.assoc, nativeSameFFiniteStructureCechSheafDifferential_proj X 1 Q,
    Preadditive.comp_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.comp_zsmul, ← Category.assoc,
    nativeSameFFiniteStructureCechSheafDifferential_proj X 0 (face Q i),
    Preadditive.sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  let A := face Q i
  let S := face A j
  let π := nativeSameFFiniteStructureCechSheafProj X 0 S
  let f := nativeSameFFiniteStructureCechSheafFace X A j
  let g := nativeSameFFiniteStructureCechSheafTripleFace X Q i
  change sign Q.val i.val • ((sign A.val j.val • (π ≫ f)) ≫ g) =
    (sign Q.val i.val * sign A.val j.val) • (π ≫ (f ≫ g))
  simp only [Preadditive.zsmul_comp, smul_smul, Category.assoc]

theorem nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero :
    nativeSameFFiniteStructureCechSheafDifferential X 0 ≫
      nativeSameFFiniteStructureCechSheafDifferential X 1 = 0 := by
  apply Pi.hom_ext
  intro q
  change (nativeSameFFiniteStructureCechSheafDifferential X 0 ≫
      nativeSameFFiniteStructureCechSheafDifferential X 1) ≫
      nativeSameFFiniteStructureCechSheafProj X 2 q =
    (0 : nativeSameFFiniteStructureCechSheafCochains X 0 ⟶
      nativeSameFFiniteStructureCechSheafCochains X 2) ≫
        nativeSameFFiniteStructureCechSheafProj X 2 q
  rw [Limits.zero_comp]
  exact (nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero_proj X q).trans
    (nativeSameFFiniteStructureCechSheafDoubleSum_zero X q)

#print axioms nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero_proj
#print axioms nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero
end HigherReconstruction.D5ActualAffine
end
