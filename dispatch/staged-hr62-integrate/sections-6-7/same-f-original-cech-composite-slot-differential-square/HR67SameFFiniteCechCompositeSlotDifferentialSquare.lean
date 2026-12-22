import HigherReconstruction.HR67SameFFiniteCechPushedDifferentialSquare
import HigherReconstruction.HR67SameFFiniteCechPushedCompositeSlotProductIso
import HigherReconstruction.HR67SameFFiniteCechCompositeSlotDifferential

/-! Square-zero for the actual signed differential between the same
composite-slot products. Conjugate the original pushed identity by the
exact product comparison, whose hom is the checked original map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechCompositeSlotDifferential_square (f : X ⟶ Spec R) (n : ℕ) :
    nativeSameFFiniteCechCompositeSlotDifferential f n ≫
      nativeSameFFiniteCechCompositeSlotDifferential f (n + 1) = 0 := by
  let e := nativeSameFFiniteCechPushedCompositeSlotProductIso f n
  let d := nativeSameFFiniteCechCompositeSlotDifferential f n
  let d' := nativeSameFFiniteCechCompositeSlotDifferential f (n + 1)
  change d ≫ d' = 0
  have hh : e.hom ≫ (d ≫ d') = 0 := by
    change (nativeSameFFiniteCechPushedCompositeSlotProductIso f n).hom ≫
      (nativeSameFFiniteCechCompositeSlotDifferential f n ≫
        nativeSameFFiniteCechCompositeSlotDifferential f (n + 1)) = 0
    rw [nativeSameFFiniteCechPushedCompositeSlotProductIso_hom, ← Category.assoc,
      ← nativeSameFFiniteCechPushedCompositeSlotDifferential_comm f n, Category.assoc,
      ← nativeSameFFiniteCechPushedCompositeSlotDifferential_comm f (n + 1),
      ← Category.assoc, nativeSameFFiniteCechPushedDifferential_square f n, Limits.zero_comp]
  calc
    d ≫ d' = e.inv ≫ (e.hom ≫ (d ≫ d')) := (Iso.inv_hom_id_assoc e _).symm
    _ = 0 := by rw [hh, Limits.comp_zero]

#print axioms nativeSameFFiniteCechCompositeSlotDifferential_square
end HigherReconstruction.D5ActualAffine
end
