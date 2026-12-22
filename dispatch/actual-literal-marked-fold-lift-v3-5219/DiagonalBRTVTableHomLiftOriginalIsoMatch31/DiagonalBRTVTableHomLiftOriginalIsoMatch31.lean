import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Lift an actual original H⁰ isomorphism with fixed abstract
labels, then take closed representatives in the lifted table.
No large model or concrete Fold label is reduced here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w}

def liftTableMatchOfOriginalIso31 (T : Table.{u,v,w} k S) {A B : S}
    (e : (⟨A⟩ : Table.OriginalHZeroObj31 T) ≅ ⟨B⟩) : (liftTable T).Match A B := by
  let i : (⟨A⟩ : Table.OriginalHZeroObj31 (liftTable T)) ≅ ⟨B⟩ :=
    (liftTableHZeroUp31 T).mapIso e
  exact
    ⟨DiagonalClasses.pick _ 0 i.hom,DiagonalClasses.pick _ 0 i.inv,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.hom_inv_id,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.inv_hom_id⟩

#print axioms liftTableMatchOfOriginalIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
