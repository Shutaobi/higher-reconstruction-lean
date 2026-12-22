import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Retain the *specified* two H⁰ inverse classes when lifting an iso to
the same Table's `Match`. This is possible for objects of that table
and does not lift an arbitrary H⁰ functor to a dg functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {X : Type w} (L : Table.{u,v,w} k X) {P Q : X}

def originalHZeroIsoExactMatch31 (a : (⟨P⟩ : OriginalHZeroObj31 L) ≅ ⟨Q⟩) :
    L.Match P Q :=
  ⟨pick (L.hom P Q) 0 a.hom, pick (L.hom Q P) 0 a.inv,
    by rw [degreeZero, degreeZero, cls_pick, cls_pick]; exact a.hom_inv_id,
    by rw [degreeZero, degreeZero, cls_pick, cls_pick]; exact a.inv_hom_id⟩

theorem originalHZeroIsoExactMatch_f31 (a : (⟨P⟩ : OriginalHZeroObj31 L) ≅ ⟨Q⟩) :
    degreeZero (originalHZeroIsoExactMatch31 L a).f = a.hom := cls_pick _

theorem originalHZeroIsoExactMatch_g31 (a : (⟨P⟩ : OriginalHZeroObj31 L) ≅ ⟨Q⟩) :
    degreeZero (originalHZeroIsoExactMatch31 L a).g = a.inv := cls_pick _

#print axioms originalHZeroIsoExactMatch31
#print axioms originalHZeroIsoExactMatch_f31
#print axioms originalHZeroIsoExactMatch_g31
end HigherReconstruction.PointRecovery.Morita.Table
end
