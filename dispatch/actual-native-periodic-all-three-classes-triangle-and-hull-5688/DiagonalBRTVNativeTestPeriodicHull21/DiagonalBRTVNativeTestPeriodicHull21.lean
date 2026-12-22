import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicRetract21

/-! Compare the literal closure operations without identifying any
other dg table with the original one. Both directions use the exact
same grading, literal Test, and retract predicate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
local notation "C₀" => actualNativeTestPeriodicCat31 T

theorem nativeTestPeriodicTriangle_triples21 (X Y Z : S) :
    (∃ (a : (C₀).Hom X Y) (b : (C₀).Hom Y Z) (c : (C₀).Hom Z X), (C₀).Triangle a b c)
      ↔ T.IsCone X Y Z := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact (actualNativeTestHGradedDist_exists_iff_IsCone31 T X Y Z).mp ⟨a,b,c,h.dist⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,_,_,nativeTestPeriodicTriangle21 t ht⟩

theorem nativeTestPeriodicHull_iff_thick21 (K X : S) :
    T.Hull K X ↔ (C₀).thickOf K X := by
  constructor
  · intro h P hp hk
    induction h with
    | base => exact hk
    | @summand X Y n e _ ih =>
      obtain ⟨a,ha,b,hb,hh⟩ := (nativeTestPeriodicGrSplit21 T X Y n).mp e
      exact hp.split ha hb hh ih
    | @cone X Y Z e _ _ ih jh =>
      obtain ⟨a,b,c,h⟩ := (nativeTestPeriodicTriangle_triples21 T X Y Z).mpr e
      exact hp.cone h ih jh
  · intro h
    have ht : (C₀).Thick (T.Hull K) := by
      constructor
      · intro X Y n a b ha hb e hy
        exact .summand ((nativeTestPeriodicGrSplit21 T X Y n).mpr ⟨a,ha,b,hb,e⟩) hy
      · intro X Y Z a b c e hx hy
        exact .cone ((nativeTestPeriodicTriangle_triples21 T X Y Z).mp ⟨a,b,c,e⟩) hx hy
    exact h _ ht .base

#print axioms nativeTestPeriodicTriangle_triples21
#print axioms nativeTestPeriodicHull_iff_thick21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
