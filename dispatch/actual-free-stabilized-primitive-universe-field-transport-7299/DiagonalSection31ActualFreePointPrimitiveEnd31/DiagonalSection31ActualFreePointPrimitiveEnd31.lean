import HigherReconstruction.DiagonalSection31ActualFreePointIdempotentRealization31

/-! A primitive H⁰ idempotent on the actual free point has a literal
probe realization; its dg end is compared to the displayed primitive
end by the original arbitrary-image theorem, not an abstract lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.Upper PointRecovery PointRecovery.Morita
open DiagonalRight DiagonalCurved DiagonalDGA DiagonalPowerBoxes
universe u w
variable {k I : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {J : Type w} [Fintype J] (D : Data k I J)

theorem actualFreePoint_primitiveEnd31
    (e : (BRTV.free D.potential).dg.Hom D.actualFreePoint31 D.actualFreePoint31 0)
    (h : Table.Karoubi.PrimitiveHZeroIdempotent31 e)
    (sq : D.o.isSome = true → ∃ a : k, a*a = -1) :
    ∃ (U : DiagonalRight.Probe (R k I) (PointRecovery.curvature D.potential))
      (i : (D.pointImagePair31 U).Hom false true 0) (p : (D.pointImagePair31 U).Hom true false 0),
      (D.pointImagePair31 U).comp (zero_add 0) p i = (D.pointImagePair31 U).ident false ∧
      (D.pointImagePair31 U).comp (zero_add 0) i p = e ∧
      Zigzag (Endk (algebraMap k (R k I)) U) (primitiveEnd D.blocks D.full_splits) := by
  obtain ⟨U,i,p,s,r⟩ := D.actualFreePoint_split_idempotent31 e h.idem
  have hp : Table.Karoubi.PrimitiveHZeroIdempotent31
      ((D.pointImagePair31 U).comp (zero_add 0) i p) := by
    refine ⟨?_,?_,?_⟩
    · change (BRTV.free D.potential).dg.comp (zero_add 0)
          ((D.pointImagePair31 U).comp (zero_add 0) i p)
          ((D.pointImagePair31 U).comp (zero_add 0) i p) =
        (D.pointImagePair31 U).comp (zero_add 0) i p
      rw [r]
      exact h.idem
    · exact fun z => h.nonzero (r.symm.trans z)
    · intro f a b c
      change (BRTV.free D.potential).dg.comp (zero_add 0) f f = f at a
      have b' : (BRTV.free D.potential).dg.comp (zero_add 0) e f = f := by
        rw [← r]
        exact b
      have c' : (BRTV.free D.potential).dg.comp (zero_add 0) f e = f := by
        rw [← r]
        exact c
      exact (h.minimal f a b' c').imp id (fun s => s.trans r.symm)
  exact ⟨U,i,p,s,r,D.arbitrary_primitive_image_end31 i p s hp sq⟩

#print axioms actualFreePoint_primitiveEnd31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
