import HigherReconstruction.KPChart
import HigherReconstruction.DiagonalSection31AllPrimitiveImageEnd31

/-! Realize any given primitive H⁰ idempotent of the actual full free
stabilized residue point in the same free matrix-factorization model.
Its splitting needs only the original H⁰ equality, no chain idempotent
or lifting of an arbitrary enhancement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.Upper PointRecovery PointRecovery.Morita
open DiagonalRight DiagonalCurved DiagonalDGA DiagonalPowerBoxes
universe u w
variable {k I : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {J : Type w} [Fintype J] (D : Data k I J)

abbrev actualFreePoint31 : (BRTV.free D.potential).Obj := PointRecovery.point D.full_splits

omit [CharZero k] in
theorem actualFreePoint_split_idempotent31
    (e : (BRTV.free D.potential).dg.Hom D.actualFreePoint31 D.actualFreePoint31 0)
    (h : (BRTV.free D.potential).dg.comp (zero_add 0) e e = e) :
    ∃ (U : DiagonalRight.Probe (R k I) (PointRecovery.curvature D.potential))
      (i : (D.pointImagePair31 U).Hom false true 0) (p : (D.pointImagePair31 U).Hom true false 0),
      (D.pointImagePair31 U).comp (zero_add 0) p i = (D.pointImagePair31 U).ident false ∧
      (D.pointImagePair31 U).comp (zero_add 0) i p = e := by
  have hpot : D.potential ∈ IsLocalRing.maximalIdeal (R k I)^2 :=
    HigherReconstruction.Characteristic.K.HExt.Polar.order
      (y:=D.y) (w:=D.w) (o:=D.o) D.order
  let C := BRTV.free D.potential
  have hc : Table.Karoubi.closed C.dg := BRTV.Singularity.FullSource.closed hpot
  obtain ⟨U,i,p,h₁,h₂⟩ := hc D.actualFreePoint31 e h
  exact ⟨U,i,p,h₁,h₂⟩

#print axioms actualFreePoint_split_idempotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
