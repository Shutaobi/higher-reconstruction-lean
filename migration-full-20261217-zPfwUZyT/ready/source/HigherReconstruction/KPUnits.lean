import HigherReconstruction.KOSupported
import HigherReconstruction.DiagonalFibreReadout
import HigherReconstruction.DiagonalTargetScalar
import HigherReconstruction.DiagonalBRTVOrthogonal

/-! Strict units may not survive arbitrary acyclic objects. In the actual
point-generated situation the marked objects and their shifts are live. -/
noncomputable section
namespace HigherReconstruction.PointRecovery
open DiagonalTower DiagonalEnriched DiagonalClasses
universe u v w
set_option maxRecDepth 4800
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type u} [Field k]

namespace Morita
namespace Table
variable {S : Type w} {L M : Table.{u,v,w} k S} {X Y : S} {i : ℤ}

theorem Arrow.unit_alive (a : L.Arrow M) (x : S) :
    L.ident x ≠ 0 ↔ M.ident x ≠ 0 := by
  rw [← a.identity x,← map_zero (onH (a.f x x) 0)]
  exact not_iff_not.mpr (onH_bij _ (a.quasi x x) 0).injective.eq_iff.symm

theorem Path.unit_alive (p : L.Path M) (x : S) :
    L.ident x ≠ 0 ↔ M.ident x ≠ 0 := by
  induction p with
  | right F => exact F.unit_alive _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Shift.alive (h : L.Shift X Y i) (hy : L.ident Y ≠ 0) : L.ident X ≠ 0 := by
  obtain ⟨a,b,_,hab⟩ := h
  intro hx
  have ha : a = 0 := by
    rw [← (unitH a).2,hx]
    exact map_zero (byPost X (add_zero i) a)
  exact hy (hab.symm.trans (ha ▸ Detection.zero_left _ b : L.comp (add_neg_cancel i) a b = 0))

theorem Shift.split_mark (h : L.Shift X Y i) : L.GrSplit X Y i := by
  obtain ⟨a,b,hba,_⟩ := h
  exact ⟨a,b,hba⟩

#print axioms Arrow.unit_alive
#print axioms Path.unit_alive
#print axioms Shift.alive
#print axioms Shift.split_mark
end Table

theorem Route.unit_alive {C D : Category.{u,v,w} k} (r : Route C D)
    {x : C.Obj} {y : D.Obj} (h : r.carries x y) :
    C.dg.ident x ≠ 0 ↔ D.dg.ident y ≠ 0 :=
  (r.restrict (fun _ : Unit => x) (fun _ : Unit => y) (fun _ => h)).unit_alive ()

#print axioms Route.unit_alive
end Morita

namespace FibreSize
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes
open DiagonalRight DiagonalCurved DiagonalRect DiagonalResidue DiagonalMixed
open Characteristic.K.HExt.Polar.BRTV
variable {I : Type u} [Fintype I]
  {F : P k I} {b : I → P k I} (hb : Splits F b)

/-- If each coefficient in the Koszul splitting vanishes at the origin,
the class of the identity survives: the vacuum diagonal entry reads 1. -/
theorem alive (h : ∀ i, constantCoeff (b i) = 0) :
    (free F).dg.ident (point hb) ≠ 0 := by
  classical
  intro he
  let U := point hb
  let z : cycles (complex hb U) 0 := ⟨idMap U,closed_id U⟩
  obtain ⟨w,hw⟩ := class_at_zero z he
  have hw' : (Maps U U).d (-1) w = idMap U := hw
  have org : (Maps U U).d (-1) w ∈ origin U U 0 :=
    minimal_d (point_minimal hb h) (point_minimal hb h) (n:=(-1)) w
  rw [hw'] at org
  have eq := (PointRecovery.Fibre.identity U).symm.trans
    (PointRecovery.Fibre.read_of_origin (U:=U) (V:=U) (n:=0) (idMap U) org)
  let i : U.frame.idx := DiagonalExterior.vacuum (Fintype.card I)
  have bad : (1 : k) = 0 := (Matrix.one_apply_eq i).symm.trans
    ((congrFun (congrFun eq i) i).trans (Matrix.zero_apply i i))
  exact one_ne_zero bad

#print axioms alive
end FibreSize
end HigherReconstruction.PointRecovery
end
