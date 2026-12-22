import HigherReconstruction.DiagonalNilCenter
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


variable {C D : Category.{u,v,w} k}

theorem QuasiEquivalence.center_power (F : QuasiEquivalence C D)
    (x : D.dg.Center) (n : ℕ) : F.center (x.power n) = (F.center x).power n := by
  induction n with
  | zero =>
    apply Table.Center.ext
    intro i
    apply (F.mapH i i).injective
    exact (F.on_image _ i).trans (F.arrow.identity i).symm
  | succ n ih =>
    rw [Table.Center.power,Table.Center.power,← ih]
    apply Table.Center.ext
    intro i
    apply (F.mapH i i).injective
    have g := F.mapH_mul (U:=i) (V:=i) (W:=i)
      ((F.center (x.power n)).val i) ((F.center x).val i)
    exact (F.on_image _ i).trans (g.trans (congrArg₂ _ (F.on_image _ i)
      (F.on_image _ i))).symm

theorem Route.center_power (r : Route C D) (x : D.dg.Center) (n : ℕ) :
    r.center (x.power n) = (r.center x).power n := by
  induction r with
  | forward F => exact F.center_power _ _
  | symm F ih =>
    apply F.center.injective
    change F.center (F.center.symm _) = F.center ((F.center.symm x).power n)
    rw [ih,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  | trans F G ih jh => exact (congrArg F.center (jh x)).trans (ih (G.center x))

theorem Route.center_nil (r : Route C D) (z : D.dg.Center)
    {x : C.Obj} {y : D.Obj} (h : r.carries x y) :
    IsNilpotent ((r.center z).asRing x) ↔ IsNilpotent (z.asRing y) := by
  rw [Table.Center.nil_iff,Table.Center.nil_iff]
  apply exists_congr
  intro n
  rw [← r.center_power,r.center_zero _ h]

#print axioms Route.center_power
#print axioms Route.center_nil
end HigherReconstruction.PointRecovery.Morita
end
