import HigherReconstruction.DiagonalEnhancementConjugation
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
namespace QuasiEquivalence
variable (F : QuasiEquivalence C D)

abbrev choose (y : D.Obj) : C.Obj := (F.dense y).choose
def matching (y : D.Obj) : D.dg.Match (F.obj (F.choose y)) y :=
  (F.dense y).choose_spec.some

def extendCenter (z : C.dg.Center) : D.dg.Center where
  val y := F.imageAt z (F.matching y)
  natural {x y} := F.image_natural z (F.matching x) (F.matching y)

theorem restrict_extend (z : C.dg.Center) : F.restrictCenter (F.extendCenter z) = z := by
  apply Table.Center.ext
  intro i
  apply (F.mapH i i).injective
  rw [F.on_image]
  exact F.image_eq z (F.matching (F.obj i))

theorem extend_restrict (z : D.dg.Center) : F.extendCenter (F.restrictCenter z) = z := by
  apply Table.Center.ext
  intro i
  change F.imageAt (F.restrictCenter z) (F.matching i) = z.val i
  rw [Table.Embedding.imageAt,F.on_image,← z.conjugate]

/-- The action on the ordinary center obtained directly from a dg functor. -/
def center : D.dg.Center ≃ C.dg.Center where
  toFun := F.restrictCenter
  invFun := F.extendCenter
  left_inv := F.extend_restrict
  right_inv := F.restrict_extend

theorem center_zero (z : D.dg.Center) {x : C.Obj} {y : D.Obj}
    (m : D.dg.Match (F.obj x) y) : (F.center z).val x = 0 ↔ z.val y = 0 := by
  have e : F.mapH x x ((F.center z).val x) = z.val (F.obj x) := F.on_image z x
  rw [← (F.mapH x x).map_eq_zero_iff, e]
  exact ⟨z.vanishes m,z.vanishes m.rev⟩

#print axioms center
#print axioms center_zero
end QuasiEquivalence
end HigherReconstruction.PointRecovery.Morita
end
