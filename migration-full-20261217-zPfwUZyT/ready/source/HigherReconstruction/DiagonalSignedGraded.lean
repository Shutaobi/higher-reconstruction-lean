import HigherReconstruction.DiagonalSignedMono
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200

universe s
variable {P : Hoch.Model.{u,max u v,0,s} (Table.single U)}
open MonoObject (strictUnit)

/-- Ordinary one-object choice of quotient spaces and their universal
classes.  It mentions no homogeneous basis or dg algebra comparison;
in particular no relation to a coderivation cohomology group is input. -/
structure Graded (P : Hoch.Model.{u,max u v,0,s} (Table.single U)) where
  classOf : ∀ p : ℤ, Walk.Cycle (Table.single U) (p+1) → P.groups.X p
  zero : ∀ c, classOf (-1) (zeroUp c) = P.cls c
  unit : P.groups.one = P.cls (Walk.Cycle.fromCenter (strictUnit U))
  onto : ∀ p, Function.Surjective (classOf p)
  exactness : ∀ p c d, classOf p c = classOf p d ↔ Rel (p:=p) c d
  add : ∀ p c d e, (∀ {x y n} (w : Walk (Table.single U) x y) (h : w.deg+(p+1)=n),
      e.terms w h = c.terms w h + d.terms w h) → classOf p e = classOf p c + classOf p d
  smul : ∀ p (a : k) c d, (∀ {x y n} (w : Walk (Table.single U) x y) (h : w.deg+(p+1)=n),
      d.terms w h = a • c.terms w h) → classOf p d = a • classOf p c

theorem walk_add (a b : D.bar.cycles p) (w : Walk B x y) (e : w.deg+(p+1)=n) :
    (toWalk N (a+b)).terms w e = (toWalk N a).terms w e + (toWalk N b).terms w e := by
  apply N.injective
  rw [map_add,toWalk_reads N _ w e,toWalk_reads N a w e,toWalk_reads N b w e]
  change corestrict (a.val _ + b.val _) = _
  rw [map_add];rfl

theorem walk_smul (a : k) (b : D.bar.cycles p) (w : Walk B x y) (e : w.deg+(p+1)=n) :
    (toWalk N (a • b)).terms w e = a • (toWalk N b).terms w e := by
  apply N.injective
  rw [map_smul,toWalk_reads N _ w e,toWalk_reads N b w e]
  change corestrict (a • b.val _) = _
  rw [map_smul];rfl

#print axioms walk_add
#print axioms walk_smul

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
