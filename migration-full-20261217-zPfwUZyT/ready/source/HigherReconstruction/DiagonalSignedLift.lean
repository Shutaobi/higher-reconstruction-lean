import HigherReconstruction.DiagonalSignedGraded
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
namespace Graded
variable (G : Graded P)

def fromBar (p : ℤ) : D.bar.cycles p →ₗ[k] P.groups.X p where
  toFun x := G.classOf p (toWalk N x)
  map_add' a b := G.add p _ _ _ (fun {_ _ _} => walk_add N a b)
  map_smul' a b := G.smul p a _ _ (fun {_ _ _} => walk_smul N a b)

theorem sameClass (x y : D.bar.cycles p) :
    fromBar N G p x = fromBar N G p y ↔ D.bar.cls p x = D.bar.cls p y := by
  have h (x : D.bar.cycles p) : toBar N (toWalk N x) = x := (cycles N p).right_inv x
  change G.classOf p _ = G.classOf p _ ↔ _
  rw [G.exactness,← quotient_iff N,h,h]

def lift (p : ℤ) : D.bar.HH p →ₗ[k] P.groups.X p where
  toFun := Quotient.lift (fromBar N G p) (fun _ _ e => (sameClass N G _ _).mpr (Quotient.sound e))
  map_add' a b := by
    obtain ⟨a,rfl⟩ := D.bar.cls_surjective p a
    obtain ⟨b,rfl⟩ := D.bar.cls_surjective p b
    exact map_add (fromBar N G p) a b
  map_smul' a b := by
    obtain ⟨b,rfl⟩ := D.bar.cls_surjective p b
    exact map_smul (fromBar N G p) a b

theorem lift_cls (x : D.bar.cycles p) :
    lift N G p (D.bar.cls p x) = G.classOf p (toWalk N x) := rfl

theorem lift_bar (c : Walk.Cycle B (p+1)) :
    lift N G p (D.bar.cls p (toBar N c)) = G.classOf p c := by
  rw [lift_cls, show toWalk N (toBar N c) = c from (cycles N p).left_inv c]

theorem bij (p : ℤ) : Function.Bijective (lift N G p) := by
  constructor
  · intro a b
    obtain ⟨a,rfl⟩ := D.bar.cls_surjective p a
    obtain ⟨b,rfl⟩ := D.bar.cls_surjective p b
    exact (sameClass N G a b).mp
  · intro z
    obtain ⟨c,rfl⟩ := G.onto p z
    exact ⟨_,lift_bar N G c⟩

def side (p : ℤ) : P.groups.X p ≃ₗ[k] D.bar.HH p :=
  (LinearEquiv.ofBijective (lift N G p) (bij N G p)).symm

theorem side_cls (c : Walk.Cycle B (p+1)) :
    side N G p (G.classOf p c) = D.bar.cls p (toBar N c) :=
  (side N G p).apply_eq_iff_eq_symm_apply.mpr (lift_bar N G c).symm

theorem side_zero (c : Walk.Cycle B 0) :
    side N G (-1) (P.cls c) = D.bar.cls (-1) (MonoObject.symbolAt N c) := by
  rw [← G.zero,side_cls,same_symbol]

#print axioms sameClass
#print axioms side
#print axioms side_zero

end Graded
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
