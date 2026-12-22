import HigherReconstruction.DiagonalSignedLift
import HigherReconstruction.DiagonalSignedCommutator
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

/-- The standard Gerstenhaber convention on Walk, not an equation
with a different graded Lie model or assumption about any basis. -/
def Gerstenhaber : Prop :=
  ∀ (p q : ℤ) (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1))
      (e : Walk.Cycle B (p+q+1)),
    (∀ {x y n} (w : Walk B x y) (h : w.deg+(p+q+1)=n),
        e.terms w h = Walk.commutator c.terms d.terms w h) →
      G.classOf (p+q) e = P.groups.bracket p q (G.classOf p c) (G.classOf q d)

theorem side_lie (h : G.Gerstenhaber) (p q : ℤ) (x : P.groups.X p) (y : P.groups.X q) :
    side N G (p+q) (P.groups.bracket p q x y) =
      D.bar.bracket p q (side N G p x) (side N G q y) := by
  obtain ⟨c,rfl⟩ := G.onto p x
  obtain ⟨d,rfl⟩ := G.onto q y
  let z := D.bar.chainBracket p q (toBar N c) (toBar N d)
  have eq : toBar N (toWalk N z) = z := (cycles N (p+q)).right_inv _
  rw [← h p q c d (toWalk N z) (fun {_ _ _} => explicit_commutator N c d),
      side_cls,side_cls,side_cls,eq,D.bar.bracket_mk]

def coordinates (h : G.Gerstenhaber) : MonoObject.Coordinates P N where
  side := side N G
  unit := G.unit
  lie := side_lie N G h
  quotient := side_zero N G

#print axioms side_lie
#print axioms coordinates

end Graded
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
