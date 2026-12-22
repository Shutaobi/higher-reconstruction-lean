import HigherReconstruction.HHBarCharDGCornerIso
import HigherReconstruction.DiagonalTransportTower

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

namespace Arrows
variable {D : DiagonalDGA.Algebra.{u,v} k}
    (f : Morphism (RingHom.id k) B C) (g : Morphism (RingHom.id k) C D)

def bare : Chain B.c C.c where
  app n := {
    toFun := f.f.app n
    map_add' := (f.f.app n).map_add
    map_smul' a x := (f.f.app n).map_smul a x }
  comm := f.f.comm

def thenMap : Morphism (RingHom.id k) B D where
  f := g.f.comp (bare f)
  one := by
    change g.f.app 0 (f.f.app 0 B.u) = D.u
    rw [f.one,g.one]
  mul := by
    intro i j n e x y
    change g.f.app n (f.f.app n (B.m e x y)) =
      D.m e (g.f.app i (f.f.app i x)) (g.f.app j (f.f.app j y))
    rw [f.mul,g.mul]

theorem compose (q : Quasi f.f) (p : Quasi g.f) : Quasi (thenMap f g).f := by
  have h : Quasi (bare f) := ⟨q.lift,q.detect⟩
  exact p.comp h

#print axioms thenMap
#print axioms compose
end Arrows


end HigherReconstruction.Characteristic.Corner
