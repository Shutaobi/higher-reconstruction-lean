import HigherReconstruction.DiagonalBRTVSquare
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace ConeTransport
variable {D E : Cochain.{u,v} k}

theorem strictIso (f : Chain D E) (h : ∀ n, Function.Bijective (f.app n)) : Quasi f := by
  constructor
  · intro n y hy
    obtain ⟨x,rfl⟩ := (h (n+1)).surjective y
    refine ⟨x,(h _).injective ?_,0,by rw [map_zero,add_zero]⟩
    rw [← f.comm,hy,map_zero]
  · rintro n x _ ⟨w,hw⟩
    obtain ⟨z,rfl⟩ := (h n).surjective w
    exact ⟨z,(h _).injective ((f.comm n z).symm.trans hw)⟩

/-- Lift a prescribed null-homotopy up to a boundary. The exact
differential of the lift is fixed, not just its cohomology class. -/
theorem primitive (f : Chain D E) (p : Quasi f) (n : ℤ)
    {x : D.X (n+1+1)} (dx : D.d (n+1+1) x = 0)
    {t : E.X (n+1)} (ht : E.d (n+1) t = f.app (n+1+1) x) :
    ∃ z, D.d (n+1) z = x ∧ ∃ l, f.app (n+1) z + E.d n l = t := by
  obtain ⟨a,ha⟩ := p.detect (n+1) x dx ⟨t,ht⟩
  obtain ⟨b,hb,l,hl⟩ := p.lift n (t-f.app (n+1) a) (by rw [map_sub,ht,f.comm,ha,sub_self])
  exact ⟨a+b,by rw [map_add,ha,hb,add_zero],l,by rw [map_add,add_assoc,hl,add_sub_cancel]⟩

#print axioms strictIso
#print axioms primitive
end ConeTransport

end HigherReconstruction.PointRecovery.Morita
end
