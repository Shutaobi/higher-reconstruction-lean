import HigherReconstruction.DiagonalBRTVDerivative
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

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

namespace Test
variable {c c' : L.Test X Y Z} (b : (L.hom Y Z).X (-1)) (l : (L.hom X Z).X (-2))

theorem row (ef : c'.f = c.f)
    (ei : c.i.val + d₁ (L.hom Y Z) b = c'.i.val)
    (eh : c.h + (L.m (add_zero (-1)) b c.f.val + d₂ (L.hom X Z) l) = c'.h) :
    c'.represents ↔ c.represents := by
  rcases c with ⟨f,i,h,dh⟩
  rcases c' with ⟨f',i',h',dh'⟩
  change f'=f at ef
  subst f'
  change i.val + d₁ (L.hom Y Z) b = i'.val at ei
  change h + (L.m (add_zero (-1)) b f.val + d₂ (L.hom X Z) l) = h' at eh
  apply forall_congr'
  intro T
  apply equal_on_cycles
  rintro n ⟨u,v⟩ hx
  have hu : (L.hom T Y).d (n+1) u + L.m (zero_add (n+1+1)) f.val v = 0 :=
    congrArg Prod.fst hx
  have hv : (L.hom T X).d (n+1+1) v = 0 := neg_eq_zero.mp (congrArg Prod.snd hx)
  refine ⟨_,(row_closed f b l n u v hu hv).trans ?_⟩
  change _ = (L.m (zero_add (n+1)) i'.val u +
    L.m (show -1+(n+1+1)=n+1 by omega) h' v) -
    (L.m (zero_add (n+1)) i.val u +
    L.m (show -1+(n+1+1)=n+1 by omega) h v)
  rw [← ei,← eh]
  simp only [map_add,LinearMap.add_apply]
  abel

#print axioms row
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
