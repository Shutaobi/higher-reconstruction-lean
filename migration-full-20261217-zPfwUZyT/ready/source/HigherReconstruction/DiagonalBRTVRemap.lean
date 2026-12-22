import HigherReconstruction.DiagonalAcyclic
import HigherReconstruction.DiagonalEnhancementAction
import HigherReconstruction.DiagonalHolimInvariance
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
variable {D E G H : Cochain.{u,v} k} (f : Chain D E) (g : Chain G H)
    (p : Chain D G) (q : Chain E H) (sq : ∀ n x, g.app n (p.app n x) = q.app n (f.app n x))

def remap (sq : ∀ n x, g.app n (p.app n x) = q.app n (f.app n x)) :
    Chain (mappingCone f) (mappingCone g) where
  app n := (q.app n).prodMap (p.app (n+1))
  comm n x := by
    apply Prod.ext
    · change H.d n (q.app n x.1) + g.app (n+1) (p.app (n+1) x.2) =
        q.app (n+1) (E.d n x.1 + f.app (n+1) x.2)
      rw [q.comm,sq,map_add]
    · change - G.d (n+1) (p.app (n+1) x.2) = p.app (n+1+1) (- D.d (n+1) x.2)
      rw [p.comm,map_neg]

/-- Filter the cone of this comparison by the two vertical cones.
We choose the primitive of the quotient term first, with the shift
sign built in, and solve the remaining component in the subcomplex. -/
theorem remap_quasi (hp : Quasi p) (hq : Quasi q) : Quasi (remap f g p q sq) := by
  apply quasi_of_acyclic
  rintro n ⟨⟨y,u⟩,a,b⟩ hz
  have h₀ : H.d (n+1) y + g.app (n+1+1) u + q.app (n+1+1) a = 0 :=
    congrArg (fun t => t.1.1) hz
  have h₁ : - G.d (n+1+1) u + p.app (n+1+1+1) b = 0 :=
    congrArg (fun t => t.1.2) hz
  have h₂ : E.d (n+1+1) a + f.app (n+1+1+1) b = 0 :=
    neg_eq_zero.mp (congrArg (fun t => t.2.1) hz)
  have h₃ : - D.d (n+1+1+1) b = 0 :=
    neg_eq_zero.mp (congrArg (fun t => t.2.2) hz)
  obtain ⟨⟨w,x⟩,hx⟩ := acyclic_cone p hp (n+1) (u,-b) (Prod.ext
    (by change G.d (n+1+1) u + p.app (n+1+1+1) (-b) = 0
        rw [map_neg,← sub_eq_add_neg,sub_eq_zero];exact (neg_add_eq_zero.mp h₁))
    (by change - D.d (n+1+1+1) (-b) = 0;rw [map_neg,neg_neg,neg_eq_zero.mp h₃]))
  have hw : G.d (n+1) w + p.app (n+1+1) x = u := congrArg Prod.fst hx
  have hb : D.d (n+1+1) x = b := neg_injective (congrArg Prod.snd hx)
  obtain ⟨⟨z,t⟩,ht⟩ := acyclic_cone q hq n (y+g.app (n+1) w,a+f.app (n+1+1) x) (Prod.ext
    (by change H.d (n+1) (y+g.app (n+1) w) + q.app (n+1+1) (a+f.app (n+1+1) x) = 0
        rw [map_add,g.comm,map_add,← sq]
        rw [← hw,map_add] at h₀
        abel_nf at h₀ ⊢; exact h₀)
    (by change - E.d (n+1+1) (a+f.app (n+1+1) x) = 0;rw [map_add,f.comm,hb,h₂,neg_zero]))
  have hy : H.d n z + q.app (n+1) t = y + g.app (n+1) w := congrArg Prod.fst ht
  have ha : - E.d (n+1) t = a+f.app (n+1+1) x := congrArg Prod.snd ht
  refine ⟨((z,-w),t,x),Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
  · change H.d n z + g.app (n+1) (-w) + q.app (n+1) t = y
    rw [map_neg,add_right_comm,hy]; abel
  · change -G.d (n+1) (-w) + p.app (n+1+1) x = u
    rw [map_neg,neg_neg,hw]
  · change -(E.d (n+1) t + f.app (n+1+1) x) = a
    rw [neg_add,ha]; abel
  · change - -D.d (n+1+1) x = b
    rw [neg_neg,hb]

#print axioms remap_quasi
end ConeTransport

end HigherReconstruction.PointRecovery.Morita
end
