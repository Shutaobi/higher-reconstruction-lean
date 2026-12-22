import HigherReconstruction.DiagonalBRTVPreCone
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
variable {W : S}

private theorem bij {A B C : Type v} (p : A → B) (q : A → C) (f : B → C)
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (h : ∀ b, ∃ a, p a=b ∧ q a = f b) : Function.Bijective f := by
  constructor
  · intro b b' e
    obtain ⟨a,rfl,u⟩ := h b
    obtain ⟨a',rfl,u'⟩ := h b'
    exact congrArg p (hq.injective (u.trans (e.trans u'.symm)))
  · intro c
    obtain ⟨a,rfl⟩ := hq.surjective c
    obtain ⟨a',e,t⟩ := h (p a)
    obtain rfl := hp.injective e
    exact ⟨_,t.symm⟩

/-- Comparison out of a represented cone to a candidate cone over
the same map. It is a quasi-isomorphism on every test object at
which the candidate is known to satisfy the comparison. -/
theorem compare (c : L.Test X Y Z) (t : L.Test X Y W) (e : t.f=c.f) (hc : c.represents) :
    ∃ a : L.ZMap Z W 0, ∀ T, Quasi (t.check T) → Quasi (post T a) := by
  rcases t with ⟨f,i,h,d⟩
  change f=c.f at e
  subst f
  let t : L.Test X Y W := ⟨c.f,i,h,d⟩
  obtain ⟨w,hw⟩ := (onH_bij _ (hc Z) 0).surjective (L.ident Z)
  obtain ⟨w,rfl⟩ := (exacts _ _).mkQ_surjective w
  have ew : degreeZero (onCycles (c.check Z) 0 w) = L.ident Z := hw
  refine ⟨onCycles (t.check Z) 0 w,?_⟩
  intro T ht
  apply quasi_of_bij
  intro n
  refine bij (onH (c.check T) n) (onH (t.check T) n) _
    (onH_bij _ (hc T) n) (onH_bij _ ht n) ?_
  intro b
  obtain ⟨g,rfl⟩ := (exacts _ _).mkQ_surjective b
  refine ⟨cls (ConeAt c.f T) n (pre c.f w g),?_,?_⟩
  · rw [c.preH,ew,(unitH _).1]
  · rw [postH];exact t.preH w g

#print axioms compare
end Test
end Table
end HigherReconstruction.PointRecovery.Morita
end
