import HigherReconstruction.DiagonalAcyclic

/-! Postcompose the target of a genuine mapping cone by a quasi.
The map of the original cones has diagonal columns (p, id);
both cohomological lift and detection use the same sign. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower (Cochain Chain Quasi)
universe u v
variable {k : Type u} [CommRing k] {C D E : Cochain.{u,v} k}
variable (p : Chain D E) (f : Chain C D) (g : Chain C E)
variable (hg : ∀ n (x : C.X n), g.app n x = p.app n (f.app n x))

def conePostcompChain31 : Chain (mappingCone f) (mappingCone g) where
  app n := ((p.app n).comp (LinearMap.fst _ _ _)).prod (LinearMap.snd _ _ _)
  comm n x := by
    apply Prod.ext
    · change E.d n (p.app n x.1) + g.app (n+1) x.2 = p.app (n+1) (D.d n x.1 + f.app (n+1) x.2)
      rw [map_add,p.comm,hg]
    · rfl

theorem conePostcompChain_quasi31 (hp : Quasi p) : Quasi (conePostcompChain31 p f g hg) := by
  constructor
  · intro n y hy
    have hY : E.d (n+1) y.1 + g.app (n+1+1) y.2 = 0 := congrArg Prod.fst hy
    have hC : C.d (n+1+1) y.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd hy)
    let t := f.app (n+1+1) y.2
    have ht : D.d (n+1+1) t = 0 := by
      change D.d (n+1+1) (f.app (n+1+1) y.2) = 0
      rw [f.comm,hC,map_zero]
    have hpT : p.app (n+1+1) t = E.d (n+1) (-y.1) := by
      calc
        _ = g.app (n+1+1) y.2 := (hg _ _).symm
        _ = (E.d (n+1) y.1 + g.app (n+1+1) y.2) - E.d (n+1) y.1 := by abel
        _ = _ := by rw [hY,zero_sub,map_neg]
    obtain ⟨v,hv⟩ := hp.detect (n+1) t ht ⟨-y.1,hpT.symm⟩
    have hy' : E.d (n+1) (y.1 + p.app (n+1) v) = 0 := by
      rw [map_add,p.comm,hv]
      exact ((congrArg (fun z => E.d (n+1) y.1 + z) (hg _ _)).symm).trans hY
    obtain ⟨b,hb,w,hw⟩ := hp.lift n (y.1+p.app (n+1) v) hy'
    refine ⟨(b-v,y.2),Prod.ext ?_ ?_,(w,0),Prod.ext ?_ ?_⟩
    · change D.d (n+1) (b-v) + t = 0
      rw [map_sub,hb,hv,zero_sub,neg_add_cancel]
    · change -C.d (n+1+1) y.2 = 0
      rw [hC,neg_zero]
    · change p.app (n+1) (b-v) + (E.d n w + g.app (n+1) 0) = y.1
      rw [map_sub,map_zero,add_zero]
      calc
        _ = (p.app (n+1) b + E.d n w) - p.app (n+1) v := by abel
        _ = _ := by rw [hw,add_sub_cancel_right]
    · change y.2 + (-C.d (n+1) 0) = y.2
      rw [map_zero,neg_zero,add_zero]
  · intro n x hx
    rintro ⟨w,hw⟩
    have h₁ : E.d n w.1 + g.app (n+1) w.2 = p.app (n+1) x.1 := congrArg Prod.fst hw
    have h₂ : -C.d (n+1) w.2 = x.2 := congrArg Prod.snd hw
    have hx₁ : D.d (n+1) x.1 + f.app (n+1+1) x.2 = 0 := congrArg Prod.fst hx
    let c := x.1 - f.app (n+1) w.2
    have hc : D.d (n+1) c = 0 := by
      change D.d (n+1) (x.1-f.app (n+1) w.2) = 0
      rw [map_sub,f.comm]
      have h : f.app (n+1+1) (C.d (n+1) w.2) = -f.app (n+1+1) x.2 := by
        rw [← h₂,map_neg,neg_neg]
      rw [h,sub_neg_eq_add]
      exact hx₁
    have ep : p.app (n+1) c = E.d n w.1 := by
      change p.app (n+1) (x.1-f.app (n+1) w.2) = E.d n w.1
      rw [map_sub,← hg,← h₁,add_sub_cancel_right]
    obtain ⟨v,hv⟩ := hp.detect n c hc ⟨w.1,ep.symm⟩
    refine ⟨(v,w.2),Prod.ext ?_ h₂⟩
    change D.d n v + f.app (n+1) w.2 = x.1
    rw [hv]
    exact sub_add_cancel _ _

#print axioms conePostcompChain31
#print axioms conePostcompChain_quasi31
end HigherReconstruction.DiagonalTriangle
end
