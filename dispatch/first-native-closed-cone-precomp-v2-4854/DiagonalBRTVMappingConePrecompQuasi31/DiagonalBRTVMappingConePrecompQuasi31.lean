import HigherReconstruction.DiagonalAcyclic

/-! A genuine two-component mapping cone comparison: identity on
the target component and a quasi-isomorphism on the source
component. The signs are those of the original mappingCone. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower (Cochain Chain Quasi)
universe u v
variable {k : Type u} [CommRing k] {C D E : Cochain.{u,v} k}
variable (p : Chain C D) (f : Chain D E) (g : Chain C E)
variable (hg : ∀ n (x : C.X n), g.app n x = f.app n (p.app n x))

def conePrecompChain31 : Chain (mappingCone g) (mappingCone f) where
  app n := (LinearMap.fst _ _ _).prod ((p.app (n+1)).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · change E.d n x.1 + f.app (n+1) (p.app (n+1) x.2) = E.d n x.1 + g.app (n+1) x.2
      rw [hg]
    · change -D.d (n+1) (p.app (n+1) x.2) = p.app (n+1+1) (-(C.d (n+1) x.2))
      rw [p.comm,map_neg]

theorem conePrecompChain_quasi31 (hp : Quasi p) : Quasi (conePrecompChain31 p f g hg) := by
  constructor
  · intro n y hy
    have h₁ : E.d (n+1) y.1 + f.app (n+1+1) y.2 = 0 := congrArg Prod.fst hy
    obtain ⟨z,hz,w,hw⟩ := hp.lift (n+1) y.2 (neg_eq_zero.mp (congrArg Prod.snd hy))
    refine ⟨(y.1+f.app (n+1) w,z),Prod.ext ?_ ?_,(0,-w),Prod.ext ?_ ?_⟩
    · change E.d (n+1) (y.1+f.app (n+1) w) + g.app (n+1+1) z = 0
      rw [map_add,f.comm,hg,
        add_assoc (E.d (n+1) y.1) (f.app (n+1+1) (D.d (n+1) w)) (f.app (n+1+1) (p.app (n+1+1) z)),
        ← (f.app (n+1+1)).map_add (D.d (n+1) w) (p.app (n+1+1) z),
        add_comm (D.d (n+1) w) (p.app (n+1+1) z),hw]
      exact h₁
    · change -C.d (n+1+1) z = 0
      rw [hz,neg_zero]
    · change (y.1+f.app (n+1) w)+(E.d n 0+f.app (n+1) (-w))=y.1
      simp only [map_zero,zero_add,map_neg,add_neg_cancel_right]
    · change p.app (n+1+1) z + (-D.d (n+1) (-w)) = y.2
      rw [map_neg,neg_neg,hw]
  · intro n x hx
    rintro ⟨w,hw⟩
    have h₁ : E.d n w.1+f.app (n+1) w.2=x.1 := congrArg Prod.fst hw
    have h₂ : -D.d (n+1) w.2=p.app (n+1+1) x.2 := congrArg Prod.snd hw
    have hx' : C.d (n+1+1) x.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd hx)
    obtain ⟨z,hz⟩ := hp.detect (n+1) x.2 hx' ⟨-w.2,by rw [map_neg]; exact h₂⟩
    have hc : D.d (n+1) (w.2+p.app (n+1) z)=0 := by
      rw [map_add,p.comm,hz,← h₂,add_neg_cancel]
    obtain ⟨l,hl,v,hv⟩ := hp.lift n (w.2+p.app (n+1) z) hc
    have hr : D.d n v+p.app (n+1) (-z+l)=w.2 := by
      rw [map_add,map_neg]
      calc
        _ = (p.app (n+1) l+D.d n v)-p.app (n+1) z := by abel
        _ = _ := by rw [hv,add_sub_cancel_right]
    refine ⟨(w.1+f.app n v,-z+l),Prod.ext ?_ ?_⟩
    · change E.d n (w.1+f.app n v)+g.app (n+1) (-z+l)=x.1
      rw [map_add,f.comm,hg,add_assoc,← map_add,hr]
      exact h₁
    · change -C.d (n+1) (-z+l)=x.2
      rw [map_add,map_neg,hz,hl,add_zero,neg_neg]

#print axioms conePrecompChain31
#print axioms conePrecompChain_quasi31
end HigherReconstruction.DiagonalTriangle
end
