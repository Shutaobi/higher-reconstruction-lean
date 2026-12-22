import HigherReconstruction.DiagonalTransportTower

/-!
# Homotopy limits preserve arbitrary stagewise quasi-isomorphisms

A square of towers need not be surjective in any single degree. Product
cohomology and the shifted mapping-fiber comparison are proved directly,
then used to isolate the remaining dg Yoneda and stable Čech interfaces.
-/

namespace HigherReconstruction.DiagonalTower
noncomputable section
universe u v
variable {Λ : Type u} [CommRing Λ]
    {D E F : Cochain.{u,v} Λ} {T U : Tower.{u,v} Λ}

theorem Quasi.cancel {f : Chain D E} {g : Chain E F} (hg : Quasi g)
    (h : Quasi (g.comp f)) : Quasi f := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,w,hw⟩ := h.lift n (g.app (n+1) y) (by rw [g.comm,hy,map_zero])
    have hd : E.d (n+1) (y - f.app (n+1) x) = 0 := by
      rw [map_sub,hy,f.comm,hx,map_zero,sub_zero]
    obtain ⟨u,hu⟩ := hg.detect n _ hd ⟨w, by
      rw [map_sub, eq_sub_iff_add_eq, add_comm (F.d n w)]
      exact hw⟩
    exact ⟨x,hx,u,by rw [hu, add_sub_cancel]⟩
  · rintro n x hx ⟨w,hw⟩
    exact h.detect n x hx ⟨g.app n w, by rw [g.comm,hw]; rfl⟩

theorem Quasi.congr {f g : Chain D E} (hf : Quasi f) (h : ∀ n x, f.app n x = g.app n x) :
    Quasi g := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,w,hw⟩ := hf.lift n y hy
    exact ⟨x,hx,w,by rw [← h,hw]⟩
  · intro n x hx hw
    exact hf.detect n x hx (by rw [h]; exact hw)

theorem Ladder.product_quasi (p : Ladder T U) (h : ∀ r, Quasi (p.leg r)) : Quasi p.product := by
  constructor
  · intro n y hy
    choose x hx w hw using fun r => (h r).lift n (y r) (congrFun hy r)
    exact ⟨x,funext hx,w,funext hw⟩
  · rintro n x hx ⟨w,hw⟩
    choose a ha using fun r => (h r).detect n (x r) (congrFun hx r) ⟨w r,congrFun hw r⟩
    exact ⟨a,funext ha⟩

theorem fiberMap_quasi {p : Chain D E} (hp : Quasi p)
    {f : Chain D D} {g : Chain E E}
    (sq : ∀ n x, g.app n (p.app n x) = p.app n (f.app n x)) :
    Quasi (fiberMap p f g sq) := by
  constructor
  · intro n z hz
    have hx : E.d (n+1+1) z.1 = 0 := congrArg Prod.fst hz
    have he : g.app (n+1+1) z.1 = E.d (n+1) z.2 := sub_eq_zero.mp (congrArg Prod.snd hz)
    obtain ⟨a,ha,w,hw⟩ := hp.lift (n+1) z.1 hx
    have hab : E.d (n+1) (z.2 - g.app (n+1) w) = p.app (n+1+1) (f.app (n+1+1) a) := by
      rw [map_sub, g.comm, ← he, ← hw, map_add, add_sub_cancel_right, sq]
    obtain ⟨b,hb⟩ := hp.detect (n+1) (f.app (n+1+1) a)
      (by rw [f.comm,ha,map_zero]) ⟨_,hab⟩
    have hc : E.d (n+1) (z.2 - g.app (n+1) w - p.app (n+1) b) = 0 := by
      rw [map_sub, hab, p.comm, hb, sub_self]
    obtain ⟨c,hd,l,hl⟩ := hp.lift n _ hc
    refine ⟨(a,b+c), Prod.ext ha ?_, (w,-l), Prod.ext hw ?_⟩
    · change f.app (n+1+1) a - D.d (n+1) (b+c) = 0
      rw [map_add, hb, hd, add_zero, sub_self]
    · change p.app (n+1) (b+c) + (g.app (n+1) w - E.d n (-l)) = z.2
      rw [map_add, map_neg, sub_neg_eq_add]
      calc
        _ = (p.app (n+1) c + E.d n l) + p.app (n+1) b + g.app (n+1) w := by abel
        _ = _ := by rw [hl, sub_add_cancel, sub_add_cancel]
  · rintro n z hz ⟨y,hy⟩
    have ha : D.d (n+1+1) z.1 = 0 := congrArg Prod.fst hz
    have hb : f.app (n+1+1) z.1 = D.d (n+1) z.2 := sub_eq_zero.mp (congrArg Prod.snd hz)
    have hw : E.d (n+1) y.1 = p.app (n+1+1) z.1 := congrArg Prod.fst hy
    have hv : g.app (n+1) y.1 - E.d n y.2 = p.app (n+1) z.2 := congrArg Prod.snd hy
    obtain ⟨t,ht⟩ := hp.detect (n+1) z.1 ha ⟨_,hw⟩
    obtain ⟨c,hc,l,hl⟩ := hp.lift n (y.1 - p.app (n+1) t)
      (by rw [map_sub,hw,p.comm,ht,sub_self])
    have htc : D.d (n+1) (t+c) = z.1 := by rw [map_add,ht,hc,add_zero]
    have hptc : p.app (n+1) (t+c) = y.1 - E.d n l := by
      rw [map_add, eq_sub_iff_add_eq, add_assoc, hl, add_sub_cancel]
    have hdc : D.d (n+1) (f.app (n+1) (t+c) - z.2) = 0 := by
      rw [map_sub,f.comm,htc,hb,sub_self]
    obtain ⟨e,he⟩ := hp.detect n _ hdc ⟨y.2 - g.app n l, by
      rw [map_sub, g.comm, map_sub, ← sq, hptc, ← hv, map_sub]
      abel⟩
    refine ⟨(t+c,e), Prod.ext htc ?_⟩
    change f.app (n+1) (t+c) - D.d n e = z.2
    rw [he,sub_sub_cancel]

theorem Ladder.holim_quasi (p : Ladder T U) (h : ∀ r, Quasi (p.leg r)) : Quasi p.holim :=
  fiberMap_quasi (p.product_quasi h) p.square

#print axioms Quasi.cancel
#print axioms fiberMap_quasi
#print axioms Ladder.holim_quasi

end
end HigherReconstruction.DiagonalTower

