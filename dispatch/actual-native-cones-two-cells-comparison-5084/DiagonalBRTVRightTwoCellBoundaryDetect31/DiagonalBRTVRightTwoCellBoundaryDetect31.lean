import HigherReconstruction.DiagonalTowerComplex

/-! A finite two-cell chain pair detects a genuine null-homotopy
under componentwise quasi-isomorphisms.  The second generator is
in degree −1 and its boundary is the old degree-zero generator
followed by the actual attaching map.  The sign of its homotopy
boundary is therefore plus, not minus. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ]
variable {P Q P' Q' : Cochain.{u,v} Λ}
variable {a : Chain P Q} {a' : Chain P' Q'}
variable {p : Chain P P'} {q : Chain Q Q'}

theorem twoCellBoundary_detect31
    (sq : ∀ n x, q.app n (a.app n x) = a'.app n (p.app n x))
    (hp : Quasi p) (hq : Quasi q)
    (x : P.X 0) (y : Q.X (-1))
    (hx : P.d 0 x = 0) (hy : Q.d (-1) y = a.app 0 x)
    (t : P'.X (-1)) (s : Q'.X (-2))
    (ht : P'.d (-1) t = p.app 0 x)
    (hs : Q'.d (-2) s + a'.app (-1) t = q.app (-1) y) :
    ∃ u : P.X (-1), ∃ v : Q.X (-2),
      P.d (-1) u = x ∧ Q.d (-2) v + a.app (-1) u = y := by
  obtain ⟨u,hu⟩ := hp.detect (-1) x hx ⟨t,ht⟩
  let z := t - p.app (-1) u
  have hz : P'.d (-1) z = 0 := by
    dsimp only [z]
    rw [map_sub,ht,p.comm,hu,sub_self]
  obtain ⟨w,hw,r,hr⟩ := hp.lift (-2) z hz
  have hu' : P.d (-1) (u+w) = x := by rw [map_add,hu,hw,add_zero]
  have hr' : P'.d (-2) r = t - p.app (-1) (u+w) := by
    calc
      P'.d (-2) r = (p.app (-1) w + P'.d (-2) r) - p.app (-1) w := by abel
      _ = z - p.app (-1) w := congrArg (fun a => a - p.app (-1) w) hr
      _ = t - p.app (-1) (u+w) := by rw [map_add]; abel
  let d := y - a.app (-1) (u+w)
  have hd : Q.d (-1) d = 0 := by
    dsimp only [d]
    rw [map_sub,hy,a.comm,hu',sub_self]
  have hqd : Q'.d (-2) (s+a'.app (-2) r) = q.app (-1) d := by
    calc
      Q'.d (-2) (s+a'.app (-2) r) =
          (Q'.d (-2) s + a'.app (-1) t) - a'.app (-1) (p.app (-1) (u+w)) := by
        rw [map_add,a'.comm,hr',map_sub]
        abel
      _ = q.app (-1) d := by
        dsimp only [d]
        rw [hs,map_sub,sq]
  obtain ⟨v,hv⟩ := hq.detect (-2) d hd ⟨s+a'.app (-2) r,hqd⟩
  refine ⟨u+w,v,hu',?_⟩
  dsimp only [d] at hv
  rw [hv,sub_add_cancel]

#print axioms twoCellBoundary_detect31
end HigherReconstruction.DiagonalTower
end
