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

private theorem twoCellBoundary_raw31 (n : ℤ)
    (sq : ∀ n x, q.app n (a.app n x) = a'.app n (p.app n x))
    (hp : Quasi p) (hq : Quasi q)
    (x : P.X (n+1+1)) (y : Q.X (n+1))
    (hx : P.d (n+1+1) x = 0) (hy : Q.d (n+1) y = a.app (n+1+1) x)
    (t : P'.X (n+1)) (s : Q'.X n)
    (ht : P'.d (n+1) t = p.app (n+1+1) x)
    (hs : Q'.d n s + a'.app (n+1) t = q.app (n+1) y) :
    ∃ u : P.X (n+1), ∃ v : Q.X n,
      P.d (n+1) u = x ∧ Q.d n v + a.app (n+1) u = y := by
  obtain ⟨u,hu⟩ := hp.detect (n+1) x hx ⟨t,ht⟩
  let z := t - p.app (n+1) u
  have hz : P'.d (n+1) z = 0 := by
    dsimp only [z]
    rw [map_sub,ht,p.comm,hu,sub_self]
  obtain ⟨w,hw,r,hr⟩ := hp.lift n z hz
  have hu' : P.d (n+1) (u+w) = x := by rw [map_add,hu,hw,add_zero]
  have hr' : P'.d n r = t - p.app (n+1) (u+w) := by
    calc
      P'.d n r = (p.app (n+1) w + P'.d n r) - p.app (n+1) w := by abel
      _ = z - p.app (n+1) w := congrArg (fun b => b - p.app (n+1) w) hr
      _ = t - p.app (n+1) (u+w) := by dsimp only [z]; rw [map_add]; abel
  let d := y - a.app (n+1) (u+w)
  have hd : Q.d (n+1) d = 0 := by
    dsimp only [d]
    rw [map_sub,hy,a.comm,hu',sub_self]
  have hqd : Q'.d n (s+a'.app n r) = q.app (n+1) d := by
    calc
      Q'.d n (s+a'.app n r) =
          (Q'.d n s + a'.app (n+1) t) - a'.app (n+1) (p.app (n+1) (u+w)) := by
        rw [map_add,a'.comm,hr',map_sub]
        abel
      _ = q.app (n+1) d := by
        dsimp only [d]
        rw [hs,map_sub,sq]
  obtain ⟨v,hv⟩ := hq.detect n d hd ⟨s+a'.app n r,hqd⟩
  refine ⟨u+w,v,hu',?_⟩
  dsimp only [d] at hv
  rw [hv,sub_add_cancel]


/-- A differential with both endpoint indices displayed in its type. -/
def twoCellDAt31 (D : Cochain.{u,v} Λ) {i j : ℤ} (e : i+1=j) :
    D.X i →ₗ[Λ] D.X j := e ▸ D.d i

theorem twoCellBoundary_detectAt31 {i j k : ℤ}
    (e : i+1=j) (e' : j+1=k)
    (sq : ∀ n x, q.app n (a.app n x) = a'.app n (p.app n x))
    (hp : Quasi p) (hq : Quasi q)
    (x : P.X k) (y : Q.X j)
    (hx : P.d k x = 0) (hy : twoCellDAt31 Q e' y = a.app k x)
    (t : P'.X j) (s : Q'.X i)
    (ht : twoCellDAt31 P' e' t = p.app k x)
    (hs : twoCellDAt31 Q' e s + a'.app j t = q.app j y) :
    ∃ u : P.X j, ∃ v : Q.X i,
      twoCellDAt31 P e' u = x ∧ twoCellDAt31 Q e v + a.app j u = y := by
  subst k
  subst j
  exact twoCellBoundary_raw31 i sq hp hq x y hx hy t s ht hs

#print axioms twoCellDAt31
#print axioms twoCellBoundary_detectAt31
end HigherReconstruction.DiagonalTower
end
