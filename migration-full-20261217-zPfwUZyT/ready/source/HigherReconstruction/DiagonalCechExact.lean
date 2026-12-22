import HigherReconstruction.DiagonalCechFactor

/-!
# Eventual acyclicity of the augmentation kernel of the dual Koszul system

After one kills the old-coordinate defect at stage j, the remaining
cycle has only a shifted component. The very next arrow multiplies
that component by c. The given homotopy now supplies a primitive.
No individual stage is incorrectly asserted to be a resolution of E.
-/

namespace HigherReconstruction.DiagonalCech
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {E : Cochain.{u,v} Λ} {T : Seq.{u,v} Λ}
    (p : Projection T E) (c : Λ)

theorem shifted_kill (j : ℕ) (n : ℤ)
    (z : ((T.attach c).stage j).X (n+1)) (hz : ((T.attach c).stage j).d (n+1) z = 0)
    (hx : z.1 = 0) (H : NullAction (T.stage (j+1)) c) :
    ∃ b, ((T.attach c).stage (j+1)).d n b =
      ((T.attach c).move j (j+1) (Nat.le_succ _)).app (n+1) z ∧
      ((p.attach c).leg (j+1)).app n b = 0 := by
  have hy : c^(j+1) • z.1 - (T.stage j).d (n+1) z.2 = 0 := congrArg Prod.snd hz
  rw [hx,smul_zero,zero_sub,neg_eq_zero] at hy
  let t := T.move j (j+1) (Nat.le_succ _)
  let y := t.app (n+1) z.2
  have hc : (T.stage (j+1)).d (n+1) y = 0 := by
    change (T.stage (j+1)).d (n+1) (t.app (n+1) z.2) = 0
    rw [t.comm,hy,map_zero]
  refine ⟨(0,-H.H n y), Prod.ext ?_ ?_, map_zero ((p.leg (j+1)).app (n+1))⟩
  · change (T.stage (j+1)).d (n+1) 0 = t.app (n+1+1) z.1
    rw [hx,map_zero,map_zero]
  · change c^(j+1+1) • (0 : (T.stage (j+1)).X (n+1)) -
      (T.stage (j+1)).d n (-H.H n y) = c^(j+1-j) • y
    rw [smul_zero,map_neg,zero_sub,neg_neg,H.primitive n y hc,Nat.add_sub_cancel_left,pow_one]

theorem attach_exact (hp : p.EventuallyExact)
    (H : ∀ j, NullAction (T.stage j) c) : (p.attach c).EventuallyExact := by
  intro i n x hx h0
  obtain ⟨j,hij,a,ha,ha0⟩ := hp i (n+1) x.1 (congrArg Prod.fst hx) h0
  let T' := T.attach c
  let t := T'.move i j hij
  let u : (T'.stage j).X n := (a,0)
  let z := t.app (n+1) x - (T'.stage j).d n u
  have hz : (T'.stage j).d (n+1) z = 0 := by
    unfold z
    rw [map_sub,t.comm,hx,map_zero,(T'.stage j).dd,sub_zero]
  have h1 : z.1 = 0 := by
    change (T.move i j hij).app (n+1+1) x.1 - (T.stage j).d (n+1) a = 0
    rw [ha,sub_self]
  obtain ⟨b,hb,hb0⟩ := shifted_kill p c j n z hz h1 (H (j+1))
  let t' := T'.move j (j+1) (Nat.le_succ j)
  refine ⟨j+1,hij.trans (Nat.le_succ j),t'.app n u+b,?_,?_⟩
  · change (T'.stage (j+1)).d n (t'.app n u+b) = _
    have hb' : (T'.stage (j+1)).d n b = t'.app (n+1) (t.app (n+1) x - (T'.stage j).d n u) := hb
    rw [map_add,t'.comm,hb',map_sub,add_sub_cancel]
    exact T'.trans i j (j+1) hij (Nat.le_succ _) _ _
  · have hu : ((p.attach c).leg j).app n u = 0 := ha0
    rw [map_add,hb0,add_zero]
    exact ((p.attach c).compatible j (j+1) (Nat.le_succ j) n u).trans hu

#print axioms shifted_kill
#print axioms attach_exact
end
end HigherReconstruction.DiagonalCech

