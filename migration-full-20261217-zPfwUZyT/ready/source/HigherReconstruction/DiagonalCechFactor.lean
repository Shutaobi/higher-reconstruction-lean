import HigherReconstruction.DiagonalCechTelescope

/-!
# A dual Koszul factor and multiplication homotopies on its product

One factor introduces a new generator of degree +1. Its underlying
cochain terms are renumbered by one, as in DiagonalTower.fiber. The
transition from i to j scales the new-generator column by c^(j−i).
-/

namespace HigherReconstruction.DiagonalCech
noncomputable section
open DiagonalTower
universe u v

variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ}

def scale (D : Cochain.{u,v} Λ) (c : Λ) : Chain D D where
  app _ := c • LinearMap.id
  comm n x := map_smul (D.d n) c x

abbrev factor (D : Cochain.{u,v} Λ) (a : Λ) := fiber (scale D a)

def along (f : Chain D E) (a b c : Λ) (h : b = c*a) : Chain (factor D a) (factor E b) where
  app n := ((f.app (n+1)).comp (LinearMap.fst _ _ _)).prod
    (c • (f.app n).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · exact f.comm _ _
    · change b • f.app (n+1) x.1 - E.d n (c • f.app n x.2) =
        c • f.app (n+1) (a • x.1 - D.d n x.2)
      rw [map_sub,map_smul,map_smul,h,mul_smul,smul_sub,f.comm]

structure NullAction (D : Cochain.{u,v} Λ) (c : Λ) where
  H : ∀ n, D.X (n+1) →ₗ[Λ] D.X n
  eqn : ∀ n x, D.d n (H n x) + H (n+1) (D.d (n+1) x) = c • x

variable {c : Λ}

def NullAction.lift (H : NullAction D c) (a : Λ) : NullAction (factor D a) c where
  H n := ((H.H (n+1)).comp (LinearMap.fst _ _ _)).prod
    (-((H.H n).comp (LinearMap.snd _ _ _)))
  eqn n x := by
    apply Prod.ext
    · exact H.eqn (n+1) x.1
    · change (a • H.H (n+1) x.1 - D.d n (-H.H n x.2)) +
        -H.H (n+1) (a • x.1 - D.d (n+1) x.2) = c • x.2
      rw [map_neg,map_sub,map_smul,← H.eqn n x.2]
      abel

theorem NullAction.primitive (H : NullAction D c) (n : ℤ) (x : D.X (n+1)) (hx : D.d (n+1) x = 0) :
    D.d n (H.H n x) = c • x := by
  have h := H.eqn n x
  rw [hx,map_zero,add_zero] at h
  exact h

theorem power_move (c : Λ) (i j : ℕ) (h : i ≤ j) :
    c^(j+1) = c^(j-i)*c^(i+1) := by
  rw [← pow_add,show j-i+(i+1)=j+1 by omega]

def Seq.attach (T : Seq.{u,v} Λ) (c : Λ) : Seq.{u,v} Λ where
  stage i := factor (T.stage i) (c^(i+1))
  move i j h := along (T.move i j h) _ _ _ (power_move c i j h)
  refl i n x := by
    apply Prod.ext
    · exact T.refl _ _ _
    · change c^(i-i) • (T.move i i le_rfl).app n x.2 = x.2
      rw [Nat.sub_self,pow_zero,one_smul,T.refl]
  trans i j k h g n x := by
    apply Prod.ext
    · exact T.trans _ _ _ h g _ _
    · change c^(k-j) • (T.move j k g).app n (c^(j-i) • (T.move i j h).app n x.2) =
        c^(k-i) • (T.move i k _).app n x.2
      rw [map_smul,T.trans,← mul_smul,← pow_add,show k-j+(j-i)=k-i by omega]

variable {T : Seq.{u,v} Λ}

def Projection.attach (p : Projection T E) (c : Λ) : Projection (T.attach c) (tail E) where
  leg i := {
    app := fun n => ((p.leg i).app (n+1)).comp (LinearMap.fst _ _ _)
    comm := fun n x => (p.leg i).comm (n+1) x.1
  }
  compatible i j h n x := p.compatible i j h (n+1) x.1

theorem Projection.attach_onto (p : Projection T E) (c : Λ)
    (h : ∀ n, Function.Surjective ((p.leg 0).app n)) :
    ∀ n, Function.Surjective (((p.attach c).leg 0).app n) := by
  intro n x
  obtain ⟨y, hy⟩ := h (n+1) x
  exact ⟨(y,0),hy⟩

#print axioms NullAction.lift
#print axioms Seq.attach
#print axioms Projection.attach_onto
end
end HigherReconstruction.DiagonalCech

