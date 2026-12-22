import HigherReconstruction.DiagonalRightProbe

/-! Same frozen proofs, now without a small object universe.


# Explicit right-linear graded maps and their commutator

Maps of degree n carry degree q to t=n+q. Redundant indices with equality
proofs avoid dependent transports in the action and Leibniz laws. The
right-linearity convention has no extra sign; it is the convention for
postcomposition of homogeneous maps on the left.
-/

namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P : ModuleR Q}

abbrev Family (M N : ModuleR Q) (n : ℤ) :=
  ∀ (X : Q.Obj) (q t : ℤ), PLift (n+q=t) → ((M.c X).X q →ₗ[Λ] (N.c X).X t)

def Respects {n : ℤ} (f : Family M N n) : Prop :=
  ∀ {X Y : Q.Obj} {q r s t m : ℤ} (a : q+r=s) (b : n+q=t) (c : n+s=m) (e : t+r=m)
    (g : (Q.arrows X Y).X r) (x : (M.c Y).X q),
    f X s m ⟨c⟩ (M.act q r s a g x) = N.act t r m e g (f Y q t ⟨b⟩ x)

def graded (M N : ModuleR Q) (n : ℤ) : Submodule Λ (Family M N n) where
  carrier := { f | Respects f }
  zero_mem' := by
    intro X Y q r s t m a b c e g x
    exact (map_zero _).symm
  add_mem' := by
    intro f f' h h' X Y q r s t m a b c e g x
    exact (congrArg₂ (·+·) (h a b c e g x) (h' a b c e g x)).trans
      (map_add (N.act t r m e g) _ _).symm
  smul_mem' := by
    intro z f h X Y q r s t m a b c e g x
    exact (congrArg (z • ·) (h a b c e g x)).trans
      (map_smul (N.act t r m e g) z _).symm

def atD (C : Cochain.{u,v} Λ) (q t : ℤ) (e : q+1=t) : C.X q →ₗ[Λ] C.X t :=
  e ▸ C.d q

def delta {n : ℤ} (f : Family M N n) : Family M N (n+1) :=
  fun X q t w => let e := w.down; (atD (N.c X) (n+q) t (by omega)).comp (f X q (n+q) ⟨rfl⟩) -
    twist n ((f X (q+1) t ⟨by omega⟩).comp ((M.c X).d q))

theorem delta_apply {n : ℤ} (f : Family M N n) (X : Q.Obj)
    {q t : ℤ} (e : n+q=t) (x : (M.c X).X q) :
    delta f X q (t+1) ⟨shifted e⟩ x =
      (N.c X).d t (f X q t ⟨e⟩ x) - twist n (f X (q+1) (t+1) ⟨by omega⟩ ((M.c X).d q x)) := by
  subst t
  unfold delta twist
  split <;> rfl

theorem delta_linear {n : ℤ} (f : Family M N n) (h : Respects f) : Respects (delta f) := by
  intro X Y q r s t m a b c e g x
  obtain ⟨rfl⟩ : n+q+1=t := by omega
  obtain ⟨rfl⟩ : n+s+1=m := by omega
  rw [delta_apply f X rfl,delta_apply f Y rfl,h a rfl rfl (by omega),
    act_d,act_d,map_add,twist_map,h (t := n+q+1) (m := n+s+1) (shifted a) (by omega) (by omega) e,
    h (r := r+1) (m := n+s+1) (s := s+1) (by omega) (show n+q=n+q from rfl) (by omega) (by omega),map_sub,twist_map,twist_sum]
  unfold twist
  split <;> split <;> abel

#print axioms graded
#print axioms delta_apply
#print axioms delta_linear
end
end HigherReconstruction.DiagonalNativeSizedRight31
