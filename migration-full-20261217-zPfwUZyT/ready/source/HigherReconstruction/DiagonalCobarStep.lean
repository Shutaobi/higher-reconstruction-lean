import HigherReconstruction.DiagonalSplitAction
import HigherReconstruction.DiagonalDesuspend

/-!
# The signed step of a cobar resolution

At every stage N is the desuspended cokernel. Its shift is built
into the module, so no boundedness or total-degree restriction on M
is required when the product is taken.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

structure Step (s : Injection M) (N : ModuleR Q) where
  raise : ∀ X n, (s.J.c X).X n →ₗ[Λ] (N.c X).X (n+1)
  lower : ∀ X n, (N.c X).X (n+1) →ₗ[Λ] (s.J.c X).X n
  natural : ∀ {X Z} {n q t : ℤ} (e : n+q=t) (g : (Q.arrows X Z).X q) x,
    raise X t (s.J.act n q t e g x) = N.act (n+1) q (t+1) (shifted e) g (raise Z n x)
  raise_d : ∀ X n z, (N.c X).d (n+1) (raise X n z) = -raise X (n+1) ((s.J.c X).d n z)
  lower_d : ∀ X n z, (s.J.c X).d n (lower X n z) = -lower X (n+1) ((N.c X).d (n+1) z)
  raise_i : ∀ X n x, raise X n ((s.i.atObj X).app n x) = 0
  raise_lower : ∀ X n x, raise X n (lower X n x) = x
  lower_raise : ∀ X n z, lower X n (raise X n z) =
    z - (s.i.atObj X).app n ((s.r X).app n z)

namespace Injection
variable (s : Injection M) (u : Up s.coker N)

def raised (X : Q.Obj) (n : ℤ) : (s.J.c X).X n →ₗ[Λ] (N.c X).X (n+1) :=
  (u.app X n).toLinearMap.comp (s.proj X n)

def lowered (X : Q.Obj) (n : ℤ) : (N.c X).X (n+1) →ₗ[Λ] (s.J.c X).X n :=
  (s.K X n).subtype.comp (u.app X n).symm.toLinearMap

theorem lowered_d (X : Q.Obj) (n : ℤ) (z : (N.c X).X (n+1)) :
    (s.J.c X).d n (s.lowered u X n z) = -s.lowered u X (n+1) ((N.c X).d (n+1) z) := by
  obtain ⟨x,rfl⟩ := (u.app X n).surjective z
  rw [u.comm,map_neg,neg_neg]
  change (s.J.c X).d n ((u.app X n).symm (u.app X n x)).val =
    ((u.app X (n+1)).symm (u.app X (n+1) ((s.coker.c X).d n x))).val
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

def step : Step s N where
  raise := s.raised u
  lower := s.lowered u
  natural {X Z} {n q t} e g x := by
    change u.app X t (s.proj X t (s.J.act n q t e g x)) = _
    rw [← s.act_proj]
    exact u.natural e g (s.proj Z n x)
  raise_d X n z := by
    change (N.c X).d (n+1) (u.app X n (s.proj X n z)) =
      -u.app X (n+1) (s.proj X (n+1) ((s.J.c X).d n z))
    rw [u.comm,← s.d_proj]
    rfl
  lower_d := s.lowered_d u
  raise_i X n x := by
    change u.app X n (s.proj X n ((s.i.atObj X).app n x)) = 0
    rw [s.proj_i,map_zero]
  raise_lower X n x := by
    change u.app X n (s.proj X n ((u.app X n).symm x).val) = _
    rw [s.proj_val,LinearEquiv.apply_symm_apply]
  lower_raise X n z := by
    change ((u.app X n).symm (u.app X n (s.proj X n z))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

def advance : Step s (Lower.module s.coker) := s.step (Lower.iso s.coker)

#print axioms lowered_d
#print axioms advance
end Injection
end
end HigherReconstruction.DiagonalEnriched
