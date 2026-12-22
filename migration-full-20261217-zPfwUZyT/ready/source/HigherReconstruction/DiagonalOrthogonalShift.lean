import HigherReconstruction.DiagonalOrthogonal
import HigherReconstruction.DiagonalEnrichedBoundaries

/-! # Orthogonality respects inverse homogeneous shifts -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}


theorem Orthogonal.retract {a b : ℤ} (h : Orthogonal Y N)
    (f : (maps M N).X a) (g : (maps N M).X b) (e : b+a=0)
    (hf : (maps M N).d a f = 0) (hg : (maps N M).d b g = 0)
    (r : times e g f = one M) : Orthogonal Y M := by
  intro J hj n z hz
  have h₀ : times (show n+1+b=n+b+1 by omega) z g ∈ boundaries (maps N J) (n+b+1) :=
    (boundary_at _).mpr (h J hj (n+b) _ (times_closed _ hz hg))
  have h₁ := boundary_times (show n+b+1+a=n+1 by omega) h₀ hf
  rw [times_assoc _ _ e (add_zero (n+1)),r,times_one] at h₁
  exact (boundary_at _).mp h₁

structure Up (M N : ModuleR Q) where
  app : ∀ X n, (M.c X).X n ≃ₗ[Λ] (N.c X).X (n+1)
  comm : ∀ X n x, (N.c X).d (n+1) (app X n x) = -(app X (n+1) ((M.c X).d n x))
  natural : ∀ {X Z} {n q t : ℤ} (e : n+q=t) (g : (Q.arrows X Z).X q) x,
    app X t (M.act n q t e g x) = N.act (n+1) q (t+1) (shifted e) g (app Z n x)

namespace Up
variable (s : Up M N)

def upApp (X : Q.Obj) (n t : ℤ) (e : 1+n=t) :
    (M.c X).X n →ₗ[Λ] (N.c X).X t := by
  obtain ⟨rfl⟩ : n+1=t := by omega
  exact (s.app X n).toLinearMap

def downApp (X : Q.Obj) (n t : ℤ) (e : -1+n=t) :
    (N.c X).X n →ₗ[Λ] (M.c X).X t := by
  obtain ⟨rfl⟩ : t+1=n := by omega
  exact (s.app X t).symm.toLinearMap

theorem up_eq (X : Q.Obj) (n : ℤ) :
    s.upApp X n (n+1) (by omega) = (s.app X n).toLinearMap := by simp [upApp]

theorem down_eq (X : Q.Obj) (n : ℤ) :
    s.downApp X (n+1) n (by omega) = (s.app X n).symm.toLinearMap := by simp [downApp]

def up : (maps M N).X 1 :=
  ⟨fun X n t e => s.upApp X n t e.down,by
    intro X Z n q a t m e b c d g x
    obtain ⟨rfl⟩ : n+1=t := by omega
    obtain ⟨rfl⟩ : a+1=m := by omega
    dsimp only
    rw [up_eq,up_eq]
    exact s.natural e g x⟩

def down : (maps N M).X (-1) :=
  ⟨fun X n t e => s.downApp X n t e.down,by
    intro X Z n q a t m e b c d g x
    obtain ⟨rfl⟩ : t+1=n := by omega
    obtain ⟨rfl⟩ : m+1=a := by omega
    dsimp only
    rw [down_eq,down_eq]
    apply (s.app X m).injective
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rw [s.natural d g,LinearEquiv.apply_symm_apply]⟩

theorem read_up (X : Q.Obj) (n : ℤ) (x : (M.c X).X n) :
    s.up.val X n (n+1) ⟨by omega⟩ x = s.app X n x := LinearMap.congr_fun (s.up_eq X n) x

theorem read_down (X : Q.Obj) (n : ℤ) (x : (N.c X).X (n+1)) :
    s.down.val X (n+1) n ⟨by omega⟩ x = (s.app X n).symm x := LinearMap.congr_fun (s.down_eq X n) x

#print axioms Orthogonal.retract
#print axioms up
#print axioms down
end Up
end
end HigherReconstruction.DiagonalEnriched
