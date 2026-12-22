import HigherReconstruction.HHGradedInput

/-!
# Equation (4.2) as a k-linear comparison

The additive quotient used for dévissage is literally the underlying group
of the linear quotient of cycles by boundaries. The proof of bijectivity
is reused, rather than invoking an abstract equivalence between vector
spaces or arguing via dimensions.
-/
namespace HigherReconstruction.HHArityCone
open BarTriangular HHBarMap
noncomputable section
universe u v w

structure LinearSystem (k : Type u) [Field k] where
  V : ℤ → Type v
  [add : ∀ p, AddCommGroup (V p)]
  [mod : ∀ p, Module k (V p)]
  d : ∀ p, V p →ₗ[k] V (p+1)
  sq : ∀ p x, d (p+1) (d p x) = 0

attribute [instance] LinearSystem.add LinearSystem.mod

namespace LinearSystem
variable {k : Type u} [Field k] (X : LinearSystem.{u,v} k)

def forget : System where
  V := X.V
  d p := (X.d p).toAddMonoidHom
  sq := X.sq

def boundary (p : ℤ) : X.V p →ₗ[k] LinearMap.ker (X.d (p+1)) :=
  (X.d p).codRestrict (LinearMap.ker (X.d (p+1))) (fun x => LinearMap.mem_ker.mpr (X.sq p x))

abbrev H (p : ℤ) := LinearMap.ker (X.d (p+1)) ⧸ LinearMap.range (X.boundary p)

def forgetH (p : ℤ) : X.H p ≃+ X.forget.H p := AddEquiv.refl _

structure Hom (X : LinearSystem.{u,v} k) (Y : LinearSystem.{u,w} k) where
  app : ∀ p, X.V p →ₗ[k] Y.V p
  comm : ∀ p x, app (p+1) (X.d p x) = Y.d p (app p x)

namespace Hom
variable {X} {Y : LinearSystem.{u,w} k} (F : X.Hom Y)

def forget : X.forget.Hom Y.forget where
  app p := (F.app p).toAddMonoidHom
  comm := F.comm

def cycles (p : ℤ) : LinearMap.ker (X.d (p+1)) →ₗ[k] LinearMap.ker (Y.d (p+1)) :=
  (F.app (p+1)).restrict fun x hx => LinearMap.mem_ker.mpr (by
    rw [← F.comm, LinearMap.mem_ker.mp hx, map_zero])

def onH (p : ℤ) : X.H p →ₗ[k] Y.H p :=
  (LinearMap.range (X.boundary p)).mapQ (LinearMap.range (Y.boundary p)) (F.cycles p) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨F.app p x, Subtype.ext (F.comm p x).symm⟩)

theorem forget_onH (p : ℤ) (z : X.H p) :
    Y.forgetH p (F.onH p z) = F.forget.onH p (X.forgetH p z) := rfl

def comparison (p : ℤ) (e : Function.Bijective (F.forget.onH p)) :
    X.H p ≃ₗ[k] Y.H p :=
  LinearEquiv.ofBijective (F.onH p) e

end Hom
end LinearSystem

variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

def linearBar (M : Model k A R) (D : Actions k R V) : LinearSystem k where
  V p := ↥(cochains k V M.g M.u p)
  d := d M D
  sq := d_sq M D

namespace Transition
variable {M : Model k A R} {N : Model k B R} (t : Transition M N) (D : Actions k R V)

def linearPullback : (linearBar N D).Hom (linearBar M D) where
  app p := pull t.grade t.strict p
  comm p φ := (d_pull M D N t.grade t.strict t.id0 t.amap p φ).symm

def linearComparison (minimal : M.d₁ = 0) (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ) :
    (linearBar N D).H p ≃ₗ[k] (linearBar M D).H p :=
  (t.linearPullback D).comparison p (t.bijective D minimal qi p)

theorem forget_linearComparison (minimal : M.d₁ = 0)
    (qi : Word.Quasi (unary t.f) N.d₁) (p : ℤ) (z : (linearBar N D).H p) :
    (linearBar M D).forgetH p (t.linearComparison D minimal qi p z) =
      t.comparison D minimal qi p ((linearBar N D).forgetH p z) := rfl

end Transition
end
end HigherReconstruction.HHArityCone
