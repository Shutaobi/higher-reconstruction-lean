import HigherReconstruction.DiagonalStrictRelative

/-!
# Invariance under strict dg inclusions, including the prescribed characteristic map

The action on the target is the map of primitive cycles induced by the
given α, not a noncanonical vector-space identification. Neither transfer
on HH nor bracket naturality is an input.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA StrictDG
universe u v
variable {k : Type u} {A B : Type v} [Field k] {g : A → ℤ} {h : B → ℤ}
    {D : RawDG k g} {E : RawDG k h} {p q : ℤ}
    {U V : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U) (G : Frame E V) (α : Morphism (RingHom.id k) U V)
variable (hi : ∀ n, Function.Injective (α.f.app n)) (hq : Quasi α.f)

def hh (p : ℤ) : D.bar.HH p ≃ₗ[k] E.bar.HH p := (F.contraction G α hi hq).equiv p

def point (p : ℤ) : D.bar.H p ≃ₗ[k] E.bar.H p := (F.contraction G α hi hq).point p

theorem on_primitives (x : U.c.X p) :
    (F.strict G α).arrow.f (letter (F.encode p x)) =
      letter (G.encode p (α.f.app p x)) := by
  change diagonal (F.strict G α).f (letter (F.encode p x)) = _
  rw [diagonal_letter,F.strict_encode]
  rfl

theorem on_joint (x : D.bar.cycles p) (y : E.bar.cycles p)
    (e : ∀ w, y.val (diagonal (F.strict G α).f w) = diagonal (F.strict G α).f (x.val w)) :
    F.hh G α hi hq p (D.bar.cls p x) = E.bar.cls p y :=
  (F.contraction G α hi hq).spec e

theorem on_bracket (x : D.bar.HH p) (y : D.bar.HH q) :
    F.hh G α hi hq (p+q) (D.bar.bracket p q x y) =
    E.bar.bracket p q (F.hh G α hi hq p x) (F.hh G α hi hq q y) :=
  (F.contraction G α hi hq).bracket x y

theorem on_chi (x : D.bar.HH p) :
    F.point G α hi hq p (D.bar.chi p x) = E.bar.chi p (F.hh G α hi hq p x) :=
  (F.contraction G α hi hq).chi x

theorem on_image (p : ℤ) :
    Submodule.map (F.point G α hi hq p).toLinearMap (LinearMap.range (D.bar.chi p)) =
      LinearMap.range (E.bar.chi p) :=
  (F.contraction G α hi hq).image p

theorem on_kernel (x : D.bar.HH p) :
    E.bar.chi p (F.hh G α hi hq p x) = 0 ↔ D.bar.chi p x = 0 :=
  (F.contraction G α hi hq).kernel x

#print axioms hh
#print axioms on_primitives
#print axioms on_joint
#print axioms on_bracket
#print axioms on_chi
#print axioms on_image
#print axioms on_kernel
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
