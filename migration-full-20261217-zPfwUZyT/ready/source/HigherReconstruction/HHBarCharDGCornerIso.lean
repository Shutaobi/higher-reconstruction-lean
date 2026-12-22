import HigherReconstruction.HHBarCharDGCornerQuasi

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

/-- A strictly unital multiplicative chain isomorphism; not just a
comparison of cohomology. -/
structure Iso (B C : DiagonalDGA.Algebra.{u,v} k) where
  eq : ∀ n, B.c.X n ≃ₗ[k] C.c.X n
  d : ∀ n x, C.c.d n (eq n x) = eq (n+1) (B.c.d n x)
  one : eq 0 B.u = C.u
  mul : ∀ {i j n : ℤ} (e : i+j=n) (x : B.c.X i) (y : B.c.X j),
    eq n (B.m e x y) = C.m e (eq i x) (eq j y)

namespace Iso
variable (E : Iso B C)

def arrow : Morphism (RingHom.id k) B C where
  f := {
    app n := {
      toFun := E.eq n
      map_add' := (E.eq n).map_add
      map_smul' a x := (E.eq n).map_smul a x }
    comm := E.d }
  one := E.one
  mul := E.mul

def symm : Iso C B where
  eq n := (E.eq n).symm
  d n x := by
    apply (E.eq _).injective
    rw [← E.d,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  one := (E.eq _).symm_apply_eq.mpr E.one.symm
  mul e x y := by
    apply (E.eq _).injective
    rw [E.mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def trans {D : DiagonalDGA.Algebra.{u,v} k} (G : Iso C D) : Iso B D where
  eq n := (E.eq n).trans (G.eq n)
  d n x := by simp only [LinearEquiv.trans_apply,G.d,E.d]
  one := by rw [LinearEquiv.trans_apply,E.one,G.one]
  mul e x y := by simp only [LinearEquiv.trans_apply,E.mul,G.mul]

theorem cover : Cover E.arrow.f where
  onto n := (E.eq n).surjective
  acyclic n x _ hx := by
    have e : x=0 := (E.eq (n+1)).injective (hx.trans (map_zero _).symm)
    exact ⟨0,by rw [map_zero,e],map_zero _⟩

theorem quasi : Quasi E.arrow.f := E.cover.quasi

theorem forward (n : ℤ) (x : B.c.X n) :
    E.symm.arrow.f.app n (E.arrow.f.app n x) = x :=
  (E.eq n).symm_apply_apply _

theorem backward (n : ℤ) (x : C.c.X n) :
    E.arrow.f.app n (E.symm.arrow.f.app n x) = x :=
  (E.eq n).apply_symm_apply _

#print axioms forward
#print axioms backward
#print axioms quasi
end Iso


end HigherReconstruction.Characteristic.Corner
