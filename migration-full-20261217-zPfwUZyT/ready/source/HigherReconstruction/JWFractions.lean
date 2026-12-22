import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
The literal cokernel of D → D[1/t]. No injectivity assumed and the quotient is
by the image, not by a supposed copy of D.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
universe u
variable {R : Type u} [CommRing R] (t : R) (D : Type u) [AddCommGroup D] [Module R D]
set_option maxHeartbeats 400000
open LocalizedModule

abbrev S := Submonoid.powers t
abbrev L := LocalizedModule (S t) D
abbrev enter : D →ₗ[R] L t D := LocalizedModule.mkLinearMap (S t) D
abbrev H := L t D ⧸ LinearMap.range (enter t D)
abbrev project : L t D →ₗ[R] H t D := (LinearMap.range (enter t D)).mkQ

def den (n : ℕ) : S t := ⟨t^n, n, rfl⟩

def layer (n : ℕ) : D →ₗ[R] H t D where
  toFun x := project t D (LocalizedModule.mk x (den t n))
  map_add' x y := by
    rw [←map_add,mk_add_mk,←smul_add,mk_cancel_common_right]
  map_smul' c x := by
    rw [RingHom.id_apply,←map_smul,smul'_mk]

theorem enter_zero (x : D) : project t D (enter t D x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem rep (z : H t D) : ∃ (n : ℕ) (x : D), layer t D n x = z := by
  obtain ⟨a,rfl⟩ := (LinearMap.range (enter t D)).mkQ_surjective z
  induction a using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨n,hn⟩ := s.property
    have e : den t n = s := Subtype.ext hn
    exact ⟨n,x,by rw [←e];rfl⟩

theorem merge (n m : ℕ) (x y : D) :
    layer t D n x + layer t D m y = layer t D (n+m) (t^m • x + t^n • y) := by
  have e : den t n * den t m = den t (n+m) := Subtype.ext (pow_add t n m).symm
  change project t D (LocalizedModule.mk x (den t n)) +
    project t D (LocalizedModule.mk y (den t m)) = _
  rw [←map_add,mk_add_mk,e]
  rfl

#print axioms layer
#print axioms enter_zero
#print axioms rep
#print axioms merge
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
