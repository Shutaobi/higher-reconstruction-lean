import HigherReconstruction.DiagonalCoinductionInjective

/-!
# Derived unit J → Hom_A(L, U.J), with U a replacement of res J

The triangle identity is on cochains. The quasi-isomorphism of the
unit uses the actual dg algebra map and K-injectivity of the replacement.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable {J : ModuleR L.source} (U : Resolution (α.res J))

def derivedUnit : Natural J (α.coind U.J) where
  atObj _ := {
    app n := α.transposeAt (zero_add n) (closedMap U.unit)
    comm n x := by
      have h := times_d (zero_add n) (closedMap U.unit) (α.orbit J x)
      rw [closed_d,zero_times,zero_add,orbit_d] at h
      exact h.trans (if_pos rfl) }
  natural n q t e g x :=
    (α.transpose (closedMap U.unit)).property (X:=()) (Y:=()) e (zero_add n) (zero_add t) e g x

theorem derivedUnit_eq (n : ℤ) (x : (J.c ()).X n) :
    ((α.derivedUnit U).atObj ()).app n x =
      (α.transpose (closedMap U.unit)).val () n n ⟨zero_add n⟩ x := rfl

theorem triangle (n : ℤ) (x : (J.c ()).X n) :
    ((α.counit U.J).atObj ()).app n (((α.derivedUnit U).atObj ()).app n x) =
      (U.unit.atObj ()).app n x := by
  have h := α.adjoint_eq U.J (α.transpose (closedMap U.unit)) (zero_add n) x
  rw [adjoint_transpose] at h
  change (α.readOne U.J).app n (((α.derivedUnit U).atObj ()).app n x) = _
  rw [readOne_eq,derivedUnit_eq]
  exact h.symm

theorem derivedUnit_quasi (h : Quasi α.f) : (α.derivedUnit U).QuasiIso := by
  intro X
  apply (narrow_quasi φ _).mp
  refine (α.counit_quasi U.J h U.localizes ()).cancel ?_
  exact (U.iso ()).congr (fun n x => (α.triangle U n x).symm)

#print axioms derivedUnit
#print axioms triangle
#print axioms derivedUnit_quasi
end Morphism
end
end HigherReconstruction.DiagonalDGA
