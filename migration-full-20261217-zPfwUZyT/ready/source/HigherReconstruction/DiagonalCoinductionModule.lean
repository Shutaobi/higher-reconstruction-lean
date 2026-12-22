import HigherReconstruction.DiagonalCoinductionAction

/-! # The coinduced module and the adjoint graded lift -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)


def coind (N : ModuleR A.source) : ModuleR L.source where
  c _ := α.cochain N
  act := α.coAction N
  unital _ n z := by
    change times (add_zero n) (show (α.coRows N).X n from z) (α.orbit L.reg L.u) = z
    rw [orbit_one,times_one]
  assoc n q r z g f := by
    change times (rfl : n+q+r=n+q+r)
        (times rfl (show (α.coRows N).X n from z) (α.orbit L.reg g)) (α.orbit L.reg f) =
      times (add_assoc n q r).symm (show (α.coRows N).X n from z)
        (α.orbit L.reg (L.reg.act (X:=()) (Y:=()) q r _ rfl f g))
    rw [orbit_times,times_assoc _ _ rfl (add_assoc n q r).symm]
  leibniz n q z x := by
    have h := times_d rfl (show (α.coRows N).X n from z) (α.orbit L.reg x)
    rw [orbit_d] at h
    exact h

variable {M : ModuleR L.source} {N : ModuleR A.source}

def transpose (z : (maps (α.res M) N).X n) : (maps M (α.coind N)).X n :=
  ⟨fun _ _ _ e => α.transposeAt e.down z,by
    intro X Y q r s t m a b c e g x
    change times c z (α.orbit M (M.act (X:=()) (Y:=()) q r s a g x)) =
      times e (times b z (α.orbit M x)) (α.orbit L.reg g)
    rw [orbit_times,times_assoc b e a c]⟩

theorem transpose_eq (z : (maps (α.res M) N).X n) (e : n+q=t) (x : (M.c ()).X q) :
    (α.transpose z).val () q t ⟨e⟩ x = times e z (α.orbit M x) := rfl

#print axioms coind
#print axioms transpose
end Morphism
end
end HigherReconstruction.DiagonalDGA
