import HigherReconstruction.DiagonalActionEvaluation
import HigherReconstruction.DiagonalDGARealization

/-! # Action commutes with the actual resolved change-of-algebras square -/
namespace HigherReconstruction.DiagonalDGA.Morphism
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : DiagonalDGA.Algebra.{u,w} k} {L : DiagonalDGA.Algebra.{v,w} R}
variable (α : Morphism φ A L)
variable {M : ModuleR L.source} (J : Resolution M) (U : Resolution (α.res J.J))
  {n : ℤ}

theorem restrict_action (y : cycles (M.c ()) 0)
    (x : H (maps J.J J.J) n) (z : H (maps U.J U.J) n)
    (e : onH (out U) n z = onH (α.derived J.J U) n (reduceH φ (maps J.J J.J) n x)) :
    act (α.resolved J U) (X := ()) (reduceCycle φ y) n z =
      reduceH φ (M.c ()) n (act J (X := ()) y n x) := by
  apply (onH_bij ((α.resolved J U).unit.atObj ()) ((α.resolved J U).iso ()) n).1
  rw [act_spec]
  change onH (test U.J (M := α.res M) (X := ()) (reduceCycle φ y)) n
    (onH (before (U.unit.comp (α.resNat J.unit)) U.J) n z) = _
  rw [← act_pre U (α.resNat J.unit) (X := ()) (reduceCycle φ y),e]
  have ev : ∀ t : H (M.c ()) n,
      onH ((α.resolved J U).unit.atObj ()) n (reduceH φ (M.c ()) n t) =
        onH (U.unit.atObj ()) n (reduceH φ (J.J.c ()) n (onH (J.unit.atObj ()) n t)) := by
    intro t
    obtain ⟨a,rfl⟩ := (exacts (M.c ()) n).mkQ_surjective t
    rw [reduceH_cls,onH_cls,reduceH_cls]
    rfl
  rw [ev,act_spec]
  obtain ⟨a,rfl⟩ := (exacts (maps J.J J.J) n).mkQ_surjective x
  rw [reduceH_cls,onH_cls,onH_cls (out J),onH_cls (test J.J (M := M) (X := ()) y),reduceH_cls]
  exact act_post U.unit (X := ())
    (onCycles ((α.resNat J.unit).atObj ()) 0 (reduceCycle φ y))
    (onCycles (α.resMaps J.J J.J) n (reduceCycle φ a))
    (onCycles (α.derived J.J U) n (reduceCycle φ a)) rfl

#print axioms restrict_action
end
end HigherReconstruction.DiagonalDGA.Morphism
