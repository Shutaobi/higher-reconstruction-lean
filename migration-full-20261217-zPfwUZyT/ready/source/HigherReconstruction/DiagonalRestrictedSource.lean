import HigherReconstruction.DiagonalSourceResolution
import HigherReconstruction.DiagonalActionRestriction
import HigherReconstruction.DiagonalRHomRestriction

/-!
# Strict source evaluation after arbitrary quasi-isomorphic restriction

Both the identification of endomorphism classes and the evaluation
square use the same algebra map, not just an abstract vector-space
equivalence. In particular β can be a bar model over a smaller algebra.
-/
namespace HigherReconstruction.DiagonalDGA.Morphism
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : DiagonalDGA.Algebra.{u,w} k} {L : DiagonalDGA.Algebra.{v,w} R}
variable (α : Morphism φ A L)
variable {M : ModuleR L.source} (J : Resolution M) (U : Resolution (α.res J.J))
    {P : ModuleR A.source} {n : ℤ}

def forgetCycle (φ : k →+* R) (D : Cochain.{v,w} R)
    (x : cycles (DiagonalTensor.forget φ D) n) : cycles D n :=
  ⟨x.val,x.property⟩

def sourceClass (hα : Quasi α.f) (β : Natural P (α.res M)) (hβ : β.QuasiIso)
    (z : H (maps P (α.res M)) n) : H (maps J.J J.J) n :=
  (α.restriction U (α.derived_quasi J.J U hα J.localizes) n).symm
    (resolveClass (α.resolved J U) β hβ n z)

theorem sourceClass_eval (hα : Quasi α.f) (β : Natural P (α.res M)) (hβ : β.QuasiIso)
    (z : cycles (maps P (α.res M)) n) (u : cycles (P.c ()) 0) (y : cycles (M.c ()) 0)
    (hu : (β.atObj ()).app 0 u.val = y.val) :
    act J (X:=()) y n (α.sourceClass J U hα β hβ (cls (maps P (α.res M)) n z)) =
      cls (M.c ()) n (forgetCycle φ (M.c ())
        (onCycles (test (α.res M) (M:=P) (X:=()) u) n z)) := by
  let x := resolveClass (α.resolved J U) β hβ n (cls (maps P (α.res M)) n z)
  let e := α.restriction U (α.derived_quasi J.J U hα J.localizes) n
  have eqn := α.restriction_square U (α.derived_quasi J.J U hα J.localizes) (e.symm x)
  change onH (out U) n (e (e.symm x)) = _ at eqn
  rw [e.apply_symm_apply] at eqn
  apply (reduceH φ (M.c ()) n).injective
  change reduceH φ (M.c ()) n (act J (X:=()) y n (e.symm x)) = _
  rw [← α.restrict_action J U y _ x eqn,reduceH_cls]
  have hy : reduceCycle φ y = onCycles (β.atObj ()) 0 u := Subtype.ext hu.symm
  rw [hy]
  exact resolveClass_eval (α.resolved J U) β hβ (X:=()) (cls (maps P (α.res M)) n z) u

#print axioms sourceClass
#print axioms sourceClass_eval
end
end HigherReconstruction.DiagonalDGA.Morphism
