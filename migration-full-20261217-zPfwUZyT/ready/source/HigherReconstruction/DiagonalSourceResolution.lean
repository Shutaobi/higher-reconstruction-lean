import HigherReconstruction.DiagonalActionEvaluation
import HigherReconstruction.DiagonalInjectiveInverse

/-!
# Comparing a strict source model with a K-injective target

For any quasi-isomorphism β:P→M, a right-linear cocycle P→M
defines a derived endomorphism of M by postcomposing with η:M→J
and inverting restriction along ηβ. No K-projectivity of P is
required for this direction or for evaluation on a cycle.
-/
namespace HigherReconstruction.DiagonalAction
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q} {X : Q.Obj} {n m t : ℤ}

variable (R : Resolution M) (β : Natural P M) (hβ : β.QuasiIso)

theorem source_out (hβ : β.QuasiIso) : Quasi (before (R.unit.comp β) R.J) :=
  R.localizes _ _ _ (fun X => (R.iso X).comp (hβ X))

def resolveClass (hβ : β.QuasiIso) (n : ℤ) :
    H (maps P M) n →ₗ[Λ] H (maps R.J R.J) n :=
  (iso _ (source_out R β hβ) n).symm.toLinearMap.comp (onH (postLinear P R.unit) n)

include hβ in
theorem resolveClass_spec (z : H (maps P M) n) :
    onH (before (R.unit.comp β) R.J) n (resolveClass R β hβ n z) =
      onH (postLinear P R.unit) n z :=
  (iso _ (source_out R β hβ) n).apply_symm_apply _

theorem test_post (f : Natural M N) (u : cycles (P.c X) 0) (z : H (maps P M) n) :
    onH (test N (M:=P) (X:=X) u) n (onH (postLinear P f) n z) =
      onH (f.atObj X) n (onH (test M (M:=P) (X:=X) u) n z) := by
  obtain ⟨z,rfl⟩ := (exacts (maps P M) n).mkQ_surjective z
  rw [onH_cls,onH_cls,onH_cls,onH_cls]
  apply congrArg (cls (N.c X) n)
  apply Subtype.ext
  change ((postLinear P f).app n z.val).val X 0 n ⟨add_zero n⟩ u.val =
    (f.atObj X).app n (z.val.val X 0 n ⟨add_zero n⟩ u.val)
  rw [postLinear_eq,times_at _ _ _ _ _ (add_zero n)]
  rfl

include hβ in
theorem resolveClass_eval (z : H (maps P M) n) (u : cycles (P.c X) 0) :
    act R (X:=X) (onCycles (β.atObj X) 0 u) n (resolveClass R β hβ n z) =
      onH (test M (M:=P) (X:=X) u) n z := by
  apply (onH_bij (R.unit.atObj X) (R.iso X) n).1
  rw [act_spec,act_pre,resolveClass_spec,test_post]

#print axioms resolveClass
#print axioms resolveClass_spec
#print axioms resolveClass_eval
end
end HigherReconstruction.DiagonalAction
