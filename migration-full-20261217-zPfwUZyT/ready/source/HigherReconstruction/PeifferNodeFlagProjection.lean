import HigherReconstruction.PeifferNodeTargetSplit

/-! # Surjectively deleting any subset of formal coordinates -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries
universe u
variable (k : Type u) [Field k] {I J : Type u} [Fintype I] [Fintype J]
  (f : J ↪ I)
open scoped Classical

def dropVar (i : I) : MvPowerSeries J k :=
  if h : ∃ j, f j = i then X (Classical.choose h) else 0

theorem drop_safe : HasSubst (dropVar k f) :=
  hasSubst_of_constantCoeff_zero (fun _ => by unfold dropVar;split <;> simp)

def dropMap : MvPowerSeries I k →ₐ[k] MvPowerSeries J k :=
  substAlgHom (drop_safe k f)

theorem keep_var (j : J) : dropMap k f (X (f j)) = X j := by
  have h : ∃ i, f i = f j := ⟨j,rfl⟩
  rw [dropMap,substAlgHom_X,dropVar,dif_pos h,f.injective (Classical.choose_spec h)]

theorem erase_var (i : I) (h : ∀ j, f j ≠ i) : dropMap k f (X i) = 0 := by
  rw [dropMap,substAlgHom_X,dropVar,dif_neg (fun ⟨j,t⟩ => h j t)]

theorem drop_surj : Function.Surjective (dropMap k f) := by
  intro G
  let w : J → MvPowerSeries I k := fun j => X (f j)
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  refine ⟨substAlgHom hw G,?_⟩
  rw [dropMap,substAlgHom_apply,substAlgHom_apply,subst_comp_subst_apply hw (drop_safe k f)]
  have e : (fun j => MvPowerSeries.subst (dropVar k f) (w j)) = X := by
    funext j
    rw [←substAlgHom_apply (drop_safe k f)]
    exact keep_var k f j
  rw [e,subst_self]
  rfl

#print axioms drop_surj
#print axioms erase_var
end HigherReconstruction.ResidueDual.Node.Chart

