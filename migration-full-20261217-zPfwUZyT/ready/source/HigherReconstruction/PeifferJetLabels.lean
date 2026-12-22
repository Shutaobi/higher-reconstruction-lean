import HigherReconstruction.PeifferJetDescent
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Descent does not require the residual variable sets to be definitionally equal -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open Moser.AffineZariski Characteristic.K.HExt.Polar MvPowerSeries
universe u v w z
variable {k : Type u} [Field k] {I : Type z} [Fintype I] {J : Type v} [Fintype J]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300

omit [Fintype J] in
theorem vars (k : Type u) [Field k] (a : I ≃ J) :
    HasSubst (fun i => (X (a i) : MvPowerSeries J k)) := by
  constructor
  · intro i
    rw [constantCoeff_X]
    exact ⟨1,pow_one _⟩
  · intro d
    exact Set.toFinite _

theorem reverse (k : Type u) [Field k] (a : I ≃ J) (f : MvPowerSeries I k) :
    subst (fun j => X (a.symm j)) (subst (fun i => (X (a i) : MvPowerSeries J k)) f) = f := by
  rw [subst_comp_subst_apply (vars k a) (vars k a.symm)]
  simp only [subst_X (vars k a.symm),Equiv.symm_apply_apply,subst_self,id_eq]

def rename (k : Type u) [Field k] (a : I ≃ J) : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k where
  __ := substAlgHom (R:=k) (vars k a)
  invFun := subst (fun j => X (a.symm j))
  left_inv := by
    intro f
    change subst (fun j => X (a.symm j)) (substAlgHom (vars k a) f) = f
    rw [coe_substAlgHom]; exact reverse k a f
  right_inv := by
    intro f
    change substAlgHom (vars k a) (subst (fun j => X (a.symm j)) f) = f
    rw [coe_substAlgHom]; exact reverse k a.symm f

theorem rename_apply (a : I ≃ J) (f : MvPowerSeries I k) :
    rename k a f = subst (fun i => X (a i)) f := by
  change substAlgHom (vars k a) f = _
  rw [coe_substAlgHom]

theorem rename_contact (a : I ≃ J) (f : MvPowerSeries I k) :
    Contact f (rename k a f) :=
  ⟨rename k a,1,isUnit_one,(one_mul _).symm⟩

variable (K : Type w) [Field K] [Algebra k K]

theorem rename_map (a : I ≃ J) (f : MvPowerSeries I k) :
    rename K a (MvPowerSeries.map (algebraMap k K) f) =
      MvPowerSeries.map (algebraMap k K) (rename k a f) := by
  rw [rename_apply,rename_apply,map_algebraMap_eq_subst_X,map_algebraMap_eq_subst_X,
    subst_comp_subst_apply HasSubst.X (vars K a),subst_comp_subst_apply (vars k a) HasSubst.X]
  simp only [subst_X (vars K a),subst_X HasSubst.X]

theorem descend_labels (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I = Fintype.card J) (F : MvPowerSeries I k) (G : MvPowerSeries J k)
    (h : Contact (MvPowerSeries.map (algebraMap k K) F)
      (MvPowerSeries.map (algebraMap k K) G)) : Contact F G := by
  classical
  let a := Fintype.equivOfCardEq card
  refine (rename_contact a F).trans (descend K ch nul (rename k a F) G ?_)
  rw [← rename_map]
  exact (rename_contact _ _).symm.trans h

#print axioms descend_labels
end HigherReconstruction.ContactDescent.Disk

