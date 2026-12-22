import HigherReconstruction.PeifferJetSubstitution

/-! # Scalar extension of a literal equation σF=uG
Substitute the extended images of the variables. The inverse is
obtained in the same way from σ⁻¹. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open Characteristic.K.HExt.Polar
universe u v w z
variable {k : Type u} [Field k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
  (e : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4300

variable (K : Type v) [Field K] [Algebra k K]

def scaled (i : I) : MvPowerSeries J K := MvPowerSeries.map (algebraMap k K) (e (X i))

omit [Fintype J] in
theorem scaled_subst : HasSubst (scaled e K) := by
  constructor
  · intro i
    rw [scaled,constantCoeff_map,var_constant,map_zero]
    exact ⟨1,pow_one _⟩
  · intro d
    exact Set.toFinite _

theorem scaled_apply (f : MvPowerSeries I k) :
    subst (scaled e K) (MvPowerSeries.map (algebraMap k K) f) =
      MvPowerSeries.map (algebraMap k K) (e f) := by
  rw [evaluated e,map_algebraMap_eq_subst_X,map_algebraMap_eq_subst_X,
    subst_comp_subst_apply HasSubst.X (scaled_subst e K),
    subst_comp_subst_apply (var_subst e) HasSubst.X]
  simp only [subst_X (scaled_subst e K),scaled,map_algebraMap_eq_subst_X]

theorem scaled_inverse (f : MvPowerSeries I K) :
    subst (scaled e.symm K) (subst (scaled e K) f) = f := by
  have h (i : I) : subst (scaled e.symm K) (scaled e K i) = X i := by
    rw [scaled,scaled_apply,AlgEquiv.symm_apply_apply,MvPowerSeries.map_X]
  rw [subst_comp_subst_apply (scaled_subst e K) (scaled_subst e.symm K)]
  simp only [h,subst_self,id_eq]

def extendEquiv : MvPowerSeries I K ≃ₐ[K] MvPowerSeries J K where
  __ := substAlgHom (R:=K) (scaled_subst e K)
  invFun := subst (scaled e.symm K)
  left_inv := by
    intro f
    change subst (scaled e.symm K) (substAlgHom (scaled_subst e K) f) = f
    rw [coe_substAlgHom]; exact scaled_inverse e K f
  right_inv := by
    intro f
    change substAlgHom (scaled_subst e K) (subst (scaled e.symm K) f) = f
    rw [coe_substAlgHom]; exact scaled_inverse e.symm K f

theorem natural (F : MvPowerSeries I k) :
    extendEquiv e K (MvPowerSeries.map (algebraMap k K) F) =
      MvPowerSeries.map (algebraMap k K) (e F) := by
  change substAlgHom (scaled_subst e K) _ = _
  rw [coe_substAlgHom]
  exact scaled_apply _ _ _

theorem extend_equation {F : MvPowerSeries I k} {G u : MvPowerSeries J k}
    (h : e F = u * G) :
    extendEquiv e K (MvPowerSeries.map (algebraMap k K) F) =
      MvPowerSeries.map (algebraMap k K) u * MvPowerSeries.map (algebraMap k K) G := by
  rw [natural,h,map_mul]

theorem ascend {F : MvPowerSeries I k} {G : MvPowerSeries J k} (h : Contact F G) :
    Contact (MvPowerSeries.map (algebraMap k K) F) (MvPowerSeries.map (algebraMap k K) G) := by
  obtain ⟨a,u,hu,eq⟩ := h
  exact ⟨extendEquiv a K,_,hu.map (MvPowerSeries.map (algebraMap k K)), extend_equation a K eq⟩

#print axioms natural
#print axioms extend_equation
#print axioms ascend
end HigherReconstruction.ContactDescent.Disk

