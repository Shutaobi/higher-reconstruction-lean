import HigherReconstruction.D5GeoJetThrough
import HigherReconstruction.PeifferJetTransfer

/-! Extend the error and the coordinate map for one order, and compare
actual split potentials in an overfield. No rational lifting of a jet
or simultaneous choice of its coefficients is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open ContactDescent.Disk
universe u
variable {k F I J : Type u} [Field k] [Field F] [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

section
variable [Fintype J]
omit [DecidableEq I] in
theorem Through.scale {h : MvPowerSeries I k} {g : MvPowerSeries J k}
    {n : ℕ} (t : Through n h g) (σ : k →+* F) :
    Through n (MvPowerSeries.map σ h) (MvPowerSeries.map σ g) := by
  obtain ⟨e,u,hu,a⟩ := t
  letI : Algebra k F := σ.toAlgebra
  let f := MvPowerSeries.map (σ:=J) σ
  have ideal : Ideal.map f (IsLocalRing.maximalIdeal (MvPowerSeries J k)) ≤
      IsLocalRing.maximalIdeal (MvPowerSeries J F) := by
    refine Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_)
    change ¬ IsUnit x at hx
    change ¬ IsUnit (MvPowerSeries.map σ x)
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hx ⊢
    rw [constantCoeff_map,hx,map_zero]
  have mem := Ideal.mem_map_of_mem f a
  rw [Ideal.map_pow] at mem
  have p := pow_le_pow_left' ideal (n+1) mem
  refine ⟨extendEquiv e F,f u,hu.map f,?_⟩
  rw [map_sub,map_mul] at p
  have q : extendEquiv e F (MvPowerSeries.map σ h) = f (e h) := natural e F h
  rw [q]
  exact p
end

theorem scale_inline [Algebra k F] (W : Finset I) (g : MvPowerSeries (Rest W) k) :
    MvPowerSeries.map (algebraMap k F) (inlineP k W g) =
      inlineP F W (MvPowerSeries.map (algebraMap k F) g) := by
  rw [inlineP,inlineP,substAlgHom_apply,substAlgHom_apply,
    map_algebraMap_eq_subst_X,map_algebraMap_eq_subst_X,
    subst_comp_subst_apply (safeIn k W) HasSubst.X,
    subst_comp_subst_apply HasSubst.X (safeIn F W)]
  simp only [variablesIn,subst_X HasSubst.X,subst_X (safeIn F W)]

theorem scale_split [Fintype J] (σ : k →+* F)
    (x y : J → I) (o : Option I) (g : MvPowerSeries (Rest (axes x y o)) k) :
    MvPowerSeries.map σ (splitF x y o g) = splitF x y o (MvPowerSeries.map σ g) := by
  letI : Algebra k F := σ.toAlgebra
  have z : MvPowerSeries.map σ (quadratic k o) = quadratic F o := by
    cases o <;> simp [quadratic]
  have w : MvPowerSeries.map σ (inlineP k (axes x y o) g) =
      inlineP F (axes x y o) (MvPowerSeries.map σ g) := scale_inline (F:=F) _ _
  simp only [splitF,map_add,map_sum,map_mul,map_X,z,w]

end HigherReconstruction.Characteristic.K.HExt.Polar
