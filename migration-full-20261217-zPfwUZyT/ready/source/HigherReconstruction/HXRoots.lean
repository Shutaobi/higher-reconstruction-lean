import HigherReconstruction.D5GeoNormal

/-!
# Formal square roots from one nonzero coefficient, not closure of the Laurent field
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open GenericDoubleRoot Chart Singular
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
set_option maxRecDepth 4200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000



/-- The same substitution of Lift.root_square as PeifferContactRoot,
but using precisely the specified constant, not that all scalars have roots. -/
theorem disk_root (h₂ : (2:L) ≠ 0) (w : PowerSeries L) (b : L) (bn : b ≠ 0)
    (hb : b^2 = PowerSeries.constantCoeff w) :
    ∃ r : (PowerSeries L)ˣ, (r : PowerSeries L)^2 = w := by
  let d := w - PowerSeries.C (b^2)
  have hd : PowerSeries.constantCoeff d = 0 := by
    dsimp only [d]
    rw [map_sub,PowerSeries.constantCoeff_C,hb,sub_self]
  have sub : MvPowerSeries.HasSubst (fun _ : Unit => d) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hd)
  let e : PowerSeries L →ₐ[L] PowerSeries L := MvPowerSeries.substAlgHom sub
  have hc : e (PowerSeries.C (b^2)) = PowerSeries.C (b^2) := e.commutes (b^2)
  have hx : e PowerSeries.X = d := MvPowerSeries.substAlgHom_X sub ()
  have h : e (Lift.root b)^2 = w := by
    rw [←map_pow,Lift.root_square b (mul_ne_zero h₂ bn),map_add,hc,hx]
    dsimp only [d];abel
  have hu : IsUnit w := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff w)
    rw [←hb]
    exact (isUnit_iff_ne_zero.mpr bn).pow _
  have he : IsUnit (e (Lift.root b) * e (Lift.root b)) := by rwa [←pow_two,h]
  obtain ⟨r,hr⟩ := isUnit_mul_self_iff.mp he
  exact ⟨r,by rw [hr,h]⟩

theorem split_from_units (σ : Generic K →+* L) (c : K)
    (s r : (Disk L)ˣ) (hs : (s : Disk L)^2 = Y σ c) (hr : (r : Disk L)^2 = R σ c) :
    Nonempty (completeAt (germ σ c) ≃ₐ[L] completeAt (A₁ : Ring3 L)) := by
  obtain ⟨a,b,w,hp,hq,hw⟩ := choose_scalars σ c s r hs hr
  have hy : IsUnit (Y σ c) := hs ▸ (s.isUnit.pow 2)
  let e := triangular a b w
  have he : e (germ σ c) = embed (a : Disk L)^2 * A₁ :=
    scaled σ c a b w r hy hp hq hw hr
  refine ⟨Ideal.quotientEquivAlg _ _ e ?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span ({A₁} : Set (Ring3 L)) = Ideal.span ({e (germ σ c)} : Set (Ring3 L))
  rw [he,Ideal.span_singleton_mul_left_unit ((a.isUnit.map embed).pow 2)]

#print axioms disk_root
#print axioms split_from_units

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

