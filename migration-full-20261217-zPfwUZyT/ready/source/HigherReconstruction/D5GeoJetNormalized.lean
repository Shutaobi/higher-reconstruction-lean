import HigherReconstruction.D5GeoJetThrough
import HigherReconstruction.D5GeoRankRecover
/-! The normalized residual of the very same formal splitting detects
the parameter already modulo the 23rd ordinary power. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart Moment.Transfer Characteristic.K.HExt.Polar
open MvPowerSeries (X constantCoeff)
open Singular (subAt ordinary)
attribute [local instance] local_ring noeth four
variable {K : Type} [Field K] {c d : K}
set_option maxHeartbeats 1900000
set_option maxRecDepth 8800
set_option synthInstance.maxHeartbeats 180000

theorem ambient_ideal (K : Type) [Field K] :
    ordinary K = IsLocalRing.maximalIdeal (S K) :=
  by
    refine le_antisymm (ordinary_le K) ?_
    intro f h
    exact OrdinaryProjection.constant_ordinary (DiagonalOrdinary.maximal_zero h)

theorem substitutions (e : S K ≃ₐ[K] S K) :
    ∃ (a : Formal.V → S K) (h : ∀ i, constantCoeff (a i) = 0), subAt a h = e.toAlgHom := by
  let a := fun i : Formal.V => e (X i)
  have h : ∀ i, constantCoeff (a i) = 0 := fun i =>
    (constant_map e.toAlgHom (X i)).trans (MvPowerSeries.constantCoeff_X i)
  exact ⟨a,h,disk_ext _ _ (fun i => Singular.subAt_X a h i)⟩

theorem equation_through (p : Through 22 (H_c c) (H_c d)) : Jets22.FormalContact c d := by
  obtain ⟨e,u,hu,t⟩ := p
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨a,ha,l⟩ := substitutions e
  obtain ⟨b,hb,r⟩ := substitutions e.symm
  refine ⟨↑v⁻¹,a,b,ha,hb,(v⁻¹).isUnit,?_,?_,?_⟩
  · intro j
    simp only [l,r,AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply]
  · intro j
    simp only [l,r,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply]
  · have u := Ideal.mul_mem_left _ (↑v⁻¹ : S K) t
    rw [mul_sub,← mul_assoc,Units.inv_mul,one_mul] at u
    rw [l,AlgEquiv.coe_algHom,ambient_ideal]
    exact u

variable [CharZero K] (M : Morse K)

theorem residual_through (roots : HHPrimitive.Block.RootCondition K) {n : ℕ}
    (p : Through n (residual c M).h (residual d M).h) :
    Through n (H_c c) (H_c d) := by
  let A := (germ c).split M
  let B := (germ d).split M
  have parity : A.o.isSome = B.o.isSome :=
    (odd_rank c M).2.1.trans (odd_rank d M).2.1.symm
  have count : Fintype.card ((germ c).pairIndex M) = Fintype.card ((germ d).pairIndex M) :=
    (Fintype.card_eq_zero_iff.mpr (odd_rank c M).1).trans
      (Fintype.card_eq_zero_iff.mpr (odd_rank d M).1).symm
  have h : Through n A.h B.h := (Through.of_contact n A.residual_contact).trans
    (p.trans (Through.of_contact n B.residual_contact.symm))
  exact (Through.of_contact n ((germ c).split_contact M)).trans
    ((A.extend_through B roots parity h count).trans
      (Through.of_contact n ((germ d).split_contact M).symm))

theorem jet_parameters (roots : HHPrimitive.Block.RootCondition K) :
    Through 22 (residual c M).h (residual d M).h ↔ c = d := by
  constructor
  · exact fun h => (Jets22.detect c d).formal
      (equation_through (residual_through M roots h))
  · rintro rfl
    exact Through.of_contact 22 (Contact.refl _)

/-- This applies to the actual period/GL normalization, but makes no
choice of one in advance: the change may be any formal contact at all. -/
theorem jet_after (roots : HHPrimitive.Block.RootCondition K)
    {I : Type} [Fintype I] {g : MvPowerSeries I K}
    (p : Contact g (residual d M).h) (ne : c ≠ d) :
    ¬ Through 22 (residual c M).h g := by
  classical
  intro z
  exact ne ((jet_parameters M roots).mp (z.trans (Through.of_contact 22 p)))

end First
end HigherReconstruction.D5Contact.Formal.Geometry
