import HigherReconstruction.PeifferConstructParameter

/-! An elementary reduction for an arbitrary O-finite module. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u

open ResidueDual ResidueDual.Series PowerSeries

variable (K M : Type u) [Field K] [AddCommGroup M] [Module K M] [Module (O K) M]
    [IsScalarTower K (O K) M]

theorem fibre_constant (r : O K) (x : M) :
    (atX K M).mkQ (r • x) = constantCoeff r • (atX K M).mkQ x := by
  have h : X ∣ r - C (constantCoeff r) := by rw [X_dvd_iff,map_sub,constantCoeff_C,sub_self]
  obtain ⟨q,hq⟩ := h
  have e : C (constantCoeff r) • x = constantCoeff r • x :=
    IsScalarTower.algebraMap_smul (O K) (constantCoeff r) x
  rw [← map_smul,← e,← sub_eq_zero,← map_sub,← sub_smul,hq,mul_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨q • x,rfl⟩

theorem fibre_finite [h : Module.Finite (O K) M] : Module.Finite K (M ⧸ atX K M) := by
  classical
  obtain ⟨s,hs⟩ := Module.finite_def.mp h
  let q := (atX K M).mkQ
  let V := Submodule.span K (↑(s.image q) : Set (M ⧸ atX K M))
  have gen (x : M) (hx : x ∈ Submodule.span (O K) (s:Set M)) : q x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem q hy)
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul r x _ hx => rw [show q (r • x) = _ from fibre_constant K M r x]; exact V.smul_mem _ hx
  apply Module.finite_def.mpr
  refine ⟨s.image q,top_unique ?_⟩
  intro z _
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (atX K M) z
  exact gen x (by rw [hs]; trivial)


end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
