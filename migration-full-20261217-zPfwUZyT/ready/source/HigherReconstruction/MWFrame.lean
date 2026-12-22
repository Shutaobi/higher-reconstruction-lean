import HigherReconstruction.KIFrame
import HigherReconstruction.GUEven
import HigherReconstruction.DiagonalBRTVUnfold

/-!
# Any free periodic probe in the chosen category gives an actual finite matrix frame

Read the two components in degrees -1 and 0, not 1 and 0. Every
linear coordinate choice below leaves the cokernel module equal
to the original literal cokernel, not merely isomorphic to a
hypothetical representative produced by an unrelated realization.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita DiagonalRight DiagonalRect
open FiniteQuotient.Recognition.Periodic
universe u
set_option maxHeartbeats 1600000
set_option maxRecDepth 8600
set_option synthInstance.maxHeartbeats 175000
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  (h : Hyp S R) (V : Probe S (AddMonoidAlgebra.single 1 h.w))

abbrev probeSlots (j : ℤ) := Fintype.card (Fold.Row V j)

def coeffs (j : ℤ) : V.obj.part j ≃ₗ[S] (Fin (probeSlots h V j) → S) :=
  ((Fold.basis V j).reindex (Fintype.equivFin _)).equivFun

local notation "e₀" => coeffs h V 0
local notation "e₁" => coeffs h V (-1)

def coded : MF S h.w (probeSlots h V (-1)) (probeSlots h V 0) where
  d₀ := (e₁).toLinearMap.comp ((Fold.d₀ V).comp (e₀).symm.toLinearMap)
  d₁ := (e₀).toLinearMap.comp ((Fold.d₁ V).comp (e₁).symm.toLinearMap)
  d₀₁ x := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,Fold.square',map_smul,LinearEquiv.apply_symm_apply]
  d₁₀ x := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,Fold.square,map_smul,LinearEquiv.apply_symm_apply]

def originalFrame : letI := modR h V; Frame (h:=h) (coded h V) (Fold.cok V) := by
  letI := modR h V
  refine ⟨⟨(coded h V).d₁,(LinearMap.range (Fold.d₁ V)).mkQ.comp (e₀).symm.toLinearMap,
    ?_,?_,?_⟩,rfl⟩
  · intro x y he
    apply h.cancel _
    exact ((coded h V).d₀₁ x).symm.trans
      ((congrArg (coded h V).d₀ he).trans ((coded h V).d₀₁ y))
  · exact (Submodule.mkQ_surjective _).comp (e₀).symm.surjective
  · intro x
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨e₁ y,?_⟩
      change e₀ (Fold.d₁ V ((e₁).symm (e₁ y))) = x
      rw [LinearEquiv.symm_apply_apply,hy,LinearEquiv.apply_symm_apply]
    · rintro ⟨y,rfl⟩
      refine ⟨(e₁).symm y,?_⟩
      exact ((e₀).symm_apply_apply _).symm

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.probeSlots
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.coeffs
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.coded
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.originalFrame
