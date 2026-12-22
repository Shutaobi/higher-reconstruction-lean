import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycle31

/-!
The degree-zero cycle section of the exact original residue mark
preserves strict multiplication and the identity, before taking H⁰.
This is for that one real object, not an assumption of a full Table map.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)

local notation "K₀" => Coh.residue R
private abbrev ordinaryResidueEnd31 (R : Type u) [CommRing R] [IsLocalRing R] :=
  (Coh.residue R).M →ₗ[R] (Coh.residue R).M

local notation "End₀" => ordinaryResidueEnd31 R

omit [Fintype I] in
theorem originalResidueEndCoeff_comp31 (f g : End₀) :
    originalResidueEndCoeff31 s h (g.comp f) =
      originalResidueEndCoeff31 s h g * originalResidueEndCoeff31 s h f := by
  let c := originalResidueEndCoeff31 s h f
  let d := originalResidueEndCoeff31 s h g
  have hf : f = (algebraMap k R c) • (LinearMap.id : End₀) := originalResidueEnd_scalar31 s h f
  have hg : g = (algebraMap k R d) • (LinearMap.id : End₀) := originalResidueEnd_scalar31 s h g
  have hgf : g.comp f = (algebraMap k R (d*c)) • (LinearMap.id : End₀) := by
    apply LinearMap.ext
    intro x
    calc
      _ = (algebraMap k R d) • (f x) := congrArg (fun l : End₀ => l (f x)) hg
      _ = (algebraMap k R d) • ((algebraMap k R c) • x) :=
        congrArg (fun y : (K₀).M => (algebraMap k R d) • y) (congrArg (fun l : End₀ => l x) hf)
      _ = (algebraMap k R (d*c)) • x := by rw [smul_smul, map_mul]
  exact (congrArg (originalResidueEndCoeff31 s h) hgf).trans
    (originalResidueEndCoeff_scalar31 s h (d*c))

variable (S : Singularity k R)
local notation "a₀" => S.coh.atModule K₀

omit [Fintype I] in
theorem originalResidueEndCycle_one31 :
    (originalResidueEndCycle31 s h S (LinearMap.id : End₀)).val = S.model.dg.id a₀ := by
  have hc : originalResidueEndCoeff31 s h (LinearMap.id : End₀) = 1 := map_one (s.residueIso h)
  change originalResidueEndCoeff31 s h (LinearMap.id : End₀) • S.model.dg.id a₀ = S.model.dg.id a₀
  rw [hc, one_smul]

omit [Fintype I] in
theorem originalResidueEndCycle_comp31 (f g : End₀) :
    (originalResidueEndCycle31 s h S (g.comp f)).val =
      S.model.dg.m (a:=a₀) (b:=a₀) (c:=a₀) (zero_add (0:ℤ))
        (originalResidueEndCycle31 s h S g).val (originalResidueEndCycle31 s h S f).val := by
  let U := S.model.dg.id a₀
  let μ := S.model.dg.m (a:=a₀) (b:=a₀) (c:=a₀) (zero_add (0:ℤ))
  have hu : μ U U = U := (S.model.dg.unit U).1
  change originalResidueEndCoeff31 s h (g.comp f) • U =
    μ (originalResidueEndCoeff31 s h g • U) (originalResidueEndCoeff31 s h f • U)
  rw [originalResidueEndCoeff_comp31 s h f g]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, hu]
  exact congrArg (fun c : k => c • U) (mul_comm (originalResidueEndCoeff31 s h g) (originalResidueEndCoeff31 s h f))

#print axioms originalResidueEndCoeff_comp31
#print axioms originalResidueEndCycle_one31
#print axioms originalResidueEndCycle_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
