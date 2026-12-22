import HigherReconstruction.DiagonalBRTVSelectedOriginalScalarCycles31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleResidueCompose31

/-!
Strict scalar and selected-arrow composition on the actual two marks
in S. On the coker use the R-scalar cycle above; on the residue label
use the genuine ordinary residue endomorphism cycle. This proves both
sides on every degree of the actual target Hom, and the ordinary
source readback for actual maps out of the coker.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b) (S : Singularity k R)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R
local notation "κ" => R ⧸ IsLocalRing.maximalIdeal R
local notation "T₀" => S.model.dg
local notation "a₀" => S.coh.atModule C₀
local notation "b₀" => S.coh.atModule K₀

omit [Fintype I] in
theorem originalResidueEndCoeff_Rscalar31 (r : R) :
    originalResidueEndCoeff31 s h (originalCohScalar31 K₀ r) =
      originalResidueRead31 s h r := by
  change (s.residueIso h) (r • (1 : κ)) = _
  change (s.residueIso h) (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (r*1)) =
    (s.residueIso h) (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r)
  rw [mul_one]

theorem selectedOriginalScalar_natural_chain31 (q : ℤ) (r : R) (x : ((T₀).hom a₀ b₀).X q) :
    (T₀).m (a:=a₀) (b:=a₀) (c:=b₀) (add_zero q) x
        (selectedOriginalScalarCycle31 s h hb S r).val =
      (T₀).m (a:=a₀) (b:=b₀) (c:=b₀) (zero_add q)
        (originalResidueEndCycle31 s h S (originalCohScalar31 K₀ r)).val x := by
  change (T₀).m (add_zero q) x (originalResidueRead31 s h r • (T₀).id a₀) =
    (T₀).m (zero_add q) (originalResidueEndCoeff31 s h (originalCohScalar31 K₀ r) • (T₀).id b₀) x
  rw [originalResidueEndCoeff_Rscalar31, map_smul, ((T₀).unit x).2,
    map_smul, LinearMap.smul_apply, ((T₀).unit x).1]

theorem selectedOriginalScalar_ordinary_comp31 (r : R)
    (f : (C₀).M →ₗ[R] (K₀).M) :
    f.comp (originalCohScalar31 C₀ r) =
      (algebraMap k R (originalResidueRead31 s h r)) • f := by
  apply LinearMap.ext
  intro x
  let c := originalResidueRead31 s h r
  have hm := originalCohScalar_residue_mem31 (r-algebraMap k R c)
    (originalResidueRead_sub_mem31 s h r)
  have hz := LinearMap.congr_fun hm (f x)
  change (r-algebraMap k R c) • f x = 0 at hz
  rw [sub_smul,sub_eq_zero] at hz
  exact (map_smul f r x).trans hz

theorem selectedOriginalScalar_pre_cycle31 (r : R) (f : (C₀).M →ₗ[R] (K₀).M) :
    (originalProjectionCycle31 S (M:=C₀) (N:=K₀) (f.comp (originalCohScalar31 C₀ r))).val =
      (T₀).m (a:=a₀) (b:=a₀) (c:=b₀) (zero_add (0:ℤ))
        (originalProjectionCycle31 S (M:=C₀) (N:=K₀) f).val
        (selectedOriginalScalarCycle31 s h hb S r).val := by
  rw [selectedOriginalScalar_ordinary_comp31 s h hb r f, originalProjectionCycle_scalar31]
  let x := (originalProjectionCycle31 S (M:=C₀) (N:=K₀) f).val
  change originalResidueRead31 s h r • x =
    (T₀).m (add_zero (0:ℤ)) x (originalResidueRead31 s h r • (T₀).id a₀)
  rw [map_smul, ((T₀).unit x).2]

#print axioms originalResidueEndCoeff_Rscalar31
#print axioms selectedOriginalScalar_natural_chain31
#print axioms selectedOriginalScalar_pre_cycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
