import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycle31
import HigherReconstruction.DiagonalBRTVActualStalkHomConcentrated31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEval31

/-!
The truthfully one-label restriction of onZero in the original S.
It is defined on the actual native length-zero block, in every integer
degree, and sends the original residue identity to the target identity.
No maps involving a different marked label are defined here.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (S : Singularity k R) (K : BoundedCoh R → Prop)
local notation "K₀" => Coh.residue R
private abbrev ordinaryResidueEnd31 (R : Type u) [CommRing R] [IsLocalRing R] :=
  (Coh.residue R).M →ₗ[R] (Coh.residue R).M

local notation "End₀" => ordinaryResidueEnd31 R
local notation "A₀" => object K₀
local notation "a₀" => S.coh.atModule K₀
local notation "D₀" => S.model.dg.hom a₀ a₀

omit [Fintype I] in
private theorem originalResidueEndCoeff_add31 (f g : End₀) :
    originalResidueEndCoeff31 s h (f+g) =
      originalResidueEndCoeff31 s h f + originalResidueEndCoeff31 s h g :=
  map_add (s.residueIso h) (f (1 : R ⧸ IsLocalRing.maximalIdeal R))
    (g (1 : R ⧸ IsLocalRing.maximalIdeal R))

omit [Fintype I] in
private theorem originalResidueEndCoeff_Rsmul31 (c : k) (f : End₀) :
    originalResidueEndCoeff31 s h ((algebraMap k R c) • f) =
      c * originalResidueEndCoeff31 s h f := by
  let a := originalResidueEndCoeff31 s h f
  have hf := originalResidueEnd_scalar31 s h f
  have hh : (algebraMap k R c) • f =
      (algebraMap k R (c*a)) • (LinearMap.id : End₀) := by
    calc
      _ = (algebraMap k R c) • ((algebraMap k R a) • (LinearMap.id : End₀)) :=
        congrArg (fun z : End₀ => (algebraMap k R c) • z) hf
      _ = _ := by rw [smul_smul, map_mul]
  exact (congrArg (originalResidueEndCoeff31 s h) hh).trans (originalResidueEndCoeff_scalar31 s h (c*a))

def originalResidueZeroBlock31 (q : ℤ) :
    (block k K A₀ 0 A₀ q : Type (u+1)) →ₗ[k] (D₀).X q := by
  by_cases hq : q=0
  · subst q
    exact
      { toFun := fun z => (originalResidueEndCycle31 s h S (z.down 0)).val
        map_add' := by
          intro z w
          change originalResidueEndCoeff31 s h (z.down 0 + w.down 0) • S.model.dg.id a₀ =
            (originalResidueEndCoeff31 s h (z.down 0) • S.model.dg.id a₀) +
              (originalResidueEndCoeff31 s h (w.down 0) • S.model.dg.id a₀)
          rw [originalResidueEndCoeff_add31 s h, add_smul]
        map_smul' := by
          intro c z
          change originalResidueEndCoeff31 s h ((algebraMap k R c) • (z.down 0)) • S.model.dg.id a₀ =
            c • (originalResidueEndCoeff31 s h (z.down 0) • S.model.dg.id a₀)
          rw [originalResidueEndCoeff_Rsmul31 s h, smul_smul] }
  · exact 0

omit [Fintype I] in
theorem originalResidueZeroBlock_read31 (f : Homogeneous A₀ A₀ 0) :
    originalResidueZeroBlock31 s h S K 0 (ULift.up f) =
      (originalResidueEndCycle31 s h S (f 0)).val := by
  simp [originalResidueZeroBlock31]

omit [Fintype I] in
theorem originalResidueZeroBlock_off31 (q : ℤ) (hq : q ≠ 0) :
    originalResidueZeroBlock31 s h S K q = 0 := by
  simp [originalResidueZeroBlock31,hq]

omit [Fintype I] in
theorem originalResidueZeroBlock_d31 (q : ℤ) (f : Homogeneous A₀ A₀ q) :
    (D₀).d q (originalResidueZeroBlock31 s h S K q (ULift.up f)) =
      originalResidueZeroBlock31 s h S K (q+1) (ULift.up (delta q f)) := by
  rw [actualStalkHom_delta_zero31 q f]
  have hzero : originalResidueZeroBlock31 s h S K (q+1)
      (ULift.up (0 : Homogeneous A₀ A₀ (q+1))) = 0 :=
    map_zero (originalResidueZeroBlock31 s h S K (q+1))
  rw [hzero]
  by_cases hq : q=0
  · subst q
    rw [originalResidueZeroBlock_read31 s h S K]
    exact (originalResidueEndCycle31 s h S (f 0)).property
  · rw [originalResidueZeroBlock_off31 s h S K q hq, LinearMap.zero_apply, map_zero]

#print axioms originalResidueZeroBlock_read31
#print axioms originalResidueZeroBlock_off31
#print axioms originalResidueZeroBlock_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
