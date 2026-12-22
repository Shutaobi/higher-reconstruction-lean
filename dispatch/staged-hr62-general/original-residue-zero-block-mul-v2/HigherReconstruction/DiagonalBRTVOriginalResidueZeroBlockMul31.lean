import HigherReconstruction.DiagonalBRTVOriginalResidueZeroBlock31
import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycleMul31

/-!
The exact original residue mark satisfies the zero-generator identity
and multiplication equations at every pair of degrees. This is the
single-label pre-quotient restriction; no other original object is
assigned a map here.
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
local notation "A₀" => object K₀
local notation "a₀" => S.coh.atModule K₀

omit [Fintype I] in
theorem originalResidueZeroBlock_identity31 :
    originalResidueZeroBlock31 s h S K 0 (ULift.up (idHom A₀)) = S.model.dg.id a₀ :=
  (originalResidueZeroBlock_read31 s h S K (idHom A₀)).trans (originalResidueEndCycle_one31 s h S)

private theorem residueRegradeZero31 {p q : ℤ} (e : p=q) :
    regrade e (0 : Homogeneous (object (Coh.residue R)) (object (Coh.residue R)) p) = 0 := by
  cases e
  exact regrade_refl_word _

omit [Fintype I] in
theorem originalResidueZeroBlock_mul31 {p q n : ℤ} (e : q+p=n)
    (g : Homogeneous A₀ A₀ q) (f : Homogeneous A₀ A₀ p) :
    originalResidueZeroBlock31 s h S K n (ULift.up (regrade ((add_comm p q).trans e) (compose g f))) =
      S.model.dg.m (a:=a₀) (b:=a₀) (c:=a₀) e
        (originalResidueZeroBlock31 s h S K q (ULift.up g))
        (originalResidueZeroBlock31 s h S K p (ULift.up f)) := by
  by_cases hp : p=0
  · by_cases hq : q=0
    · subst p
      subst q
      cases e
      have hr : regrade ((add_comm (0:ℤ) 0).trans (rfl : (0:ℤ)+0=0+0)) (compose g f) =
          compose g f := regrade_refl_word _
      change originalResidueZeroBlock31 s h S K 0
        (ULift.up (regrade ((add_comm (0:ℤ) 0).trans (rfl : (0:ℤ)+0=0+0)) (compose g f))) = _
      rw [hr, originalResidueZeroBlock_read31 s h S K,
        originalResidueZeroBlock_read31 s h S K, originalResidueZeroBlock_read31 s h S K]
      exact originalResidueEndCycle_comp31 s h S (f 0) (g 0)
    · have hg : g=0 := actualStalkHom_nonzero_eq_zero31 q hq g
      have hc0 : compose (0 : Homogeneous A₀ A₀ q) f = 0 := by
        simpa only [zero_smul] using (comp_smul_left (0:R) g f)
      have hc : compose g f = 0 := (congrArg (fun g' => compose g' f) hg).trans hc0
      have ho : originalResidueZeroBlock31 s h S K q (ULift.up g) = 0 :=
        (congrArg (fun g' => originalResidueZeroBlock31 s h S K q (ULift.up g')) hg).trans
          (map_zero (originalResidueZeroBlock31 s h S K q))
      rw [hc, residueRegradeZero31, ho, map_zero, LinearMap.zero_apply]
      exact map_zero (originalResidueZeroBlock31 s h S K n)
  · have hf : f=0 := actualStalkHom_nonzero_eq_zero31 p hp f
    have hc0 : compose g (0 : Homogeneous A₀ A₀ p) = 0 := by
      simpa only [zero_smul] using (comp_smul_right (0:R) g f)
    have hc : compose g f = 0 := (congrArg (compose g) hf).trans hc0
    have ho : originalResidueZeroBlock31 s h S K p (ULift.up f) = 0 :=
      (congrArg (fun f' => originalResidueZeroBlock31 s h S K p (ULift.up f')) hf).trans
        (map_zero (originalResidueZeroBlock31 s h S K p))
    rw [hc, residueRegradeZero31, ho, map_zero]
    exact map_zero (originalResidueZeroBlock31 s h S K n)

#print axioms originalResidueZeroBlock_identity31
#print axioms originalResidueZeroBlock_mul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
