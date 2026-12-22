import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleSection31
import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycle31

/-!
The selected linear sections for ordinary maps into/out of the original
residue label compose strictly with the actual scalar cycle on that
label. This is not an assertion that two arbitrary sections compose.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (S : Singularity k R)
local notation "T₀" => S.model.dg
local notation "ι" => S.coh.atModule
local notation "K₀" => Coh.residue R
private abbrev ordinaryResidueEnd31 (R : Type u) [CommRing R] [IsLocalRing R] :=
  (Coh.residue R).M →ₗ[R] (Coh.residue R).M

local notation "End₀" => ordinaryResidueEnd31 R

omit [Fintype I] in
theorem originalProjectionCycle_post_residue31 {M : Coh R}
    (f : M.M →ₗ[R] (K₀).M) (g : End₀) :
    (originalProjectionCycle31 S (M:=M) (N:=K₀) (g.comp f)).val =
      (T₀).m (a:=ι M) (b:=ι K₀) (c:=ι K₀) (zero_add (0:ℤ))
        (originalResidueEndCycle31 s h S g).val (originalProjectionCycle31 S (M:=M) (N:=K₀) f).val := by
  let c := originalResidueEndCoeff31 s h g
  have hg : g = (algebraMap k R c) • (LinearMap.id : End₀) :=
    originalResidueEnd_scalar31 s h g
  have hf : g.comp f = (algebraMap k R c) • f := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun y : End₀ => y (f x)) hg
  have hz := (congrArg (originalProjectionCycle31 S (M:=M) (N:=K₀)) hf).trans
    (originalProjectionCycle_scalar31 S (M:=M) (N:=K₀) c f)
  let z := (originalProjectionCycle31 S (M:=M) (N:=K₀) f).val
  let a := (T₀).id (ι K₀)
  calc
    _ = c • z := congrArg Subtype.val hz
    _ = _ := by
      change c • z = (T₀).m (a:=ι M) (b:=ι K₀) (c:=ι K₀) (zero_add (0:ℤ)) (c • a) z
      rw [map_smul, LinearMap.smul_apply, ((T₀).unit z).1]

omit [Fintype I] in
theorem originalProjectionCycle_pre_residue31 {M : Coh R}
    (g : (K₀).M →ₗ[R] M.M) (f : End₀) :
    (originalProjectionCycle31 S (M:=K₀) (N:=M) (g.comp f)).val =
      (T₀).m (a:=ι K₀) (b:=ι K₀) (c:=ι M) (zero_add (0:ℤ))
        (originalProjectionCycle31 S (M:=K₀) (N:=M) g).val (originalResidueEndCycle31 s h S f).val := by
  let c := originalResidueEndCoeff31 s h f
  have hf : f = (algebraMap k R c) • (LinearMap.id : End₀) :=
    originalResidueEnd_scalar31 s h f
  have hg : g.comp f = (algebraMap k R c) • g := by
    apply LinearMap.ext
    intro x
    change g (f x) = (algebraMap k R c) • g x
    exact (congrArg g (congrArg (fun y : End₀ => y x) hf)).trans
      (map_smul g (algebraMap k R c) x)
  have hz := (congrArg (originalProjectionCycle31 S (M:=K₀) (N:=M)) hg).trans
    (originalProjectionCycle_scalar31 S (M:=K₀) (N:=M) c g)
  let z := (originalProjectionCycle31 S (M:=K₀) (N:=M) g).val
  let a := (T₀).id (ι K₀)
  calc
    _ = c • z := congrArg Subtype.val hz
    _ = _ := by
      change c • z = (T₀).m (a:=ι K₀) (b:=ι K₀) (c:=ι M) (zero_add (0:ℤ)) z (c • a)
      rw [map_smul, ((T₀).unit z).2]

#print axioms originalProjectionCycle_post_residue31
#print axioms originalProjectionCycle_pre_residue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
