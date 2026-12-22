import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVSYStalkFoldPV
import HigherReconstruction.DiagonalMoritaCompose

/-!
The one-sided strict target readback of the original PV map through
the specified Fold--cokernel isomorphism. The target is the given
singularity model, not the first Yoneda window itself. The two actual
target cycle representatives are input; this file does not choose them
from cohomology or use a comparison functor whose existence is pending.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open DiagonalClasses (cls)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "K₀" => Coh.residue R

theorem projectedSelected_throughFold31
    (x : S.model.dg.ZMap (S.coh.atModule C₀) (S.coh.atModule E₀) 0)
    (y : S.model.dg.ZMap (S.coh.atModule E₀) (S.coh.atModule K₀) 0)
    (hx : cls (S.model.dg.hom (S.coh.atModule C₀) (S.coh.atModule E₀)) 0 x =
      S.coh.fromMap (M:=C₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap)
    (hy : cls (S.model.dg.hom (S.coh.atModule E₀) (S.coh.atModule K₀)) 0 y =
      S.coh.fromMap (M:=E₀) (N:=K₀) (SYStalk.FoldPV.entryAug s h hb)) :
    cls (S.model.dg.hom (S.coh.atModule C₀) (S.coh.atModule K₀)) 0
        (S.model.dg.zcomp (zero_add (0:ℤ)) y x) =
      S.coh.fromMap (M:=C₀) (N:=K₀) (s.comparison h hb) := by
  let f := (s.isoCok (point hb)).toLinearMap
  let g := SYStalk.FoldPV.entryAug s h hb
  have hgf : g.comp f = s.comparison h hb := by
    apply LinearMap.ext
    intro w
    change s.comparison h hb ((s.isoCok (point hb)).symm ((s.isoCok (point hb)) w)) =
      s.comparison h hb w
    rw [LinearEquiv.symm_apply_apply]
  calc
    _ = S.model.dg.comp (zero_add (0:ℤ))
        (cls (S.model.dg.hom (S.coh.atModule E₀) (S.coh.atModule K₀)) 0 y)
        (cls (S.model.dg.hom (S.coh.atModule C₀) (S.coh.atModule E₀)) 0 x) :=
      (S.model.dg.comp_cls (zero_add (0:ℤ)) y x).symm
    _ = S.model.dg.comp (zero_add (0:ℤ))
        (S.coh.fromMap (M:=E₀) (N:=K₀) g) (S.coh.fromMap (M:=C₀) (N:=E₀) f) :=
      congrArg₂ (S.model.dg.comp (zero_add (0:ℤ))) hy hx
    _ = S.coh.fromMap (M:=C₀) (N:=K₀) (g.comp f) := (S.coh.mul (M:=C₀) (N:=E₀) (T:=K₀) f g).symm
    _ = _ := congrArg (S.coh.fromMap (M:=C₀) (N:=K₀)) hgf

#print axioms projectedSelected_throughFold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
