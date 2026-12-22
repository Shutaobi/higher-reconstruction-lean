import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedProjectedFold31

/-! The specified original Fold factorization and the chosen lift of
the specified original PV map differ by an actual degree -1 boundary
in the original marked Hom complex. This is a chain-representative
comparison for this arrow only, not a comparison of dg enhancements. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open DiagonalClasses (cls cls_eq pick cls_pick)
open DiagonalEnriched (boundary_at)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "N₀" => Coh.residue R

theorem projectedSelected_throughFold31_boundary
    (x : S.model.dg.ZMap (S.coh.atModule M₀) (S.coh.atModule E₀) 0)
    (y : S.model.dg.ZMap (S.coh.atModule E₀) (S.coh.atModule N₀) 0)
    (hx : cls (S.model.dg.hom (S.coh.atModule M₀) (S.coh.atModule E₀)) 0 x =
      S.coh.fromMap (M:=M₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap)
    (hy : cls (S.model.dg.hom (S.coh.atModule E₀) (S.coh.atModule N₀)) 0 y =
      S.coh.fromMap (M:=E₀) (N:=N₀) (SYStalk.FoldPV.entryAug s h hb)) :
    ∃ bdy : (S.model.dg.hom (S.coh.atModule M₀) (S.coh.atModule N₀)).X (-1),
      (S.model.dg.hom (S.coh.atModule M₀) (S.coh.atModule N₀)).d (-1) bdy =
        (S.model.dg.zcomp (zero_add (0:ℤ)) y x).val -
          (pick _ 0 (S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb))).val := by
  let D := S.model.dg.hom (S.coh.atModule M₀) (S.coh.atModule N₀)
  let f : DiagonalClasses.H D 0 := S.coh.fromMap (M:=M₀) (N:=N₀) (s.comparison h hb)
  let z : DiagonalClasses.cycles D 0 := S.model.dg.zcomp (zero_add (0:ℤ)) y x
  have he : cls D 0 z = cls D 0 (pick D 0 f) :=
    (projectedSelected_throughFold31 S s h hb x y hx hy).trans (cls_pick f).symm
  have hbdy := (cls_eq z (pick D 0 f)).mp he
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) _).mp hbdy

#print axioms projectedSelected_throughFold31_boundary
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
