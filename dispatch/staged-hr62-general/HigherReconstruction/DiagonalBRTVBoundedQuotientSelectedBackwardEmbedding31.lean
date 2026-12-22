import HigherReconstruction.DiagonalBRTVBoundedQuotientProjectionBackwardLift31
import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVEntryCok
import HigherReconstruction.DiagonalEnhancementFull

/-!
The actual original Fold/entry endpoint labels for a given backward
strict dg embedding. Only the two indicated Hom quasi-isomorphisms are
used. The reference rows and H-zero normalization are prescribed at
these endpoints, not proofs of existence of original target cycles.
This file does not construct the backward embedding or assert that
the project has instantiated it with the original singular target.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open DiagonalClasses (cycles cls onH)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u v
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
variable {O : Type v} (T : Table.{u,u,v} k O) (G : S.model.dg.Embedding T)

local notation "C₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "K₀" => Coh.residue R
local notation "SC" => S.coh.atModule C₀
local notation "SE" => S.coh.atModule E₀
local notation "SK" => S.coh.atModule K₀
local notation "DCE" => S.model.dg.hom SC SE
local notation "DEK" => S.model.dg.hom SE SK
local notation "WCE" => T.hom (G.obj SC) (G.obj SE)
local notation "WEK" => T.hom (G.obj SE) (G.obj SK)
local notation "GCE" => G.arrow.f SC SE
local notation "GEK" => G.arrow.f SE SK
local notation "fCE" => (s.isoCok (point hb)).toLinearMap
/- The literal definition of FoldPV.entryAug; independent of the
later cohomology computation on that product. -/
local notation "fEK" => (s.comparison h hb).comp (s.isoCok (point hb)).symm.toLinearMap

theorem selectedFoldEntry_reps_of_backwardEmbedding31
    (wCE : cycles WCE 0) (wEK : cycles WEK 0)
    (nCE : onH GCE 0 (S.coh.fromMap (M:=C₀) (N:=E₀) fCE) = cls WCE 0 wCE)
    (nEK : onH GEK 0 (S.coh.fromMap (M:=E₀) (N:=K₀) fEK) = cls WEK 0 wEK) :
    ∃ (x : cycles DCE 0) (y : cycles DEK 0)
      (bCE : (WCE).X (-1)) (bEK : (WEK).X (-1)),
      cls DCE 0 x = S.coh.fromMap (M:=C₀) (N:=E₀) fCE ∧
      cls DEK 0 y = S.coh.fromMap (M:=E₀) (N:=K₀) fEK ∧
      (WCE).d (-1) bCE = wCE.val - (GCE).app 0 x.val ∧
      (WEK).d (-1) bEK = wEK.val - (GEK).app 0 y.val := by
  obtain ⟨x,hx,bc,hbc⟩ := rep_of_backwardQuasi31 (M:=C₀) (N:=E₀)
    S.coh GCE (G.arrow.quasi SC SE) fCE wCE nCE
  obtain ⟨y,hy,be,hbe⟩ := rep_of_backwardQuasi31 (M:=E₀) (N:=K₀)
    S.coh GEK (G.arrow.quasi SE SK) fEK wEK nEK
  exact ⟨x,y,bc,be,hx,hy,hbc,hbe⟩

#print axioms selectedFoldEntry_reps_of_backwardEmbedding31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
