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

theorem selectedFoldEntry_reps_of_backwardEmbedding31 :
    let C₀ : Coh R := s.cokernel (point hb)
    let E₀ : Coh R := s.entryCok (Z2.fold (point hb))
    let K₀ : Coh R := Coh.residue R
    let SC := S.coh.atModule C₀
    let SE := S.coh.atModule E₀
    let SK := S.coh.atModule K₀
    let DCE := S.model.dg.hom SC SE
    let DEK := S.model.dg.hom SE SK
    let WCE := (T.full G.obj).hom SC SE
    let WEK := (T.full G.obj).hom SE SK
    let GCE : Chain DCE WCE := G.arrow.f SC SE
    let GEK : Chain DEK WEK := G.arrow.f SE SK
    let fCE : C₀.M →ₗ[R] E₀.M := (s.isoCok (point hb)).toLinearMap
    let fEK : E₀.M →ₗ[R] K₀.M :=
      (s.comparison h hb).comp ((s.isoCok (point hb)).symm.toLinearMap)
    ∀ (wCE : cycles WCE 0) (wEK : cycles WEK 0),
      onH GCE 0 (S.coh.fromMap (M:=C₀) (N:=E₀) fCE) = cls WCE 0 wCE →
      onH GEK 0 (S.coh.fromMap (M:=E₀) (N:=K₀) fEK) = cls WEK 0 wEK →
      ∃ (x : cycles DCE 0) (y : cycles DEK 0)
        (bCE : WCE.X (-1)) (bEK : WEK.X (-1)),
        cls DCE 0 x = S.coh.fromMap (M:=C₀) (N:=E₀) fCE ∧
        cls DEK 0 y = S.coh.fromMap (M:=E₀) (N:=K₀) fEK ∧
        WCE.d (-1) bCE = wCE.val - GCE.app 0 x.val ∧
        WEK.d (-1) bEK = wEK.val - GEK.app 0 y.val := by
  dsimp only
  intro wCE wEK nCE nEK
  let C : Coh R := s.cokernel (point hb)
  let E : Coh R := s.entryCok (Z2.fold (point hb))
  let K : Coh R := Coh.residue R
  let SC := S.coh.atModule C
  let SE := S.coh.atModule E
  let SK := S.coh.atModule K
  let f : C.M →ₗ[R] E.M := (s.isoCok (point hb)).toLinearMap
  let g : E.M →ₗ[R] K.M :=
    (s.comparison h hb).comp ((s.isoCok (point hb)).symm.toLinearMap)
  obtain ⟨x,hx,bc,hbc⟩ := rep_of_backwardQuasi31 (M:=C) (N:=E)
    S.coh (G.arrow.f SC SE) (G.arrow.quasi SC SE) f wCE nCE
  obtain ⟨y,hy,be,hbe⟩ := rep_of_backwardQuasi31 (M:=E) (N:=K)
    S.coh (G.arrow.f SE SK) (G.arrow.quasi SE SK) g wEK nEK
  exact ⟨x,y,bc,be,hx,hy,hbc,hbe⟩

#print axioms selectedFoldEntry_reps_of_backwardEmbedding31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
