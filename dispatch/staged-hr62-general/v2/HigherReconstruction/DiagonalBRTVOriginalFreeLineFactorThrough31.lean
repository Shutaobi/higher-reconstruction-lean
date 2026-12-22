import HigherReconstruction.DiagonalBRTVOriginalFreeLineProjection31
import HigherReconstruction.DiagonalEnhancementAction

/-!
H-zero arrows into and out of the original projected free rank-one
module, and the ordinary maps that factor through it. The vanishing
uses the actual Raw free-line projection, not an assumed global
comparison or an assertion about arbitrary perfect complexes.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (exacts onH)
universe u v w
variable {k : Type u} [Field k] {A : Type w} (L : Table.{u,v,w} k A)
variable {X Y Z : A}

theorem hzero_from_identZero31 (hX : L.ident X = 0) (f : L.Hom X Y 0) : f = 0 := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective f
  have hz : onH (post (L:=L) X z) 0 (L.ident X) = degreeZero (L:=L) z :=
    (postH (L:=L) (W:=X) z (L.ident X)).trans (unitH (L:=L) (degreeZero (L:=L) z)).2
  rw [hX, map_zero] at hz
  exact hz.symm

theorem hzero_to_identZero31 (hY : L.ident Y = 0) (f : L.Hom X Y 0) : f = 0 := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective f
  have hz : onH (pre (L:=L) Y z) 0 (L.ident Y) = degreeZero (L:=L) z :=
    (preH (L:=L) (W:=Y) z (L.ident Y)).trans (unitH (L:=L) (degreeZero (L:=L) z)).1
  rw [hY, map_zero] at hz
  exact hz.symm

theorem comp_zero_rightH031 (f : L.Hom Y Z 0) :
    L.comp (zero_add (0:ℤ)) f (0 : L.Hom X Y 0) = 0 := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom Y Z) 0).mkQ_surjective f
  exact (postH (L:=L) (W:=X) z (0 : L.Hom X Y 0)).symm.trans (map_zero _)

#print axioms hzero_from_identZero31
#print axioms hzero_to_identZero31
#print axioms comp_zero_rightH031
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
include nz

local notation "R₀" => SYStalk.FreeLineContraction31.freeLine R

theorem Raw.hzero_fromFreeLine_zero31 {Y : U.singular.model.Obj}
    (f : U.singular.model.dg.Hom (U.singular.coh.atModule R₀) Y 0) : f = 0 :=
  U.singular.model.dg.hzero_from_identZero31 (U.freeLineProjection_ident_zero31 nz) f

theorem Raw.hzero_toFreeLine_zero31 {Y : U.singular.model.Obj}
    (f : U.singular.model.dg.Hom Y (U.singular.coh.atModule R₀) 0) : f = 0 :=
  U.singular.model.dg.hzero_to_identZero31 (U.freeLineProjection_ident_zero31 nz) f

theorem Raw.fromMap_factorThrough_freeLine_zero31 {M N : Coh R}
    (f : M.M →ₗ[R] R) (g : R →ₗ[R] N.M) :
    U.singular.coh.fromMap (M:=M) (N:=N) (g.comp f) = 0 := by
  have hf : U.singular.coh.fromMap (M:=M) (N:=R₀) f = 0 :=
    U.hzero_toFreeLine_zero31 nz _
  rw [U.singular.coh.mul (M:=M) (N:=R₀) (T:=N) f g, hf]
  exact U.singular.model.dg.comp_zero_rightH031 _

#print axioms Raw.hzero_fromFreeLine_zero31
#print axioms Raw.hzero_toFreeLine_zero31
#print axioms Raw.fromMap_factorThrough_freeLine_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
