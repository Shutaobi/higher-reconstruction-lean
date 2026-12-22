import HigherReconstruction.DiagonalBRTVOriginalProjectiveStalk31
import HigherReconstruction.DiagonalBRTVTargetMiddlePrimitive31

/-!
A genuine positive generator at a finite-projective stalk label in
the exact original Raw singularity target. We choose one identity
primitive obtained from the actual literal projection; it is not
claimed to be the designated primitive of a different dg model.
The actual signed word through this label bounds the closed product.
-/
noncomputable section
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
local notation "T₀" => U.singular.model.dg
local notation "ι" => U.singular.coh.atModule

def Raw.actualProjectiveStalkEpsilon31 (P : Coh R) [Module.Projective R P.M] :
    ((T₀).hom (ι P) (ι P)).X (-1) :=
  Classical.choose (U.projectiveStalk_target_primitive_exists31 nz P)

theorem Raw.actualProjectiveStalkEpsilon_d31 (P : Coh R) [Module.Projective R P.M] :
    ((T₀).hom (ι P) (ι P)).d (-1) (U.actualProjectiveStalkEpsilon31 nz P) = (T₀).id (ι P) :=
  Classical.choose_spec (U.projectiveStalk_target_primitive_exists31 nz P)

theorem Raw.actualProjectiveStalk_positive_exact31 {M N P : Coh R} [Module.Projective R P.M]
    {p q n : ℤ} (d : p+q=n) (g : ((T₀).hom (ι P) (ι N)).X p)
    (f : ((T₀).hom (ι M) (ι P)).X (q+1))
    (hg : ((T₀).hom (ι P) (ι N)).d p g = 0) (hf : ((T₀).hom (ι M) (ι P)).d (q+1) f = 0) :
    ((T₀).hom (ι M) (ι N)).d n (DiagonalWeights.twist p
      ((T₀).m d g ((T₀).m (a:=ι M) (b:=ι P) (c:=ι P)
        (show (-1:ℤ)+(q+1)=q by omega) (U.actualProjectiveStalkEpsilon31 nz P) f))) =
      (T₀).m (show p+(q+1)=n+1 by omega) g f :=
  targetMiddlePrimitive_boundary31 T₀ d g f hg hf (U.actualProjectiveStalkEpsilon31 nz P)
    (U.actualProjectiveStalkEpsilon_d31 nz P)

#print axioms Raw.actualProjectiveStalkEpsilon31
#print axioms Raw.actualProjectiveStalkEpsilon_d31
#print axioms Raw.actualProjectiveStalk_positive_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
