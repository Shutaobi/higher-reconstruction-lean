import HigherReconstruction.DiagonalBRTVOriginalClosedIngressPrecomp31
import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulRawHZeroSquare31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! Expose the small typed raw target of the actual restriction
square before whiskering it. The target on the same R arrow
is the original π-restricted closed cycle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTableHZeroUp31 strictConeFunctorHZero31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

def nativeWordAllKoszulRawTarget31 :
    BoundedCoh R ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  Table.originalClosedIngressPrecomp31 (actualKoszulCohsTable31 F) (nativeKoszulFunctor31 s) id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)

def nativeWordAllKoszulRawTargetFac31 :
    nativeWordAllKoszulRawTarget31 s ⋙ liftTableHZeroUp31 (actualKoszulCohsTable31 F) ≅
      nativeKoszulFunctor31 s ⋙ nativeAllKoszulFullRawLiftedHZero31 F := by
  let p := nativeKoszulFunctor31 s
  let j := liftTableHZeroUp31 (actualKoszulCohsTable31 F)
  let e : nativeWordAllKoszulRawTarget31 s = p ⋙ nativeAllKoszulFullRawHZero31 F :=
    Table.originalClosedIngressPrecomp_eq31 (actualKoszulCohsTable31 F) p id
      (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
  exact Functor.isoWhiskerRight (eqToIso e) j ≪≫ Functor.associator p (nativeAllKoszulFullRawHZero31 F) j

def nativeWordAllKoszulRawPublishedSquare31 :
    nativeBoundedZeroHZeroFromChain31 k Kᵣ ⋙
      strictConeFunctorHZero31 (nativeKoszulRestrictionZeroStrict31 s Kᵣ) ≅
      nativeKoszulFunctor31 s ⋙ nativeAllKoszulFullRawLiftedHZero31 F := by
  let e : nativeBoundedZeroHZeroFromChain31 k Kᵣ ⋙
      strictConeFunctorHZero31 (nativeKoszulRestrictionZeroStrict31 s Kᵣ) ≅
      nativeWordAllKoszulRawTarget31 s ⋙ liftTableHZeroUp31 (actualKoszulCohsTable31 F) :=
    nativeWordAllKoszulRawHZeroSquare31 s
  exact e ≪≫ nativeWordAllKoszulRawTargetFac31 s

#print axioms nativeWordAllKoszulRawTarget31
#print axioms nativeWordAllKoszulRawTargetFac31
#print axioms nativeWordAllKoszulRawPublishedSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
