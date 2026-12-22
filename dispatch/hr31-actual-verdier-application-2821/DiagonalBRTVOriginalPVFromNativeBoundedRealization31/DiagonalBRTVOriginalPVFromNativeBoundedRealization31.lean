import HigherReconstruction.DiagonalBRTVOriginalPVFromNativeStalkRealization31

/-! Construct the comparison out of the actual second quotient from a
marked comparison *before* localization.  The only inversion laws are
for quasi-isomorphisms and literal native perfect cones. All actual
derived denominators, including other roof representations, are
handled by the verified universal properties. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
set_option maxRecDepth 4700

/-- The canonical bounded comparison to the same genuine S, before
inverting any maps. Both preservation laws have literal native inputs. -/
structure OriginalNativeBoundedRealization31 (S : Singularity k R) where
  fromBounded : BoundedCoh R ⥤ OriginalTableHZero31 S.model
  quasi : (quasiIso R).IsInvertedBy fromBounded
  perfectCone : (perfectCone31 R).IsInvertedBy fromBounded
  ordinary : OriginalCohCat31.stalkFunctor31 R ⋙ fromBounded ≅ OriginalCohCat31.projectionFunctor31 S

namespace OriginalNativeBoundedRealization31
variable {S : Singularity k R} (J : OriginalNativeBoundedRealization31 S)

def first31 : FirstDerived R ⥤ OriginalTableHZero31 S.model :=
  Localization.Construction.lift J.fromBounded J.quasi

theorem first_fac31 : qAc R ⋙ J.first31 = J.fromBounded :=
  Localization.Construction.fac J.fromBounded J.quasi

theorem first_inverts_native_perfect_cones31 :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ J.first31) := by
  rw [J.first_fac31]
  exact J.perfectCone

def second31 : SecondDerived31 R ⥤ OriginalTableHZero31 S.model :=
  qPerfLift31 J.first31 J.first_inverts_native_perfect_cones31

theorem second_fac31 : qPerf31 R ⋙ J.second31 = J.first31 :=
  qPerf_lift_fac31 J.first31 J.first_inverts_native_perfect_cones31

def toStalk31 : OriginalNativeStalkRealization31 S where
  fromNative := J.second31
  ordinary :=
    let e : selectedCohNative31 R ⋙ J.second31 =
      OriginalCohCat31.stalkFunctor31 R ⋙ J.fromBounded := by
      simp only [selectedCohNative31, Functor.assoc, J.second_fac31, J.first_fac31]
    (eqToIso e) ≪≫ J.ordinary
end OriginalNativeBoundedRealization31

variable {I : Type u} [Fintype I] [IsLocalRing R] {F : P k I}
theorem originalKoszul_of_bounded_quotientRealization31 (s : Fibre k R F)
    (S : Singularity k R) (J : OriginalNativeBoundedRealization31 S) : Koszul s S :=
  originalKoszul_of_nativeStalkRealization31 s S J.toStalk31

#print axioms OriginalNativeBoundedRealization31.first_fac31
#print axioms OriginalNativeBoundedRealization31.second_fac31
#print axioms OriginalNativeBoundedRealization31.toStalk31
#print axioms originalKoszul_of_bounded_quotientRealization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
