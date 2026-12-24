import HigherReconstruction.PaperJoins.Sec051TrueAllCofiniteCentralAndMaximalOriginalSupportQuantifiers
import HigherReconstruction.PaperJoins.Sec051SameResolutionCofiniteGammaH1

/- Same original unreduced centre, same injective complex, arbitrary actual
cofinite central element in rad A. The comparison is identity on actual
torsion classes, not a new chosen parameter read or normalization. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
variable (s : OriginalMCMCoefficientStatement51 k R M P t)

-- The two radicals are proved equal by the previous original, noncommutative
-- support theorem; no new regularity or finite-length hypothesis on t.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
def originalLiteralGammaCofiniteRadicalEq51
    (c : Subalgebra.center R ((Standard.C R M).A k))
    (hc : (c : ((Standard.C R M).A k)) ∈ (⊥ : Ideal ((Standard.C R M).A k)).jacobson)
    (cofinite : Module.Finite k (((Standard.C R M).A k) ⧸
      LinearMap.range (LinearMap.mulLeft k (c : ((Standard.C R M).A k))))) :=
  letI : Module.Finite R ((Standard.C R M).A k) := originalLiteralH0IsFiniteOverBase51 k R M
  (originalLiteralH0SupportOfOdd51 s).trans
    (arbitraryCofiniteCentralRadical51 R ((Standard.C R M).A k) k c hc cofinite).symm

section SameResolution
variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E]
    [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F)
    (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (h1 : LinearMap.ker g = LinearMap.range f)
variable (c : Subalgebra.center R ((Standard.C R M).A k))
    (hc : (c : ((Standard.C R M).A k)) ∈ (⊥ : Ideal ((Standard.C R M).A k)).jacobson)
    (cofinite : Module.Finite k (((Standard.C R M).A k) ⧸
      LinearMap.range (LinearMap.mulLeft k (c : ((Standard.C R M).A k)))))

-- Native centre-linear equivalence on the same complex. Injectivity of
-- a resolution is not needed to prove this identity of torsion complexes.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
def originalLiteralGammaH1AtAnyCofinite51 :=
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) :=
    originalLiteralH0CentreIsNoetherian51 k R M
  gammaSameRadicalH1Equiv51
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) c
    (originalLiteralGammaCofiniteRadicalEq51 s c hc cofinite) f g h1

-- The actual k-structure of the original native read is the restriction
-- along k→R→Z on both sides; this gives the canonical full dual comparison.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
def originalLiteralGammaH1AtAnyCofiniteK51 :=
  letI : IsNoetherianRing (Subalgebra.center R ((Standard.C R M).A k)) :=
    originalLiteralH0CentreIsNoetherian51 k R M
  gammaSameRadicalH1EquivRestricted51
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) c
    (originalLiteralGammaCofiniteRadicalEq51 s c hc cofinite) f g h1 k
    ((algebraMap R (Subalgebra.center R ((Standard.C R M).A k))).comp (algebraMap k R))

#print axioms originalLiteralGammaCofiniteRadicalEq51
#print axioms originalLiteralGammaH1AtAnyCofinite51
#print axioms originalLiteralGammaH1AtAnyCofiniteK51
end SameResolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
