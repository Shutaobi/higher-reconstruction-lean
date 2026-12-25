import HROriginalKMD5ActualReducedSingularDiskRegular
import HROriginalKMD5ActualGenericA1OverLaurentBase

/-! Actual original singular axis. This wraps the native prime-regularity
criterion, literal quotient by the ambient Jacobian radical, one-dimensional
regular formal disk, unique point over D(t), and completed transverse A1 on
the literal localization at that point, over the Laurent field itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open HROriginalKMTargetSingularAxis
universe u
variable (K : Type u) [Field K] [CharZero K]

/-- Independent ordinary formal-geometry inputs. The last two fields are
only a ground-field square root of -360, available over the complex
numbers before any parameter is considered. -/
structure Original81NamedActualSingularGeometryInputs where
  jacobian : CharZeroFormalHypersurfaceJacobian_Matsumura_30_4_30_8.{u}
  disk : D5FormalAmbientRegular_032C_0AFS.{u}
  completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u}
  quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u}
  b : K
  hb : b^2 = (-360 : K)

variable (c : K)

/-- The reduced singular locus is an actual regular one-dimensional formal
disk. The generic transverse statement is about the completion of the
actual target at its literal generic singular prime, already over K((t)). -/
structure ActualOriginal81SingularAndTransverseGeometry : Prop where
  singularAxis :
    {p : PrimeSpectrum (Local.BaseRing c) | ¬ RegularLocalAt p.asIdeal} =
      PrimeSpectrum.zeroLocus (RingHom.ker (actualD5TargetAxisRead c) : Set (Local.BaseRing c))
  axisSurj : Function.Surjective (actualD5TargetAxisRead c)
  axisRadical :
    (actualD5TargetAbsoluteJacobian c).radical = RingHom.ker (actualD5TargetAxisRead c)
  reducedAxisRing : ∃ e : (Local.BaseRing c ⧸ (actualD5TargetAbsoluteJacobian c).radical) ≃+* O K,
    ∀ f : Local.BaseRing c, e (Ideal.Quotient.mk _ f) = actualD5TargetAxisRead c f
  dimension : KrullDimensionExactly (O K) 1
  regular : RegularLocalRingByDimension (O K)
  uniqueGeneric :
    {p : PrimeSpectrum (Local.BaseRing c) |
      p ∈ PrimeSpectrum.basicOpen (actualD5TargetQuotient c (MvPowerSeries.X V.t)) ∧
        ¬ RegularLocalAt p.asIdeal} = {actualD5TargetAxisGenericPoint c}
  sameGenericPrime : OriginalD5TargetGenericLocal c =
    Localization.AtPrime (actualD5TargetAxisGenericPoint c).asIdeal
  transverse :
    letI := originalD5TargetGenericCompletedAlgebra c
    Nonempty (OriginalD5TargetGenericCompleted c ≃ₐ[Generic K]
      completeAt (A₁ : Chart.Ring3 (Generic K)))

theorem actualOriginal81SingularAndTransverseGeometry
    (h : Original81NamedActualSingularGeometryInputs K) :
    ActualOriginal81SingularAndTransverseGeometry K c :=
  ⟨actualD5CompletedTarget_singularLocus_eq_axis c h.jacobian,
    actualD5TargetAxisRead_surjective c,
    actualD5TargetAbsoluteJacobian_radical c,
    ⟨actualD5TargetReducedAbsoluteJacobianEquiv c, fun f => by
      change RingHom.quotientKerEquivOfSurjective (actualD5TargetAxisRead_surjective c)
        (Ideal.Quotient.mk (RingHom.ker (actualD5TargetAxisRead c)) f) = _
      exact RingHom.quotientKerEquivOfSurjective_apply_mk (actualD5TargetAxisRead_surjective c) f⟩,
    originalFormalSingularDisk_dimension_one K,
    originalFormalSingularDisk_regular K,
    actualD5CompletedTarget_genericSingularLocus_eq_singleton c h.jacobian,
    rfl,
    originalD5ActualGenericCompletedTarget_A1_over_base c
      h.disk h.completedRegular h.quotientComplete h.b h.hb⟩

#print axioms actualOriginal81SingularAndTransverseGeometry
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
end
