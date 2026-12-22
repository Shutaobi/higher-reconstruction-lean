import D5ActualOriginalOldRawFrameDenseDomain
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Every stalk of the independent old graph is a domain. Its own
32 charts are domains by their actual dense reads. At a point,
localize that literal affine chart ring and transport by its
actual open-immersion stalk isomorphism. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open W4Universal HROriginalKMRawAllExactPullbacks HROriginalKMMonoFamilyAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance oldFrameDomainAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance oldFrameDomainRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

private theorem actualSpecStalk_domain (R : CommRingCat.{u}) [IsDomain R] (p : Spec R) :
    IsDomain ((Spec R).presheaf.stalk p) := by
  let q : PrimeSpectrum R := p
  let P : Ideal R := q.asIdeal
  letI : P.IsPrime := q.isPrime
  have h : P.primeCompl ≤ nonZeroDivisors R := by
    intro a ha
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    change a ∉ P at ha
    exact ha (hz.symm ▸ P.zero_mem)
  letI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization h
  let e : ((Spec R).presheaf.stalk p) ≃+* Localization.AtPrime P :=
    (StructureSheaf.stalkIso R q).commRingCatIsoToRingEquiv
  exact e.toMulEquiv.isDomain (Localization.AtPrime P)

theorem independentOldRaw_stalk_isDomain (x : independentOldRawScheme K) :
    IsDomain ((independentOldRawScheme K).presheaf.stalk x) := by
  obtain ⟨a, y, hy⟩ := (independentOldRawAtlas K).glueData.ι_jointly_surjective x
  let R : CommRingCat.{u} := CommRingCat.of (OriginalRawFrameClosureRing K a.down.1 a.down.2)
  let j : Spec R ⟶ independentOldRawScheme K := independentOldRawChartIncl K a.down
  letI : IsDomain R := originalOldRawFrameRing_isDomain K a.down
  letI : IsDomain ((Spec R).presheaf.stalk y) := actualSpecStalk_domain R y
  letI : IsOpenImmersion j := (independentOldRawAtlas K).gluedIncl_open a
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have hj : j.base y = x := hy
  have hd : IsDomain ((independentOldRawScheme K).presheaf.stalk (j.base y)) :=
    e.toMulEquiv.isDomain ((Spec R).presheaf.stalk y)
  exact hj ▸ hd

#print axioms independentOldRaw_stalk_isDomain
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
