import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma
import HigherReconstruction.PaperJoins.Sec075OriginalAugmentedVdBRawToAllVertexCoefficients
import HigherReconstruction.PaperJoins.Sec075OriginalBothVertexReadsOfPointed
import HigherReconstruction.JKOriginal

/-! The genuinely fixed surviving vertex in the original geometry.
The original VdB raw arrow is still the published input; the old
two-block augmentation and the actual End comparison of the same
f,T are used. Once the free projector has been sent to (C R M).e,
the surviving nonfree coordinate factors through the actual
two-sided contraction ideal. EVERY given quotient marking gamma,
and hence any prescribed phi, preserves that intrinsic character.
No lift of phi on the full End algebra is claimed. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition IsLocalRing
open PCDual PCDual.Ordinary PCDual.Unbounded PCDual.Joint PCDual.GZ PCDual.GZ.Literal
open PCDual.GZ.Literal.OriginalRawRead75
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open HigherReconstruction.D5ActualAffine.OriginalCurveMark
open scoped Classical BigOperators

section OneSide
variable {k R M L : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete (maximalIdeal R) R]
    [Ring L] [Algebra k L]
    (D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M))
    (E : L ≃ₐ[k] Module.End R (R × M))
    (e₀ e₁ : L)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

/- On the same original T and Gamma(T), matching the free projector
and the unit forces the nonfree ORIGINAL projector. The total is a
structural biproduct identity, not a chosen quotient isomorphism. -/
omit [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R] in
theorem originalEndTwoMarkedProjectors75
    (he : E e₀ = (C R M).e) (ht : e₀+e₁=1) :
    E e₀=D.i (Pi.single none (1:k)) ∧ E e₁=D.i (Pi.single (some ()) (1:k)) := by
  have dfree : D.i (Pi.single none (1:k))=(C R M).e := by
    refine Eq.trans ?_ D.free
    apply congrArg D.i
    funext j
    cases j <;> simp
  have a : E e₀=D.i (Pi.single none (1:k)) := he.trans dfree.symm
  have h := congrArg E ht
  rw [map_add,map_one,he] at h
  have b : E e₁=1-(C R M).e := eq_sub_of_add_eq' h
  refine ⟨a,b.trans ?_⟩
  rw [vertices D (some ()),mark_one]

/- Actual pre-deletion VdB coefficient reads on ORIGINAL geometric
projectors. E comes from the same natural End(T)->End(Gamma T)
comparison; the two raw values are read by the actual coefficient
chart, not supplied by a caller as independent equations. -/
include D in
theorem originalRawReadsSameGeometricProjectors75
    {J : Type} (q : GradedQuiver (Option Unit) J)
    (B : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (he : E e₀ = (C R M).e) (ht : e₀+e₁=1)
    (raw : letI := residueFinite res
      (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
        (Raw.forget (B.differential.pc none)).data) :
    letI := residueFinite res
    let U := coefficientsOfRaw75 B none (Canonical.start R ((C R M).data k)) raw
    U.f ((PCDual.GZ.Literal.chart (k:=k) (q:=PCDual.GZ.gamma q)).values
      (PCDual.GZ.Literal.vertex none)) = (Canonical.presentation R ((C R M).data k)).E (E e₀) ∧
    U.f ((PCDual.GZ.Literal.chart (k:=k) (q:=PCDual.GZ.gamma q)).values
      (PCDual.GZ.Literal.vertex (some ()))) = (Canonical.presentation R ((C R M).data k)).E (E e₁) := by
  letI := residueFinite res
  let X := (C R M).data k
  let U := coefficientsOfRaw75 B none (Canonical.start R X) raw
  let H := (Canonical.presentation R X).E
  obtain ⟨a,b⟩ := originalEndTwoMarkedProjectors75 D E e₀ e₁ he ht
  exact ⟨(originalBothVertexReadsOfPointed75 D B U none).trans (congrArg H a.symm),
    (originalBothVertexReadsOfPointed75 D B U (some ())).trans (congrArg H b.symm)⟩

/- The nonfree augmentation coordinate descends to the actual
geometric contraction quotient, for EVERY fixed gamma. Compare
the quotient by all a*e0*b, not merely the left ideal. The only
source input beyond the original marked End comparison is the
intrinsic (local) character of the original stable quotient. -/
omit [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R] in
theorem originalSurvivingCharacterForEveryGivenGamma75
    (he : E e₀=(C R M).e)
    (hJ : (originalFactorIdeal78 e₀).IsTwoSided)
    (γ : letI := hJ
         letI : Semiring (L ⧸ originalFactorIdeal78 e₀) := (Ideal.Quotient.ring (originalFactorIdeal78 e₀)).toSemiring
         (L ⧸ originalFactorIdeal78 e₀) ≃ₐ[k] Stable R M)
    (p : Character k (Stable R M)) :
    letI := hJ
    letI : Semiring (L ⧸ originalFactorIdeal78 e₀) := (Ideal.Quotient.ring (originalFactorIdeal78 e₀)).toSemiring
    ∀ x : L,D.π (E x) (some ())=p.χ (γ (Ideal.Quotient.mk (originalFactorIdeal78 e₀) x)) := by
  letI := hJ
  letI : Semiring (L ⧸ originalFactorIdeal78 e₀) := (Ideal.Quotient.ring (originalFactorIdeal78 e₀)).toSemiring
  let J₀ := originalFactorIdeal78 e₀
  let χ : L →ₐ[k] k := (Pi.evalAlgHom k (fun _ : Option Unit => k) (some ())).comp (D.π.comp E.toAlgHom)
  have dfree : D.i (Pi.single none (1:k))=(C R M).e := by
    refine Eq.trans ?_ D.free
    apply congrArg D.i
    funext j
    cases j <;> simp
  have kill : χ e₀ = 0 := by
    change D.π (E e₀) (some ()) = 0
    rw [he,← dfree,D.section_law]
    simp
  have kern : J₀ ≤ RingHom.ker χ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change χ (a*e₀*b)=0
    rw [map_mul,map_mul,kill,mul_zero,zero_mul]
  let η := Ideal.Quotient.liftₐ J₀ χ (fun _ h => kern h)
  have same : p.χ = η.comp γ.symm.toAlgHom := p.canonical _
  intro x
  have read : p.χ (γ (Ideal.Quotient.mk J₀ x)) = η (Ideal.Quotient.mk J₀ x) := by
    rw [same]
    change η (γ.symm (γ (Ideal.Quotient.mk J₀ x))) = η (Ideal.Quotient.mk J₀ x)
    rw [γ.symm_apply_apply]
  exact read.symm

end OneSide

section TwoSides
variable {k R R' M N L L' : Type} [Field k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] [Ring L] [Ring L'] [Algebra k L] [Algebra k L']
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R' N] [Module k N] [IsScalarTower k R' N]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
    [IsLocalRing R'] [IsNoetherianRing R'] [Module.Finite R' N] [IsAdicComplete (maximalIdeal R') R']
    (D : EndAugmented (k:=k) (N:=fun _ : Unit => M) (oneBlock R M))
    (D' : EndAugmented (k:=k) (N:=fun _ : Unit => N) (oneBlock R' N))
    (E : L ≃ₐ[k] Module.End R (R × M)) (E' : L' ≃ₐ[k] Module.End R' (R' × N))
    (e : L) (e' : L')
    (he : E e=(C R M).e) (he' : E' e'=(C R' N).e)
    (hJ : (originalFactorIdeal78 e).IsTwoSided) (hJ' : (originalFactorIdeal78 e').IsTwoSided)

omit [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]
  [IsNoetherianRing R'] [Module.Finite R' N] [IsAdicComplete (maximalIdeal R') R'] in
include he he' in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem originalPrescribedPhiPreservesSameSurvivingMark75
    (γ : letI := hJ
         letI : Semiring (L ⧸ originalFactorIdeal78 e) := (Ideal.Quotient.ring (originalFactorIdeal78 e)).toSemiring
         (L ⧸ originalFactorIdeal78 e) ≃ₐ[k] Stable R M)
    (γ' : letI := hJ'
          letI : Semiring (L' ⧸ originalFactorIdeal78 e') := (Ideal.Quotient.ring (originalFactorIdeal78 e')).toSemiring
          (L' ⧸ originalFactorIdeal78 e') ≃ₐ[k] Stable R' N)
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (p : Character k (Stable R M)) :
    letI := hJ
    letI := hJ'
    letI : Semiring (L ⧸ originalFactorIdeal78 e) := (Ideal.Quotient.ring (originalFactorIdeal78 e)).toSemiring
    letI : Semiring (L' ⧸ originalFactorIdeal78 e') := (Ideal.Quotient.ring (originalFactorIdeal78 e')).toSemiring
    ∀ x y, φ (γ (Ideal.Quotient.mk (originalFactorIdeal78 e) x)) =
      γ' (Ideal.Quotient.mk (originalFactorIdeal78 e') y) →
      D.π (E x) (some ())=D'.π (E' y) (some ()) := by
  letI := hJ
  letI := hJ'
  letI : Semiring (L ⧸ originalFactorIdeal78 e) := (Ideal.Quotient.ring (originalFactorIdeal78 e)).toSemiring
  letI : Semiring (L' ⧸ originalFactorIdeal78 e') := (Ideal.Quotient.ring (originalFactorIdeal78 e')).toSemiring
  let p' := p.along φ.symm
  have a := originalSurvivingCharacterForEveryGivenGamma75 D E e he hJ γ p
  have b := originalSurvivingCharacterForEveryGivenGamma75 D' E' e' he' hJ' γ' p'
  intro x y xy
  rw [a,b,←xy]
  change p.χ (γ (Ideal.Quotient.mk (originalFactorIdeal78 e) x)) =
    p.χ (φ.symm (φ (γ (Ideal.Quotient.mk (originalFactorIdeal78 e) x))))
  rw [φ.symm_apply_apply]

end TwoSides

#print axioms originalEndTwoMarkedProjectors75
#print axioms originalRawReadsSameGeometricProjectors75
#print axioms originalSurvivingCharacterForEveryGivenGamma75
#print axioms originalPrescribedPhiPreservesSameSurvivingMark75
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
end
