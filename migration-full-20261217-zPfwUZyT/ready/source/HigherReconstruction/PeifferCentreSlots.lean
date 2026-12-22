import HigherReconstruction.PeifferCentreReduced

/-! # §5.2, lines 2124–2136: arbitrary g and both A-actions

Given any geometric finite-fibre parameter t, compare the quotient by
the *image* in localization at an independent cofinite central Jacobson
element g to the geometric principal-parts space of the reduced algebra.
The target is the same one used by Series.explicitChart. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries IsLocalRing
universe u
variable {k T A : Type u} [Field k] [CommRing T] [Ring A]
  [Algebra k T] [Algebra k A] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] [IsNoetherianRing T]
  [Module.Finite T A] {t : T} [Module.Finite k (A ⧸ fibre k A t)]
set_option maxHeartbeats 1500000

theorem allDenominators (ht : t ∈ maximalIdeal T)
    (g : Subalgebra.center T A) (h : g.val ∈ Ring.jacobson A)
    [Module.Finite k (A ⧸ LinearMap.range (LinearMap.mulLeft k g.val))] :
    let Z := Subalgebra.center T A
    letI : Algebra Z A := Z.val.toRingHom.toAlgebra'
      (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)
    letI := parameterAlgebra k A ht
    letI := parameterAlgebra k Z ht
    letI : IsScalarTower (O k) Z A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let D := LocalizedModule (Submonoid.powers g) A
    letI := Module.compHom D (algebraMap (O k) Z)
    letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let f := LocalizedModule.mkLinearMap (Submonoid.powers g) A
    let C := construct (k:=k) (A:=A) ht
    ∃ e : AtCentral k A g ≃ₗ[O k] Principal k C.R,
      ∀ (a : A) z,
        e (actCentral (k:=k) g f (LinearMap.mulLeft Z a) z) =
          onPrincipal (LinearMap.mulLeft (O k) (C.chart.q a)) (e z) ∧
        e (actCentral (k:=k) g f (LinearMap.mulRight Z a) z) =
          onPrincipal (LinearMap.mulRight (O k) (C.chart.q a)) (e z) := by
  let Z := Subalgebra.center T A
  letI : Algebra Z A := Z.val.toRingHom.toAlgebra'
    (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)
  letI := parameterAlgebra k A ht
  letI := parameterAlgebra k Z ht
  letI : IsScalarTower (O k) Z A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let D := LocalizedModule (Submonoid.powers g) A
  letI := Module.compHom D (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) A
  have hr : (Ideal.span {algebraMap (O k) Z X}).radical = (Ideal.span {g}).radical := by
    have hx : algebraMap (O k) Z X = algebraMap T Z t := by
      change algebraMap T Z (evaluate ht (X:O k)) = _
      rw [evaluate_X]
    rw [hx]
    exact (centre_radicals (k:=k) (A:=A) ht).2.symm.trans (any_centre k g h)
  letI := compatible (k:=k) (A:=A) ht
  letI : Module.Finite k (A ⧸ atX k A) := by rw [fibre_eq ht]; infer_instance
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) A
  exact centralReduced g hr f
    (separated_of_base (maximalIdeal T) t ht (scalar_X (k:=k) (A:=A) ht))

#print axioms allDenominators
end HigherReconstruction.ResidueDual.Series

