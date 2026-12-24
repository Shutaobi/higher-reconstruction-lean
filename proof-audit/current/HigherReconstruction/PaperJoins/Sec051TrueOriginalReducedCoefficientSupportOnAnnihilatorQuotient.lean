import HigherReconstruction.PaperJoins.Sec051OriginalCenterToBaseCechSameLayersAndAction
import HigherReconstruction.JXCite

/- The support change for the original reduced coefficient is on the faithful
quotient by its annihilator, not on R itself. No hypothesis rad(t)=m in R,
nor any regularity/flatness of the quotient, is introduced. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {R : Type u} [CommRing R]

theorem radicalImagesOnEffectiveQuotient51 (I J K : Ideal R)
    (h : (I ⊔ J).radical = (I ⊔ K).radical) :
    (J.map (Ideal.Quotient.mk I)).radical =
      (K.map (Ideal.Quotient.mk I)).radical := by
  have hj : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
    rw [Ideal.mk_ker]
    exact le_sup_left
  have hk : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ K := by
    rw [Ideal.mk_ker]
    exact le_sup_left
  have hh : (I ⊔ J).radical.map (Ideal.Quotient.mk I) =
      (I ⊔ K).radical.map (Ideal.Quotient.mk I) :=
    congrArg (fun J : Ideal R => J.map (Ideal.Quotient.mk I)) h
  rw [Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hj,
      Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hk] at hh
  simpa only [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] using hh

variable (D : Type u) [AddCommGroup D] [Module R D]
local notation "Ieff" => (Module.annihilator R D)
local notation "Reff" => (R ⧸ Ieff)

-- Use precisely the quotient module on D, with its original underlying carrier.
local instance : Module Reff D := (Module.isTorsionBySet_annihilator R D).module

private theorem annihilatorQuotientMkSmul51 (r : R) (x : D) :
    Ideal.Quotient.mk Ieff r • x = r • x :=
  (Module.isTorsionBySet_annihilator R D).mk_smul r x

-- Mathlib's generic isScalarTower theorem uses the quotient's alternate
-- instSMul'. Prove the tower on the actual quotient's inferred instSMul,
-- applying the genuine quotient-module formula to representatives.
local instance : IsScalarTower R Reff D where
  smul_assoc r z x := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr : r • Ideal.Quotient.mk Ieff b = Ideal.Quotient.mk Ieff (r*b) := rfl
    rw [hr, annihilatorQuotientMkSmul51 D, annihilatorQuotientMkSmul51 D, mul_smul]

theorem principalAndClosedSupportOnAnnihilator51 (t : R) (m : Ideal R)
    (h : (Ieff ⊔ Ideal.span {t}).radical = (Ieff ⊔ m).radical) :
    (Ideal.span {Ideal.Quotient.mk Ieff t}).radical =
      (m.map (Ideal.Quotient.mk Ieff)).radical := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    radicalImagesOnEffectiveQuotient51 Ieff (Ideal.span {t}) m h

-- Every actual endomorphism descends, on the same D rather than a replacement.
def actualAnnihilatorQuotientEnd51 (v : D →ₗ[R] D) : D →ₗ[Reff] D where
  toFun := v
  map_add' := v.map_add
  map_smul' z x := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [RingHom.id_apply, annihilatorQuotientMkSmul51 D]
    exact v.map_smul r x

variable (t : R)
local notation "tbar" => (algebraMap R Reff t)

/-- On the actual localization cokernel, the effective quotient comparison
is R-linear and reads every fraction as the same numerator and exponent. -/
def actualCechAnnihilatorComparison51 :
    Loc.H tbar D ≃+ Loc.H t D :=
  actualCechAlongOriginalScalars51 (Z:=Reff) t

theorem actualCechAnnihilatorComparison_layer51 (n : ℕ) (x : D) :
    actualCechAnnihilatorComparison51 D t (Loc.layer tbar D n x) = Loc.layer t D n x :=
  actualCechAlongOriginalScalars_layer51 (Z:=Reff) t n x

theorem actualCechAnnihilatorComparison_smul51 (r : R) (z : Loc.H tbar D) :
    actualCechAnnihilatorComparison51 D t ((algebraMap R Reff r) • z) =
      r • actualCechAnnihilatorComparison51 D t z :=
  actualCechAlongOriginalScalars_smul51 (Z:=Reff) t r z

theorem actualCechAnnihilatorComparison_natural51 (v : D →ₗ[R] D) (z : Loc.H tbar D) :
    actualCechAnnihilatorComparison51 D t
      (Loc.onH tbar D (actualAnnihilatorQuotientEnd51 D v) z) =
    Loc.onH t D v (actualCechAnnihilatorComparison51 D t z) := by
  obtain ⟨n,x,rfl⟩ := Loc.rep tbar D z
  rw [Loc.onH_layer, actualCechAnnihilatorComparison_layer51,
      actualCechAnnihilatorComparison_layer51, Loc.onH_layer]
  rfl

#print axioms radicalImagesOnEffectiveQuotient51
#print axioms principalAndClosedSupportOnAnnihilator51
#print axioms actualCechAnnihilatorComparison_natural51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
open CompletedLD
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] {φ : Stable R M ≃ₐ[k] B} {Q : Parameter k B D}
  (l : Lift φ Q)
  [IsNoetherianRing R] [Module.Finite R M]

-- The original geometric Lift already supplies the precise support equality.
theorem actualReducedSupportOnAnnihilator51 :
    letI := reducedScalars φ Q
    (Ideal.span {Ideal.Quotient.mk (Module.annihilator R D) l.t}).radical =
      ((maximalIdeal R).map (Ideal.Quotient.mk (Module.annihilator R D))).radical := by
  letI := reducedScalars φ Q
  exact _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.principalAndClosedSupportOnAnnihilator51 D
    l.t (maximalIdeal R) l.radical

#print axioms actualReducedSupportOnAnnihilator51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift
end
