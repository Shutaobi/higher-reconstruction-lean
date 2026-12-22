import HigherReconstruction.PeifferCentrePrincipal
import HigherReconstruction.PeifferStableBase
import HigherReconstruction.PeifferGeometricParameter

/-!
For the literal stable-to-ordinary algebra map, both sides can be
localized over the same centre, acting on the ordinary algebra through
that map. This keeps the image submodule and every numerator fixed
under the induced change of the actual localization quotient.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series

universe v
variable {Z A B : Type v} [CommRing Z]
  [AddCommGroup A] [Module Z A] [AddCommGroup B] [Module Z B]
  (g : Z) (a : A ≃ₗ[Z] B)

private def centralLocalizationEquiv :
    LocalizedModule (Submonoid.powers g) A ≃ₗ[Z] LocalizedModule (Submonoid.powers g) B := by
  let S := Submonoid.powers g
  let f := LocalizedModule.mkLinearMap S A
  let h := LocalizedModule.mkLinearMap S B
  exact LinearEquiv.ofBijective (IsLocalizedModule.map S f h a.toLinearMap)
    ⟨IsLocalizedModule.map_injective S f h _ a.injective,
     IsLocalizedModule.map_surjective S f h _ a.surjective⟩

private theorem centralLocalizationEquiv_apply (x : A) :
    centralLocalizationEquiv g a (LocalizedModule.mkLinearMap (Submonoid.powers g) A x) =
      LocalizedModule.mkLinearMap (Submonoid.powers g) B (a x) :=
  IsLocalizedModule.map_apply (Submonoid.powers g) _ _ a.toLinearMap x

private theorem centralLocalizationEquiv_fraction (x : A) (d : Submonoid.powers g) :
    centralLocalizationEquiv g a (IsLocalizedModule.mk'
      (LocalizedModule.mkLinearMap (Submonoid.powers g) A) x d) =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers g) B) (a x) d :=
  IsLocalizedModule.map_mk' (Submonoid.powers g) _ _ a.toLinearMap x d

variable {k : Type v} [Field k] [Algebra (O k) Z]
  [Module (O k) A] [Module (O k) B]
  [IsScalarTower (O k) Z A] [IsScalarTower (O k) Z B]

def centralQuotientEquiv : AtCentral k A g ≃ₗ[O k] AtCentral k B g := by
  let DA := LocalizedModule (Submonoid.powers g) A
  let DB := LocalizedModule (Submonoid.powers g) B
  letI := Module.compHom DA (algebraMap (O k) Z)
  letI := Module.compHom DB (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z DA := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (O k) Z DB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) A
  let h := LocalizedModule.mkLinearMap (Submonoid.powers g) B
  let e := (centralLocalizationEquiv g a).restrictScalars (O k)
  refine Submodule.Quotient.equiv
    (LinearMap.range (f.restrictScalars (O k))) (LinearMap.range (h.restrictScalars (O k))) e ?_
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨a x,(centralLocalizationEquiv_apply g a x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := a.surjective y
    exact ⟨f x,⟨x,rfl⟩,centralLocalizationEquiv_apply g a x⟩

theorem centralQuotientEquiv_fraction (x : A) (d : Submonoid.powers g) :
    let DA := LocalizedModule (Submonoid.powers g) A
    let DB := LocalizedModule (Submonoid.powers g) B
    letI := Module.compHom DA (algebraMap (O k) Z)
    letI := Module.compHom DB (algebraMap (O k) Z)
    letI : IsScalarTower (O k) Z DA := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower (O k) Z DB := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let f := LocalizedModule.mkLinearMap (Submonoid.powers g) A
    let h := LocalizedModule.mkLinearMap (Submonoid.powers g) B
    centralQuotientEquiv (k:=k) g a
      ((LinearMap.range (f.restrictScalars (O k))).mkQ (IsLocalizedModule.mk' f x d)) =
      (LinearMap.range (h.restrictScalars (O k))).mkQ (IsLocalizedModule.mk' h (a x) d) := by
  dsimp only
  exact congrArg _ (centralLocalizationEquiv_fraction g a x d)


/-- The literal numerator/denominator class in the quotient by the image. -/
def centralFraction (x : A) (d : Submonoid.powers g) : AtCentral k A g := by
  let DA := LocalizedModule (Submonoid.powers g) A
  letI := Module.compHom DA (algebraMap (O k) Z)
  letI : IsScalarTower (O k) Z DA := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) A
  exact (LinearMap.range (f.restrictScalars (O k))).mkQ (IsLocalizedModule.mk' f x d)

#print axioms centralQuotientEquiv_fraction
end HigherReconstruction.ResidueDual.Series

namespace HigherReconstruction.FiniteQuotient.Standard
open ResidueDual ResidueDual.Series IsLocalRing
universe v
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 140000

variable {k T M : Type v} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M]

private abbrev StableLiftCentre (T M : Type v) [CommRing T] [AddCommGroup M]
    [Module T M] := Subalgebra.center T (Stable T M)

private def stableCentreAction : Algebra (StableLiftCentre T M) (Stable T M) :=
  (Subalgebra.center T (Stable T M)).val.toRingHom.toAlgebra'
    (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)

private def ordinaryCentreAction : Algebra (StableLiftCentre T M) ((C T M).A k) :=
  ((actual k).toRingHom.comp (Subalgebra.center T (Stable T M)).val.toRingHom).toAlgebra'
    (by
      intro z x
      obtain ⟨y,rfl⟩ := (actual k).surjective x
      change actual k z.val * actual k y = actual k y * actual k z.val
      rw [← map_mul,← map_mul,(Subalgebra.mem_center_iff.mp z.property y).symm])

private def actualCentreLinear :
    letI := stableCentreAction (T:=T) (M:=M)
    letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
    Stable T M ≃ₗ[StableLiftCentre T M] (C T M).A k := by
  letI := stableCentreAction (T:=T) (M:=M)
  letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
  exact {
    toFun := actual k
    invFun := (actual k).symm
    left_inv := (actual k).left_inv
    right_inv := (actual k).right_inv
    map_add' := map_add (actual k)
    map_smul' := by
      intro z x
      change actual k (z.val * x) = actual k z.val * actual k x
      exact map_mul (actual k) _ _ }

variable [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
  {t : T} (ht : t ∈ maximalIdeal T)
  (g : StableLiftCentre T M)

theorem ordinaryCentreScalar (b : O k) :
    letI := parameterAlgebra k (StableLiftCentre T M) ht
    letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
    algebraMap (StableLiftCentre T M) ((C T M).A k)
      (algebraMap (O k) (StableLiftCentre T M) b) =
      algebraMap T ((C T M).A k) (evaluate ht b) := by
  change actual k (algebraMap T (Stable T M) (evaluate ht b)) = _
  exact (actualBase k).commutes (evaluate ht b)

def actualCentralQuotient :
    letI := parameterAlgebra k (StableLiftCentre T M) ht
    letI := stableCentreAction (T:=T) (M:=M)
    letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
    letI := Module.compHom (Stable T M) (algebraMap (O k) (StableLiftCentre T M))
    letI := Module.compHom ((C T M).A k) (algebraMap (O k) (StableLiftCentre T M))
    letI : IsScalarTower (O k) (StableLiftCentre T M) (Stable T M) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower (O k) (StableLiftCentre T M) ((C T M).A k) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    AtCentral k (Stable T M) g ≃ₗ[O k] AtCentral k ((C T M).A k) g := by
  letI := parameterAlgebra k (StableLiftCentre T M) ht
  letI := stableCentreAction (T:=T) (M:=M)
  letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
  letI := Module.compHom (Stable T M) (algebraMap (O k) (StableLiftCentre T M))
  letI := Module.compHom ((C T M).A k) (algebraMap (O k) (StableLiftCentre T M))
  letI : IsScalarTower (O k) (StableLiftCentre T M) (Stable T M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (O k) (StableLiftCentre T M) ((C T M).A k) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact centralQuotientEquiv (k:=k) g (actualCentreLinear (k:=k) (T:=T) (M:=M))

theorem actualCentralQuotient_fraction (x : Stable T M) (d : Submonoid.powers g) :
    letI := parameterAlgebra k (StableLiftCentre T M) ht
    letI := stableCentreAction (T:=T) (M:=M)
    letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
    letI := Module.compHom (Stable T M) (algebraMap (O k) (StableLiftCentre T M))
    letI := Module.compHom ((C T M).A k) (algebraMap (O k) (StableLiftCentre T M))
    letI : IsScalarTower (O k) (StableLiftCentre T M) (Stable T M) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower (O k) (StableLiftCentre T M) ((C T M).A k) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    actualCentralQuotient (k:=k) ht g (centralFraction (k:=k) g x d) =
      centralFraction (k:=k) g (actual k x) d := by
  letI := parameterAlgebra k (StableLiftCentre T M) ht
  letI := stableCentreAction (T:=T) (M:=M)
  letI := ordinaryCentreAction (k:=k) (T:=T) (M:=M)
  letI := Module.compHom (Stable T M) (algebraMap (O k) (StableLiftCentre T M))
  letI := Module.compHom ((C T M).A k) (algebraMap (O k) (StableLiftCentre T M))
  letI : IsScalarTower (O k) (StableLiftCentre T M) (Stable T M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower (O k) (StableLiftCentre T M) ((C T M).A k) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact centralQuotientEquiv_fraction (k:=k) g (actualCentreLinear (k:=k) (T:=T) (M:=M)) x d

#print axioms ordinaryCentreScalar
#print axioms actualCentralQuotient_fraction
end HigherReconstruction.FiniteQuotient.Standard
