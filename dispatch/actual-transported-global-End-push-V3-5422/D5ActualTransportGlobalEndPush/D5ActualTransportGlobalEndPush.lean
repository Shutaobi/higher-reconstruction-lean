import D5ActualTransportGlobalSectionsLinear

/-! On the exact same bundle transported by the inverse isomorphism,
bijectivity of global End evaluation passes to the original scheme.
The mechanism is its actual linear top map, not arbitrary comparison
endomorphisms or changing the selected split. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

private theorem linearEndPush_transport
    {R G H A B : Type u} [CommRing R] [AddCommGroup G] [AddCommGroup H]
    [Module R G] [Module R H]
    (e : G ≃ₗ[R] H) (a : A ≃ B) (q : B → Module.End R G) (p : A → Module.End R H)
    (reads : ∀ z x, e (q (a z) x) = p z (e x)) (hq : Function.Bijective q) :
    Function.Bijective p := by
  have hp : p = fun z => (e.arrowCongr e) (q (a z)) := by
    funext z
    apply LinearMap.ext
    intro x
    have h := reads z (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm
  rw [hp]
  exact (e.arrowCongr e).bijective.comp (hq.comp a.bijective)

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}}
variable (ε : X ≅ Y) (πX : X ⟶ Spec R) (πY : Y ⟶ Spec R)
variable (square : ε.inv ≫ πX = πY) (U : Y.Modules)
local notation "TX" => Functor.obj (nativeActualBundleTransportAlongIso ε) U
local notation "γX" => nativeActualContractionGammaHom πX
local notation "γY" => nativeActualContractionGammaHom πY

include square in
theorem nativeActualTransportGlobalEndPush_bijective
    (hX : Function.Bijective (nativeActualGlobalEndPush γX TX)) :
    Function.Bijective (nativeActualGlobalEndPush γY U) := by
  letI := nativeActualGlobalSectionBaseModule γX TX
  letI := nativeActualGlobalSectionBaseModule γY U
  exact linearEndPush_transport (nativeActualTransportGlobalSectionsLinear ε πX πY square U)
    (nativeActualTransportEndEquiv ε U).toEquiv (nativeActualGlobalEndPush γX TX)
    (nativeActualGlobalEndPush γY U) (nativeActualTransportGlobalEndPush_reads ε πX πY square U) hX

#print axioms nativeActualTransportGlobalEndPush_bijective
end HigherReconstruction.D5ActualAffine
end
