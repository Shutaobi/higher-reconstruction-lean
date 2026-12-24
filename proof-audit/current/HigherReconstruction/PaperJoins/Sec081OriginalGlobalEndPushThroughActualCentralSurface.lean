import HigherReconstruction.PaperJoins.Sec081OriginalSectionsFibreAlongFreeProjector
import HigherReconstruction.PaperJoins.Sec081OriginalPrincipalCutNaturalSectionPush

/-! The central-surface action on the *actual same sections* lifts to q_R.
No modulo-t algebra/module equivalence or compatibility of an arbitrarily
selected q₀ is assumed. κ from the closed point plays no role here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open IsLocalRing
universe u
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- Transfer the concrete (surjective, kernel t) pair to the canonical
R-linear action on M/tM. Every R-linear endomorphism of this module is
already S-linear since f.q : R → S is onto. This does not assume
End_R(M)/t ≃ End_R(M/tM); that consequence uses the subsequent lifting
argument and regularity. -/
theorem originalPushFromSameTwoActions81
    {R S A D M N : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsNoetherianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] [Ring D] [Algebra S D]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module S N]
    (f : FibreMap R S) (ht : f.t ∈ maximalIdeal R) (reg : Regular f.t M)
    (red : MarkedSpecialization (Γ := A) (Δ := D) f)
    (β : M →ₛₗ[f.q] N) (sur : Function.Surjective β)
    (ker : ∀ x, β x = 0 ↔ ∃ y : M, f.t • y = x)
    (q : A →ₐ[R] Module.End R M) (q' : D →ₐ[S] Module.End S N)
    (central : Function.Bijective q')
    (square : ∀ h x, β (q h x) = q' (red.red h) (β x)) :
    Function.Bijective q := by
  let t := f.t
  have killed (v : Mod t M) : t • v = 0 := by
    obtain ⟨x,rfl⟩ := onto t M v
    exact ((reduce t M).map_smul t x).symm.trans (kill t x)
  letI : Module S (Mod t M) := f.scalars killed
  have compat (r : R) (v : Mod t M) : f.q r • v = r • v := f.smul killed r v
  obtain ⟨w,hw⟩ := f.compare β (reduce t M) sur (onto t M)
    (fun x => (ker x).trans (zero t x).symm) compat
  let g : Mod t A →ₗ[R] Module.End R (Mod t M) :=
    (originalEndResidueLambda22 t).comp (cut t q.toLinearMap)
  have read (a : A) (x : M) :
      g (reduce t A a) (reduce t M x) = w (q' (red.red a) (β x)) :=
    (hw (q a x)).symm.trans (congrArg w (square a x))
  have bg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero g).2
      intro z hz
      obtain ⟨h,rfl⟩ := onto t A z
      have hz' : q' (red.red h) = 0 := by
        apply LinearMap.ext
        intro n
        obtain ⟨x,rfl⟩ := sur n
        apply w.injective
        calc
          _ = g (reduce t A h) (reduce t M x) := (read h x).symm
          _ = 0 := DFunLike.congr_fun hz (reduce t M x)
          _ = w (0:N) := (map_zero w).symm
      have hred : red.red h = 0 := central.1 (hz'.trans (map_zero q').symm)
      exact (zero t h).2 ((red.kernel h).1 hred)
    · intro L
      let LS : Module.End S (Mod t M) :=
        { toFun := L
          map_add' := L.map_add
          map_smul' := fun s v => by
            obtain ⟨r,rfl⟩ := f.onto s
            change L (f.q r • v) = f.q r • L v
            rw [compat, L.map_smul, compat] }
      let Z : Module.End S N := w.symm.toLinearMap.comp (LS.comp w.toLinearMap)
      obtain ⟨d,hd⟩ := central.2 Z
      obtain ⟨a,ha⟩ := red.onto d
      refine ⟨reduce t A a, LinearMap.ext ?_⟩
      intro v
      obtain ⟨x,rfl⟩ := onto t M v
      calc
        _ = w (q' (red.red a) (β x)) := read a x
        _ = w (Z (β x)) := by rw [ha, hd]
        _ = LS (w (β x)) := w.apply_symm_apply _
        _ = L (reduce t M x) := congrArg L (hw x)
  exact originalCechPushFromSurfaceEquiv22 t ht q reg (LinearEquiv.ofBijective g bg) (fun _ _ => rfl)

#print axioms originalPushFromSameTwoActions81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
  [IsNoetherianRing R] (a : R →+* chartRing (⊤ : X.Opens)) (b : S →+* chartRing (⊤ : Y.Opens))
  {T : X.Modules} {V : Y.Modules} {f : FibreMap R S}

/-- The honest original global action End_X(T) → End_R(ΓT) of the completed
sheaf itself. The only endomorphism comparison supplied is the central
surface's own Γ action, not a caller-supplied q₀ on two abstract quotients. -/
theorem originalSheafGlobalEndPushOfActualCentralSurface81
    (cut : OriginalSheafMarkedTimeCut81 a b T V f)
    (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T)
    (p' : V ⟶ nativeStructureModule Y) (j' : nativeStructureModule Y ⟶ V)
    (hs : j ≫ p = 𝟙 _) (hs' : j' ≫ p' = 𝟙 _)
    (mark : letI := nativeActualGlobalEndBaseAlgebra a T
            letI := nativeActualGlobalEndBaseAlgebra b V
            cut.red (CategoryTheory.End.of (p ≫ j)) = CategoryTheory.End.of (p' ≫ j'))
    (ht : f.t ∈ maximalIdeal R)
    (reg : letI := nativeActualGlobalSectionBaseModule a T; Regular f.t (NativeActualGlobalSections T))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite R (CategoryTheory.End T))
    (central : Function.Bijective (nativeActualGlobalEndPush b V)) :
    Function.Bijective (nativeActualGlobalEndPush a T) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualGlobalSectionBaseModule b V
  letI : Module.Finite R (CategoryTheory.End T) := finiteEnd
  let ev : CategoryTheory.End T →ₗ[R] NativeActualGlobalSections T :=
    (LinearMap.applyₗ (R := R) (originalFreeUnitVector81 j)).comp (nativeActualGlobalEndPush a T).toLinearMap
  letI : Module.Finite R (NativeActualGlobalSections T) := Module.Finite.of_surjective ev
    (fun x => ⟨nativeActualOriginalGlobalSectionColumn a p x,
      nativeActualOriginalGlobalSectionColumn_reads a p j hs x⟩)
  obtain ⟨sur,ker⟩ := originalSectionsThroughFreeProjector_quotient81 a b cut p j p' j' hs hs' mark
  exact originalPushFromSameTwoActions81 f ht reg cut (originalSectionsThroughFreeProjector81 a b cut p j')
    sur ker (nativeActualGlobalEndPush a T) (nativeActualGlobalEndPush b V) central
    (originalSectionsThroughFreeProjector_action81 a b cut p j')

#print axioms originalSheafGlobalEndPushOfActualCentralSurface81
end HigherReconstruction.D5ActualAffine
end
