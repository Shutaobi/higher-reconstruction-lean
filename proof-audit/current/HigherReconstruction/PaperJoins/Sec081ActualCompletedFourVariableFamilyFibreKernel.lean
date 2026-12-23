import HigherReconstruction.PaperJoins.Sec081D5UniversalOriginalCartanParameter
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual universal completed equation and its closed scalar fibres.
Evaluation is coefficientwise. No flatness of K[s] → K and no theorem
commuting arbitrary base change with completion is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open Singular GenericDoubleRoot
universe u
variable {K : Type u} [Field K]

abbrev FamilySurface81 (k : Type u) [Semiring k] :=
  MvPowerSeries HigherReconstruction.D5Contact.Formal.V (Polynomial k)

def surfaceScalars81 : K →+* FamilySurface81 K :=
  (MvPowerSeries.C (σ := HigherReconstruction.D5Contact.Formal.V) (R := Polynomial K)).comp
    (Polynomial.C : K →+* Polynomial K)

def closedParameter81 (c : K) : FamilySurface81 K :=
  MvPowerSeries.C (Polynomial.X - Polynomial.C c)

def evaluateClosedSurface81 (c : K) : FamilySurface81 K →+* S K :=
  MvPowerSeries.map (Polynomial.evalRingHom c)

theorem evaluateClosedSurfaceSurj81 (c : K) :
    Function.Surjective (evaluateClosedSurface81 c) := by
  intro a
  refine ⟨MvPowerSeries.map (Polynomial.C : K →+* Polynomial K) a, ?_⟩
  apply MvPowerSeries.ext
  intro n
  simp [evaluateClosedSurface81]

theorem evaluateClosedSurfaceKer81 (c : K) :
    RingHom.ker (evaluateClosedSurface81 c) = Ideal.span {closedParameter81 c} := by
  classical
  apply Ideal.ext
  intro a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hroot (n : V →₀ ℕ) : Polynomial.IsRoot (MvPowerSeries.coeff n a) c := by
      have e := congrArg (MvPowerSeries.coeff n) h
      simpa [evaluateClosedSurface81,Polynomial.IsRoot] using e
    choose q hq using fun n => Polynomial.dvd_iff_isRoot.mpr (hroot n)
    refine ⟨q, ?_⟩
    apply MvPowerSeries.ext
    intro n
    rw [closedParameter81, MvPowerSeries.coeff_C_mul]
    exact hq n
  · rintro ⟨q,rfl⟩
    simp [evaluateClosedSurface81,closedParameter81]

def fullCartanArc81 : Vec (FamilySurface81 K) :=
  cartanAt81 surfaceScalars81 (MvPowerSeries.X V.t) (MvPowerSeries.C Polynomial.X)

theorem fullCartanArcSpecializes81 (c : K) :
    (evaluateClosedSurface81 c) ∘ fullCartanArc81 = surfaceArc c := by
  have he : (evaluateClosedSurface81 c).comp surfaceScalars81 = MvPowerSeries.C := by
    apply RingHom.ext
    intro x
    simp [evaluateClosedSurface81,surfaceScalars81]
  funext i
  change evaluateClosedSurface81 c (cartanAt81 surfaceScalars81 _ _ i) = _
  rw [cartanAt_map81, he]
  simp only [evaluateClosedSurface81, MvPowerSeries.map_X, MvPowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, cartanAt_original81, surfaceArc]

def fullOriginalHypersurface81 : FamilySurface81 K :=
  familyH fullCartanArc81 (MvPowerSeries.X V.x) (MvPowerSeries.X V.y) (MvPowerSeries.X V.z)

theorem fullOriginalHypersurfaceSpecializes81 [CharZero K] (c : K) :
    evaluateClosedSurface81 c fullOriginalHypersurface81 = H_c c := by
  rw [fullOriginalHypersurface81, map_H, fullCartanArcSpecializes81]
  change familyH (surfaceArc c) (MvPowerSeries.map _ _) (MvPowerSeries.map _ _)
    (MvPowerSeries.map _ _) = H_c c
  rw [MvPowerSeries.map_X, MvPowerSeries.map_X, MvPowerSeries.map_X]
  exact surface_H c

def projectionToLiteralGerm81 (c : K) : FamilySurface81 K →+* Local.BaseRing c :=
  (Ideal.Quotient.mk _).comp (evaluateClosedSurface81 c)

/-- The actual defining ideal of the closed fibre is exactly (H(s),s-c),
including infinitesimal structure; the four completed coordinates are unchanged. -/
theorem originalClosedFibreKernel81 [CharZero K] (c : K) :
    RingHom.ker (projectionToLiteralGerm81 c) =
      Ideal.span {fullOriginalHypersurface81 (K:=K)} ⊔ Ideal.span {closedParameter81 c} := by
  let f := evaluateClosedSurface81 c
  let J : Ideal (FamilySurface81 K) := Ideal.span {fullOriginalHypersurface81}
  have hm : J.map f = (Ideal.span {H_c c} : Ideal (S K)) := by
    rw [show J = Ideal.span {fullOriginalHypersurface81} from rfl, Ideal.map_span,
      Set.image_singleton, show f fullOriginalHypersurface81 = H_c c from
        fullOriginalHypersurfaceSpecializes81 c]
  change RingHom.ker ((Ideal.Quotient.mk (Ideal.span {H_c c})).comp f) = _
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← hm,
    Ideal.comap_map_of_surjective' f (evaluateClosedSurfaceSurj81 c) J,
    show RingHom.ker f = Ideal.span {closedParameter81 c} from evaluateClosedSurfaceKer81 c]

def originalClosedFibreEquiv81 [CharZero K] (c : K) :
    (FamilySurface81 K ⧸ (Ideal.span {fullOriginalHypersurface81} ⊔
      Ideal.span {closedParameter81 c})) ≃+* Local.BaseRing c :=
  (Ideal.quotEquivOfEq (originalClosedFibreKernel81 c).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f:=projectionToLiteralGerm81 c)
      (Ideal.Quotient.mk_surjective.comp (evaluateClosedSurfaceSurj81 c)))

/-- This characterizes the map on *every coefficient*, including all four
marked coordinates and base constants; it is not an abstract ring isomorphism. -/
theorem originalClosedFibreEquivOnRepresentatives81 [CharZero K] (c : K) (r : FamilySurface81 K) :
    originalClosedFibreEquiv81 c (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (evaluateClosedSurface81 c r) := rfl

theorem originalClosedFibreEquivOnAxes81 [CharZero K] (c : K) (i : V) :
    originalClosedFibreEquiv81 c (Ideal.Quotient.mk _ (MvPowerSeries.X i)) =
      Ideal.Quotient.mk _ (MvPowerSeries.X i) := by
  rw [originalClosedFibreEquivOnRepresentatives81]
  exact congrArg (Ideal.Quotient.mk _) (MvPowerSeries.map_X (Polynomial.evalRingHom c) i)

#print axioms originalClosedFibreEquivOnAxes81
#print axioms originalClosedFibreEquiv81
#print axioms fullOriginalHypersurfaceSpecializes81
#print axioms evaluateClosedSurfaceKer81
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end