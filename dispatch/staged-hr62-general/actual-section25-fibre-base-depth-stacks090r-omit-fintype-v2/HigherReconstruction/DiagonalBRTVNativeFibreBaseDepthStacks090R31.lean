import HigherReconstruction.DiagonalBRTVFibreDepthAtLeastOfEquationTail31
import HigherReconstruction.DiagonalBRTVAmbientCoordinateDepthAtLeast31
import HigherReconstruction.DiagonalBRTVNativeAmbientEquationSingletonRegular31

/-! Named external input: Stacks, Lemma 10.72.7(2), Tag 090R,
specialized to the nonzero finite module S over a Noetherian local
ring S, and Definition 10.72.1 (Tag 00LE). Starting with the given
regular singleton, extend it to depth and keep the initial d+1
elements. The native Weak convention cuts the list from the right,
so the resulting extension is l ++ [x]. Definition 10.68.1
(Tag 00LF) uses exactly successive regularity and the final nonzero
quotient. The original F and the original map π are kept fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open FiniteQuotient.Recognition.Periodic
universe u

def NativeDepthSingletonExtendStacks090R31 (S : Type u) [CommRing S] [IsLocalRing S] : Prop :=
  ∀ [IsNoetherianRing S] (x : S) (d : ℕ),
    x ∈ IsLocalRing.maximalIdeal S → Depth.Regular S [x] → Depth.AtLeast S S (d+1) →
      ∃ l : List S, l.length = d ∧
        (∀ y ∈ l, y ∈ IsLocalRing.maximalIdeal S) ∧ Depth.Regular S (l ++ [x])

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I}

omit [Fintype I] in
theorem actualNativeFibreEquation_memAmbientMaximal31 (s : Fibre k R F) :
    F ∈ IsLocalRing.maximalIdeal (P k I) := by
  change ¬ IsUnit F
  intro h
  have hp : IsUnit (s.π F) := h.map s.π.toRingHom
  rw [s.kill] at hp
  exact not_isUnit_zero hp

theorem actualNativeFibreBaseDepth_of_Stacks090R31 (s : Fibre k R F) (a : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d+1)
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    Depth.AtLeast R R d := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  have hF := actualNativeFibreEquation_memAmbientMaximal31 s
  have hsingle := actualAmbientEquation_singletonRegular31 a hF
  have hambient : Depth.AtLeast (P k I) (P k I) (d+1) := by
    simpa only [hcard] using actualAmbientCoordinateDepthAtLeast31 k I
  obtain ⟨l,hl,hm,hr⟩ := hStacks F d hF hsingle hambient
  exact depthAtLeast_of_equation_tail31 s l hl hm hr

#print axioms NativeDepthSingletonExtendStacks090R31
#print axioms actualNativeFibreEquation_memAmbientMaximal31
#print axioms actualNativeFibreBaseDepth_of_Stacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
