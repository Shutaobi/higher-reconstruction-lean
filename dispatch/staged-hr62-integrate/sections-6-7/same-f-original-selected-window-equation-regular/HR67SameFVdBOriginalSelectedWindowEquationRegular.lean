import HigherReconstruction.HR67SameFVdBOriginalWindowDomainFromGeneric
import HigherReconstruction.HR67SameFVdBOriginalSelectedWindowEquationNonzero

/-! The already chosen lift z on the actual original basic window is a
nonzerodivisor. Use the whole-window domain from its reducedness and
the original dense birational open, and the proved nonzero image of
this very z in the actual reduced closed fibre. No new lift and no
global Cartier divisor are chosen here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsDomain R] [IsLocalRing R]
  (f : X ⟶ Spec R)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance sameFVdBSelectedRegularChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFVdBOriginalWindow_selectedEquation_nonzerodivisor
    {V : X.Opens} {T : (Spec R).Opens} (eη : (V : Scheme) ≅ (T : Scheme))
    (hT : Dense T.1) (hV : Dense V.1)
    (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let W := nativeActualChartBasicOpen j b
    let hW := nativeActualChartBasicOpen_le j b
    ∀ (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
         Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)
      (_w : Spec (nativeSameFVdBLocalReducedChartRing f W)) (z : chartRing W),
      _root_.IsReduced (chartRing W) →
      nativeSameFReducedClosedFibreQuotient f W z =
        nativeSameFVdBLocalReducedParameter f i W hW e H →
      ∀ x : chartRing W, z * x = 0 → x = 0 := by
  dsimp only
  intro H w z hred hz
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let W := nativeActualChartBasicOpen j b
  letI : IsDomain (chartRing W) :=
    nativeSameFVdBOriginalWindow_domain_of_reduced f eη hT hV i b w hred
  let q := nativeSameFReducedClosedFibreQuotient f W
  have hq : q z ≠ 0 :=
    nativeSameFVdBOriginalWindow_selectedQuotient_ne_zero f e i b H w z hz
  have hz₀ : z ≠ 0 := fun h =>
    hq ((congrArg (fun y : chartRing W => q y) h).trans (map_zero q))
  intro x hx
  exact (mul_eq_zero.mp hx).resolve_left hz₀

#print axioms nativeSameFVdBOriginalWindow_selectedEquation_nonzerodivisor
end HigherReconstruction.D5ActualAffine
end
