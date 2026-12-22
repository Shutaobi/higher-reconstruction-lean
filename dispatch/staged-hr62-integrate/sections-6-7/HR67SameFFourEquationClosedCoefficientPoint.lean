import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import HigherReconstruction.JHBase
import HigherReconstruction.JJFree

/-! The residue point of the actual ordinary closed fibre agrees
with the coefficient point already used in the free-vertex character
of the same four-variable equation. No new identification of residue
fields is chosen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.ResidueDual.Node.Chart (Equation)
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] (E : Equation k I R)

theorem nativeSameFFourEquationClosedPoint_viaCoefficient :
    Spec.map (CommRingCat.ofHom
      (Blocks.scalarEquiv (k := k) (R := R) (Four.residue E)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (Blocks.point (k := k) (R := R) (Four.residue E)).toRingHom) =
      nativeSameFOriginalClosedPoint (CommRingCat.of R) := by
  let e : k ≃ₐ[k] NativeSameFClosedResidueRing (CommRingCat.of R) :=
    Blocks.scalarEquiv (Four.residue E)
  let p : R →ₐ[k] k := Blocks.point (Four.residue E)
  have h : e.toRingHom.comp p.toRingHom = Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) := by
    apply RingHom.ext
    intro r
    change e (e.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r)) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r
    exact e.apply_symm_apply _
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom p.toRingHom) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable {X : Scheme.{u}} [CompactSpace X] (f : X ⟶ Spec (CommRingCat.of R))

theorem nativeSameFFourEquationClosedFibre_overCoefficientPoint :
    nativeSameFOriginalClosedFibre_toX f ≫ f =
      nativeSameFOriginalClosedFibre_toResidue f ≫
        (Spec.map (CommRingCat.ofHom
          (Blocks.scalarEquiv (k := k) (R := R) (Four.residue E)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Blocks.point (k := k) (R := R) (Four.residue E)).toRingHom)) := by
  calc
    _ = nativeSameFOriginalClosedFibre_toResidue f ≫
        nativeSameFOriginalClosedPoint (CommRingCat.of R) :=
      (nativeSameFOriginalClosedFibre_isPullback f).w
    _ = _ := congrArg (fun g => nativeSameFOriginalClosedFibre_toResidue f ≫ g)
      (nativeSameFFourEquationClosedPoint_viaCoefficient E).symm

#print axioms nativeSameFFourEquationClosedPoint_viaCoefficient
#print axioms nativeSameFFourEquationClosedFibre_overCoefficientPoint
end HigherReconstruction.D5ActualAffine
end
