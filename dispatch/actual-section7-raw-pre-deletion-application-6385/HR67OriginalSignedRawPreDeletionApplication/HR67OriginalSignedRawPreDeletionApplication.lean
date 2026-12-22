import HigherReconstruction.JCRaw
import HigherReconstruction.GZPotentialConvention
import HigherReconstruction.GZLiteralZeroTheorem

/-! The original signed minimal-model comparison as one genuine weak
Raw edge into the chosen End, before killing its free idempotent.
The listed application needs no second comparison and no independently
supplied degree-zero equivalence once this edge is given. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal
open PCDual.Handoff PCDual.GZ.Jacobi
open HigherReconstruction.PeifferBar.Adjoined
open CompletedQuotient CompletedGinzburg Moser
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R] [Fintype J]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

/-- Use exactly the supplied pre-deletion arrow and literal internal
differential. Only the potential's sign is changed. -/
theorem originalFullPresentation_ofSignedRawEdge
    (q : GradedQuiver (Option Unit) J) (w : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q w)
    (reverse_neg : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      -gradient q w j p)
    (time_same : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p)
    (f : letI := residueFinite res
      (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
        (Raw.forget (E.differential.pc none)).data) :
    FullPresentation M res := by
  letI := residueFinite res
  let X := (C R M).data k
  let z : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget (E.differential.pc none)) :=
    backwardMarked R X f
  have rev : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      gradient q (-w) j p := fun j p => (reverse_neg j p).trans (gradient_neg w j p).symm
  exact ⟨Option Unit, J, inferInstance, q, none, -w, E.differential.pc none, ⟨z⟩,
    ⟨PCDual.GZ.Literal.presentation none E (-w) (normal_neg normal) rev time_same⟩⟩

/-- One actual side of the listed comparison, on the original ordinary
h-adjunction. This is not a prescription for the eventual H⁰ map between
two such ordinary quotients. -/
theorem originalListedExtension_ofSignedRawEdge [CharZero k]
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (listed : Single.Listed k (Stable R M))
    (q : GradedQuiver (Option Unit) J) (w : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (normal : Normal q w)
    (reverse_neg : ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p =
      -gradient q w j p)
    (time_same : ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p =
      bracket q k Finset.univ i p)
    (f : letI := residueFinite res
      (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
        (Raw.forget (E.differential.pc none)).data) :
    Jacobi.Extension.Model (Source.dg ((C R M).data k)) := by
  have p : FullPresentation M res :=
    originalFullPresentation_ofSignedRawEdge res q w E normal reverse_neg time_same f
  exact model_from_full ch nul res p (listed_change (Standard.actual (T:=R) (M:=M) k) listed)

#print axioms originalFullPresentation_ofSignedRawEdge
#print axioms originalListedExtension_ofSignedRawEdge
end HigherReconstruction.FiniteQuotient.Recognition
end
