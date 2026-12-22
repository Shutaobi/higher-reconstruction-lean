import D5GeoActualCartanFibreSpecRegularity
import D5GeoActualCartanWeylFibrePolynomial

/-! The exact surface singular-fibre predicate on the existing Weyl
quotient, read on the genuine Spec of the whole marked polynomial.
It is independent of the representative, not just defined as an
image of its Jacobian-point subset. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u v
variable {K : Type u} [Field K]

abbrev CartanPolynomialSpec (f : MvPolynomial (Fin 3) K) : Scheme :=
  Spec (CommRingCat.of (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}))

def CartanPolynomialSingularClosedStalk (f : MvPolynomial (Fin 3) K) : Prop :=
  ∃ x : CartanPolynomialSpec f, IsClosed ({x} : Set (CartanPolynomialSpec f)) ∧
    ¬ SchemeRegularStalkAt (CartanPolynomialSpec f) x

theorem cartanPolynomialSingularClosedStalk_fibre (b : Vec K) :
    CartanPolynomialSingularClosedStalk (ActualCartanFibrePolynomial b) ↔
      ActualCartanFibreSingularClosedStalk b := Iff.rfl

namespace QuotientMap
variable {B : Type v} (Q : QuotientMap K B)

def actualCartanSingularClosedAt (p : B) : Prop :=
  CartanPolynomialSingularClosedStalk (Q.actualCartanFibrePolynomialAt p)

theorem actualCartanSingularClosedAt_reads (p : B) (b : Vec K) (h : Q.proj b = p) :
    Q.actualCartanSingularClosedAt p ↔ ActualCartanFibreSingularClosedStalk b := by
  simpa only [actualCartanSingularClosedAt, Q.actualCartanFibrePolynomialAt_reads p b h] using
    cartanPolynomialSingularClosedStalk_fibre b

variable [CharZero K]

theorem actualCartanSingularClosedAt_iff_disc
    (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
    (hres : ∀ (b : Vec K) (p : Ideal (ActualCartanFibreRing b)),
      p.IsMaximal → ActualCartanClosedResidue b p)
    (p : B) : Q.actualCartanSingularClosedAt p ↔ Q.disc p := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Q.onto p
    have hs := (Q.actualCartanSingularClosedAt_reads p b hb).mp h
    exact ⟨b, hb, (actualCartanFibreSingularClosedStalk_iff_mirror b (hJac b) (hres b)).mp hs⟩
  · rintro ⟨b, hb, hm⟩
    exact (Q.actualCartanSingularClosedAt_reads p b hb).mpr
      ((actualCartanFibreSingularClosedStalk_iff_mirror b (hJac b) (hres b)).mpr hm)

#print axioms actualCartanSingularClosedAt_reads
#print axioms actualCartanSingularClosedAt_iff_disc
end QuotientMap
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
