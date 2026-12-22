import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorStar31
import HigherReconstruction.OddRoofFlowDR

/-! Named Dolgushev–Rogers 2.2 input, component level ONLY, for the
actual nonlinear completed Taylor map on the same original E₁ arrays.
The image formula is on the actual adic Cattaneo–Felder sum.
No global theorem or new Lean axiom is declared. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

abbrev OddTaylorRight31 (P : Palette k I) (W : ℕ) := {f : Arrays P // MC P .odd (W:ℤ) f}

def oddTaylorTargetEq31 (P : Palette k I) (W : ℕ) : Setoid (OddTaylorRight31 P W) where
  r a b := Relation.EqvGen (Edge P .odd (W:ℤ)) a.val b.val
  iseqv := ⟨fun _ => .refl _,fun e => .symm _ _ e,fun h e => .trans _ _ _ h e⟩

def DR22ActualOddInput31 (P : Palette k I) (o : Labels I) (W : ℕ) : Prop :=
  Weight.Filtered k o W → FilteredLie P .odd (W:ℤ) →
  ∀ T : FixedCompletedTaylorData31 P o W, OddFirstQuasi31 P W (fun p x => T.U [(p,x)]) →
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (oddTaylorTargetEq31 P W),
      ∀ x : Left o W k, ∃ h : MC P .odd (W:ℤ)
        (T.star x.val ((Weight.point_iff o x.val).mp x.property).1),
        E (Quotient.mk _ x) = Quotient.mk _
          ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,h⟩

theorem FixedCompletedTaylorData31.oddComponents (P : Palette k I) (o : Labels I) (W : ℕ)
    (T : FixedCompletedTaylorData31 P o W) (dr : DR22ActualOddInput31 P o W) :
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (oddTaylorTargetEq31 P W),
      ∀ x : Left o W k, ∃ h : MC P .odd (W:ℤ)
        (T.star x.val ((Weight.point_iff o x.val).mp x.property).1),
        E (Quotient.mk _ x) = Quotient.mk _
          ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,h⟩ :=
  dr (Weight.actual k o W) (filtered_lie P .odd (W:ℤ)) T T.oddFirst

#print axioms DR22ActualOddInput31
#print axioms FixedCompletedTaylorData31.oddComponents
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
