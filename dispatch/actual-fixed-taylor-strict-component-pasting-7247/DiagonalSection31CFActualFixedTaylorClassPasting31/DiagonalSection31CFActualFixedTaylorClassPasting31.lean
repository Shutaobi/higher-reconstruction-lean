import HigherReconstruction.DiagonalSection31CFActualFixedTaylorStrictComponents31

/-! Transport an actual vertex-map equality through the two exact
fixed legs. The star read is on every positive source vertex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor (restrict)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift.DR
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem fixedTaylorReadOddClasses31 (dr : SimplicialInput k I)
    (e : Quotient (sourceEq o W k) ≃ Quotient (targetEq P W))
    (X : Left o W k → FixedTaylorRight31 P W)
    (Y : Left o W k → Right P W)
    (h : ∀ x, e (Quotient.mk _ x) = Quotient.mk _ (Y x))
    (read : ∀ x, restrict P (X x).val = (Y x).val) :
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (oddTaylorTargetEq31 P W),
      ∀ x, E (Quotient.mk _ x) = Quotient.mk _ (straight (inclusion_DR P (W:ℤ)) (X x)) := by
  obtain ⟨L,hL⟩ := fixedTaylorEvenClasses31 (P:=P) (W:=W) dr
  obtain ⟨R,hR⟩ := fixedTaylorOddClasses31 (P:=P) (W:=W) dr
  refine ⟨(e.trans L.symm).trans R,fun x => ?_⟩
  have p : straight (literal_DR P (W:ℤ)) (X x) = Y x := Subtype.ext (read x)
  have z : L (Quotient.mk _ (X x)) = e (Quotient.mk _ x) := by
    calc
      L (Quotient.mk _ (X x)) = Quotient.mk _ (straight (literal_DR P (W:ℤ)) (X x)) := hL (X x)
      _ = Quotient.mk _ (Y x) := congrArg (Quotient.mk (targetEq P W)) p
      _ = e (Quotient.mk _ x) := (h x).symm
  have readBack : L.symm (e (Quotient.mk _ x)) = Quotient.mk _ (X x) :=
    (congrArg L.symm z).symm.trans (L.symm_apply_apply _)
  change R (L.symm (e (Quotient.mk _ x))) = _
  exact (congrArg R readBack).trans (hR (X x))

#print axioms fixedTaylorReadOddClasses31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
