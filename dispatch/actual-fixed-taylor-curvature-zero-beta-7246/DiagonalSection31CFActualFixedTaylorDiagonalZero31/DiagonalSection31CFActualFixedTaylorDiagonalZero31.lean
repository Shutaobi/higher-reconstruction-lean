import HigherReconstruction.DiagonalSection31CFActualFixedTaylorDiagonalDivide31

/-! The full source contribution to the repeated-input equation is zero
for an actual MC input, by linearity in the actual combined slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

variable (T : FixedCompletedTaylorData31 P o W)

theorem FixedCompletedTaylorData31.repeatedSourceZero31 (x : Left o W k) (n : ℕ) :
    T.repeatedPairValue31 x.val n = 0 := by
  obtain ⟨_,hb⟩ := (Weight.point_iff o x.val).mp x.property
  have hz : Weight.br o 1 1 x.val x.val = 0 := by
    have e := congrArg (fun y : HigherReconstruction.ContactFormal.Series.Poly k I => (2:k) • y) hb
    change (2:k) • ((2:k)⁻¹ • Weight.br o 1 1 x.val x.val) =
      (2:k) • (0 : HigherReconstruction.ContactFormal.Series.Poly k I) at e
    rw [smul_smul,mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0),one_smul,smul_zero] at e
    exact e
  obtain ⟨L,hL⟩ := T.slot [] (List.replicate n (1,x.val)) 2
  have eq := hL 0 ((Weight.Pos k I W 2).zero_mem)
  rw [map_zero,List.nil_append] at eq
  change T.U ((2,Weight.br o 1 1 x.val x.val)::List.replicate n (1,x.val)) = _
  rw [hz]
  exact eq.symm

theorem FixedCompletedTaylorData31.dividedEquationOfPoint31 (x : Left o W k) (n : ℕ) :
    dAt P .fixed 1 (T.dividedValue31 x.val n) +
      (2:k)⁻¹ • T.dividedBinary31 x.val n = 0 := by
  have hx := ((Weight.point_iff o x.val).mp x.property).1
  have e := T.repeatedEquation31 hx n
  rw [T.repeatedSourceZero31 x (n-2),smul_zero] at e
  have u :=
    congrArg (fun a : Arrays P => (n.factorial:k)⁻¹ • a) e
  change (n.factorial:k)⁻¹ • (dAt P .fixed 1 (T.repeatedValue31 x.val n) +
    (2:k)⁻¹ • (∑ i ∈ range (n+1), (n.choose i:k) •
      br P .fixed 1 1 (T.repeatedValue31 x.val i) (T.repeatedValue31 x.val (n-i)))) =
    (n.factorial:k)⁻¹ • (0 : Arrays P) at u
  rw [smul_zero,smul_add,smul_comm ((n.factorial:k)⁻¹) ((2:k)⁻¹)] at u
  have b : T.dividedBinary31 x.val n =
      (n.factorial:k)⁻¹ • (∑ i ∈ range (n+1), (n.choose i:k) •
        br P .fixed 1 1 (T.repeatedValue31 x.val i) (T.repeatedValue31 x.val (n-i))) := by
    rw [FixedCompletedTaylorData31.dividedBinary31,smul_sum]
    exact sum_congr rfl (fun i hi =>
      (T.dividedPair31 x.val (Nat.le_of_lt_succ (mem_range.mp hi))).symm)
  rw [FixedCompletedTaylorData31.dividedValue31,map_smul,b]
  exact u

#print axioms FixedCompletedTaylorData31.repeatedSourceZero31
#print axioms FixedCompletedTaylorData31.dividedEquationOfPoint31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
