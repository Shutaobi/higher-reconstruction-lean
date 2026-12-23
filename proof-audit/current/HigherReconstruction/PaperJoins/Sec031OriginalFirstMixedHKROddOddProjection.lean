import HigherReconstruction.PaperJoins.Sec031OriginalCliffordDu31
import HigherReconstruction.OddRoofCFOrdinary

/-! Positive source eta*x_i.  The first equality binds the original Key.
The last equality evaluates the two oriented HKR tensor contractions on
the true (odd,odd) Clifford inputs, for every pair of integer periods.
This is not an evaluation of an arbitrary postulated odd Taylor map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMixedClifford31
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.OddLaurent
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped Classical

variable {k I : Type} [Field k]

/-- The true coefficient, including the single compensating u and the bare
odd dual. The x_i in the coefficient is an even shifted dual, not ϑ_i. -/
theorem original_mixed_source31 [Fintype I] [DecidableEq I] (o : Weight.Labels I) (i : I) :
    Grid.CFSource.ordinary k o (⟨{none},0,Finsupp.single i 1⟩ : Weight.Key I) =
      Weight.blade ({none} : Finset (Option I))
        (HigherReconstruction.ContactFormal.Series.mon 1
          (MvPowerSeries.monomial (Finsupp.single i 1) (1:k))) := by
  let j : Weight.Key I := ⟨{none},0,Finsupp.single i 1⟩
  change Grid.CFSource.ordinary k o j = _
  have h : none ∈ j.s := by simp [j]
  have he : Weight.eta j.s = 1 := by simp [j,Weight.eta]
  have ha : Weight.aboveCount o none j.s = 0 := by simp [j,Weight.aboveCount]
  rw [Grid.CFSource.ordinary,if_pos h,Grid.CFSource.body,Grid.CFSource.moved_eta o j.s _ h,
    Grid.CFSource.phase,ha,he]
  simp [j,Weight.χ]

variable [Fintype I]

abbrev sheet31 (v : Exterior k I) : Clifford k I := base v * Q k I

private theorem sheet_fst31 (v : Exterior k I) : (sheet31 v).fst = 0 := by
  simp [sheet31,fst_mul,base,Q]

private theorem sheet_snd31 (v : Exterior k I) : (sheet31 v).snd = v := by
  simp [sheet31,snd_mul,base,Q]

private theorem sheet_product31 (v w : Exterior k I) :
    (sheet31 v * sheet31 w).fst = period k 1 • (v * KoszulWick.sign w) := by
  rw [fst_mul, sheet_fst31 v, zero_mul, zero_add, sheet_snd31 v, sheet_snd31 w]

variable [DecidableEq I] [CharZero k]

/-- Multiply the actual already constructed bare derivative by u, on its
two actual components; no noncommutative derivation in a new variable. -/
def physicalEuler31 (P : Palette k I) (x : Clifford k I) : Clifford k I :=
  pair (period k 1 • (NativeCliffordDu31.originalDu31 P x).fst)
       (period k 1 • (NativeCliffordDu31.originalDu31 P x).snd)

private theorem euler_sheet31 (P : Palette k I) (a : P.S) (r : ℤ) :
    physicalEuler31 P (sheet31 (P.basic (a,r))) =
      sheet31 (((r:k)+(2:k)⁻¹) • P.basic (a,r)) := by
  apply Clifford.ext
  · simp [physicalEuler31,NativeCliffordDu31.originalDu31,sheet31,fst_mul,base,Q]
  · change period k 1 • (NativeCliffordDu31.originalDu31 P
        (base (P.basic (a,r)) * Q k I)).snd = _
    have hb : P.basic (a,r) = period k r • a.val := P.basic_eq _
    rw [sheet_snd31,NativeCliffordDu31.originalDu_odd_period_basis31,
      smul_comm (period k 1) ((r:k)+(2:k)⁻¹) _,← mul_smul,periods,
      show (1:ℤ)+(r-1)=r by omega,hb]

/-- Exactly the ordinary ½μ(T_i⊗E−E⊗T_i) from CF p.24 on two odd
sheets. The original fst observes the actual product across Q; its sign
on the second factor is the Clifford involution, not the deck involution. -/
theorem actual_mixed_HKR_oddodd_fst31 (P : Palette k I) (i : I)
    (a b : P.S) (r s : ℤ) :
    let x := P.basic (a,r); let y := P.basic (b,s)
    let sg := Weight.χ k (2*r+(P.size a:ℤ)+1)
    (((2:k)⁻¹) •
      (sheet31 (Edge.D k i x) * physicalEuler31 P (sheet31 y) -
       sg • (physicalEuler31 P (sheet31 x) * sheet31 (Edge.D k i y)))).fst =
    ((2:k)⁻¹) •
      (period k 1 • (Edge.D k i x * KoszulWick.sign (((s:k)+(2:k)⁻¹) • y)) -
       sg • (period k 1 • ((((r:k)+(2:k)⁻¹) • x) * KoszulWick.sign (Edge.D k i y)))) := by
  dsimp only
  change ((2:k)⁻¹) •
    ((sheet31 (Edge.D k i (P.basic (a,r))) * physicalEuler31 P (sheet31 (P.basic (b,s)))).fst -
     Weight.χ k (2*r+(P.size a:ℤ)+1) •
       (physicalEuler31 P (sheet31 (P.basic (a,r))) * sheet31 (Edge.D k i (P.basic (b,s)))).fst) = _
  rw [euler_sheet31 P b s,euler_sheet31 P a r,
    sheet_product31 (Edge.D k i (P.basic (a,r))) (((s:k)+(2:k)⁻¹) • P.basic (b,s)),
    sheet_product31 (((r:k)+(2:k)⁻¹) • P.basic (a,r)) (Edge.D k i (P.basic (b,s)))]

#print axioms original_mixed_source31
#print axioms actual_mixed_HKR_oddodd_fst31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMixedClifford31
end