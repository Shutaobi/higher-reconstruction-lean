import HigherReconstruction.DiagonalSection31CFActualTwoTaylorHalfOnEven31
import HigherReconstruction.OddRoofWeight

/-! Genuine doubled-word comparison for the actual higher CF braces.
It uses the same native basis map and the original strict brace relation;
no compatibility on odd-period inputs is asserted here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators




open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarMarked HigherReconstruction.BarDesuspension

omit [CharZero k] in
private theorem printedCFTwicePushDouble31 {S : Type*} :
    (push (k:=k) (twice (T:=S)) zeroQ : Letters k (S × ℤ) →ₗ[k] Letters k (S × ℤ)) =
      HigherReconstruction.Characteristic.Unfold.double := by
  apply Finsupp.lhom_ext
  intro x r
  rw [push_single,zeroQ,sign_zero,mul_one,double_single]
  rfl

theorem printedCFTwoTaylorHalfRel31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) :
    rel twice zeroQ 0 (TaylorAt A o P [i,j]) (printedCFTwoTaylorHalf31 A o P i j) := by
  intro w
  rw [deg_zero,zero_add,sign_zero,one_smul,printedCFTwicePushDouble31]
  exact (printedCFTwoTaylorHalfOnEven31 A o P i j w).symm

theorem printedCFTwoTaylorNativeBraceOnEven31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (w : List (E P)) :
    HigherReconstruction.OddRoof.Taylor.brace (wt true P.g) (printedCFTwoTaylorHalf31 A o P a b)
      [(Grid.index [c,d],printedCFTwoTaylorHalf31 A o P c d)] (twiceInput w) =
    HigherReconstruction.Characteristic.Unfold.double
      (HigherReconstruction.OddRoof.Taylor.brace (wt false P.g) (TaylorAt A o P [a,b])
        [(Grid.index [c,d],TaylorAt A o P [c,d])] w) := by
  have hs : List.Forall₂ (opRel twice zeroQ)
      [(Grid.index [c,d],TaylorAt A o P [c,d])]
      [(Grid.index [c,d],printedCFTwoTaylorHalf31 A o P c d)] :=
    .cons ⟨rfl,printedCFTwoTaylorHalfRel31 A o P c d⟩ .nil
  have h := ((printedCFTwoTaylorHalfRel31 A o P a b).braces (doubled_degree P.g) hs) w
  rw [deg_zero,zero_add,sign_zero,one_smul,printedCFTwicePushDouble31] at h
  exact h.symm

#print axioms printedCFTwoTaylorHalfRel31
#print axioms printedCFTwoTaylorNativeBraceOnEven31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
