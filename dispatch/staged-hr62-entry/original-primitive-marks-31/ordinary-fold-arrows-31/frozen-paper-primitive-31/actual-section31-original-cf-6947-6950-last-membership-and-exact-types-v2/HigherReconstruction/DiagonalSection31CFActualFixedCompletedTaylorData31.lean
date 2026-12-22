import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridEquation31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridFlip31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddFirstQuasi31

/-! Completed source Taylor coefficients with the original normalized
E₁ fixed target and the genuine lower-dimensional MC hypotheses.
The first field is the same singleton of the rule, on every tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
open scoped BigOperators

structure FixedCompletedTaylorData31 (P : Palette k I) (o : Labels I) (W : ℕ) where
  U : Word k I → Arrays P
  zero : U [] = 0
  estimate : ∀ {r : ℤ} {u : Word k I}, Bound W r u → U u ∈ tail P .fixed (W:ℤ) r (out u)
  slot : ∀ (u v : Word k I) (p : ℤ), ∃ f : HigherReconstruction.ContactFormal.Series.Poly k I →ₗ[k] Arrays P,
    ∀ x ∈ Weight.Pos k I W p, f x = U (u++(p,x)::v)
  symmetric : ∀ (u v : Word k I) (x y : Letter k I), ∀ r : ℤ,
    Bound W r (u++x::y::v) → U (u++x::y::v) =
      Weight.χ k (shift x * shift y) • U (u++y::x::v)
  commutes : ∀ {n : ℕ} (x : Fin n → Letter k I) (r : ℤ), Bound W r (List.ofFn x) →
    dAt P .fixed (out (List.ofFn x)) (U (List.ofFn x)) +
      (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul x s •
        (Weight.χ k (out (part x s) - 1) •
          br P .fixed (out (part x s)) (out (part x sᶜ)) (U (part x s)) (U (part x sᶜ)))) =
    ∑ s : Finset (Fin n), koszul x s •
      (match part x s with
       | [i,j] => U (combine o i j :: part x sᶜ)
       | _ => 0)
  first : FixedFirstQuasi31 P W (fun p x => U [(p,x)])

def printedCFFixedCompletedTaylorData31 (A : Star.Analytic K k) (o : Labels I) (P : Palette k I)
    {W : ℕ} (hW : 1 < W) (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P) :
    FixedCompletedTaylorData31 P o W where
  U := extend hW (printedCFOriginalGridTable31 A o P true)
  zero := by
    funext w
    change printedCFOriginalGridTable31 A o P true [] w = 0
    rw [printedCFOriginalGridTable_nil31]
    rfl
  estimate := fun hu => printedCFOriginalOddGridExtendTail31 A o P hW hu
  slot u v p := ⟨{
      toFun x := extend hW (printedCFOriginalGridTable31 A o P true) (u++(p,x)::v)
      map_add' := extend_add hW _ u v p
      map_smul' := extend_scale hW _ u v p }, fun _ _ => rfl⟩
  symmetric := fun u v x y _ _ => printedCFOriginalOddGridSwap31 A o P hW u v x y
  commutes := fun x _ hb => sub_eq_zero.mp (printedCFOriginalOddGridEquation31 A o P hW hA5 x hb)
  first := printedCFOriginalOddFirstQuasi31 A o P hW hA5

theorem printedCFFixedCompletedTaylorData_at31 (A : Star.Analytic K k) (o : Labels I) (P : Palette k I)
    {W : ℕ} (hW : 1 < W) (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P) (u : Word k I) :
    (printedCFFixedCompletedTaylorData31 A o P hW hA5).U u =
      extend hW (printedCFOriginalGridTable31 A o P true) u := rfl

#print axioms printedCFFixedCompletedTaylorData31
#print axioms printedCFFixedCompletedTaylorData_at31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
