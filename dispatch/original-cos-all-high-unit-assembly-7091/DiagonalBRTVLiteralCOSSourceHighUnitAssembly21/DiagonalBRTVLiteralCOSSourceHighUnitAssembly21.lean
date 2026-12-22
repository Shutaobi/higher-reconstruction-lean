import HigherReconstruction.DiagonalBRTVLiteralCOSSourceFirstUnitAssembly21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceLastUnitAssembly21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInteriorUnitAssembly21

/-! Any degenerate non-singleton block is killed by the projected source
generator differential. Choose one actual occurrence, then use the
one/two-site cancellation for its literal position. This proves the
relation on generators, not square zero on the whole block algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)

include st in
theorem projectedCobBlockDifferential_high21 (w : List (Sigma J)) (hu : u ∈ w)
    (hn : 2 ≤ w.length) : projectedCobBlockDifferential21 u m w = 0 := by
  obtain ⟨l,r,hw⟩ := List.append_of_mem hu
  cases hl : l.reverse with
  | nil =>
    have e : l = [] := (List.reverse_reverse l).symm.trans (congrArg List.reverse hl)
    cases r with
    | nil =>
      have n : (2:ℕ) ≤ 1 := by simpa [hw,e] using hn
      omega
    | cons a r =>
      rw [hw,e]
      exact projectedCobBlockDifferential_firstUnit21 u st a r
  | cons a p =>
    have e : l = p.reverse++[a] := by
      calc
        l = l.reverse.reverse := (List.reverse_reverse l).symm
        _ = (a::p).reverse := congrArg List.reverse hl
        _ = p.reverse++[a] := by rw [List.reverse_cons]
    cases r with
    | nil =>
      rw [hw,e]
      simpa only [List.append_nil] using
        projectedCobBlockDifferential_lastUnit21 u st p.reverse a
    | cons b r =>
      rw [hw,e]
      simpa only [List.append_assoc] using
        projectedCobBlockDifferential_interiorUnit21 u st p.reverse r a b

#print axioms projectedCobBlockDifferential_high21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
