import Mathlib.Tactic.Abel
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSquare21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthSupportSup21

/-! Induct down the original finite letter-length filtration in a
fixed actual integer degree. The one-step witness is an input, not
a proved assertion here. Both the original differential and the
actual boundary difference are preserved. No length quotient is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

abbrev normalizedCobSingleGradedLengthPeel21 (st : StrictMinimal (susp J) u m) (i : ℤ) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ x : normalizedCobIntegralPiece21 k u i,
    x.val ∈ normalizedCobLengthAtMost21 k u (l+1) →
    normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u l →
    ∃ b : normalizedCobIntegralPiece21 k u (i-1),
      x.val-normalizedCobDifferential21 u st b.val ∈ normalizedCobLengthAtMost21 k u l

theorem normalizedCobFiniteGradedLengthPeel21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (peel : normalizedCobSingleGradedLengthPeel21 u st i) (n : ℕ)
    (x : normalizedCobIntegralPiece21 k u i) (hx : x.val ∈ normalizedCobLengthAtMost21 k u (n+1))
    (hd : normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u 1) :
    ∃ z : normalizedCobIntegralPiece21 k u i, z.val ∈ normalizedCobLengthAtMost21 k u 1 ∧
      ∃ b : normalizedCobIntegralPiece21 k u (i-1),
        x.val-z.val = normalizedCobDifferential21 u st b.val ∧
        normalizedCobDifferential21 u st z.val = normalizedCobDifferential21 u st x.val := by
  let d := normalizedCobDifferential21 u st
  induction n generalizing x with
  | zero =>
    refine ⟨x,hx,0,?_,rfl⟩
    change x.val-x.val = d 0
    rw [sub_self,map_zero]
  | succ n ih =>
    have hlow : d x.val ∈ normalizedCobLengthAtMost21 k u (n+1) :=
      (normalizedCobLengthAtMost_mono21 u (Nat.succ_le_succ (Nat.zero_le n))) hd
    obtain ⟨a,ha⟩ := peel (n+1) (Nat.succ_pos n) x hx hlow
    have hg : d a.val ∈ normalizedCobIntegralPiece21 k u i := by
      simpa only [sub_add_cancel] using normalizedCobDifferential_integral21 u st a.property
    let x' : normalizedCobIntegralPiece21 k u i :=
      ⟨x.val-d a.val,(normalizedCobIntegralPiece21 k u i).sub_mem x.property hg⟩
    have hsq : d (d a.val) = 0 := normalizedCobDifferential_square_apply21 u st a.val
    have hdx' : d x'.val = d x.val :=
      (map_sub d x.val (d a.val)).trans (by rw [hsq,sub_zero])
    have hbase : d x'.val ∈ normalizedCobLengthAtMost21 k u 1 := by
      rw [hdx']
      exact hd
    obtain ⟨z,hz,b,hb,hdz⟩ := ih x' ha hbase
    refine ⟨z,hz,a+b,?_,hdz.trans hdx'⟩
    calc
      x.val-z.val = d a.val+(x'.val-z.val) := by
        change x.val-z.val = d a.val+((x.val-d a.val)-z.val)
        abel
      _ = d a.val+d b.val := congrArg (fun v : NormalizedBlockAlgebra21 k u => d a.val+v) hb
      _ = d (a+b).val := (map_add d a.val b.val).symm

theorem normalizedCobGradedLengthPeel_toOne21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (peel : normalizedCobSingleGradedLengthPeel21 u st i) (x : normalizedCobIntegralPiece21 k u i)
    (hd : normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u 1) :
    ∃ z : normalizedCobIntegralPiece21 k u i, z.val ∈ normalizedCobLengthAtMost21 k u 1 ∧
      ∃ b : normalizedCobIntegralPiece21 k u (i-1),
        x.val-z.val = normalizedCobDifferential21 u st b.val ∧
        normalizedCobDifferential21 u st z.val = normalizedCobDifferential21 u st x.val := by
  let n := (normalizedCobCleanWordCoordinates21 k u x.val).support.sup (normalizedCobCleanLetterLength21 u)
  have hx : x.val ∈ normalizedCobLengthAtMost21 k u (n+1) :=
    (normalizedCobLengthAtMost_mono21 u (Nat.le_succ n)) (normalizedCobLengthAtMost_supportSup21 u x.val)
  exact normalizedCobFiniteGradedLengthPeel21 u st i peel n x hx hd

#print axioms normalizedCobFiniteGradedLengthPeel21
#print axioms normalizedCobGradedLengthPeel_toOne21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
