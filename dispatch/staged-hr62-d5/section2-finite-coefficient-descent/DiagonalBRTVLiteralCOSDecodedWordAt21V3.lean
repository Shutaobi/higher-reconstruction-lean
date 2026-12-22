import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21

/-! Decode a whole finite-supported source vector in one actual grade.
This does not extend Code.inj to an injectivity statement on a sum of
different grades. In arity zero we use the given ToDG.empty, not the
unit block or the unit of the tensor algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

def decodedWordAt21 (n : ℤ) : Words k (Sigma J) →ₗ[k] Y.c.X n :=
  Finsupp.linearCombination k fun i =>
    if h : degree (susp J) (FreeMonoid.toList i) + 1 = n then
      cast (congrArg Y.c.X h) (blockValue21 Z T (FreeMonoid.toList i))
    else 0

private theorem put_decodedWordAt_basis21 (n : ℤ) (w : List (Sigma J))
    (hw : degree (susp J) w + 1 = n) :
    Z.put n (decodedWordAt21 Z T n (word w)) = f w := by
  let v : FreeMonoid (Sigma J) → Y.c.X n := fun i =>
    if h : degree (susp J) (FreeMonoid.toList i) + 1 = n then
      cast (congrArg Y.c.X h) (blockValue21 Z T (FreeMonoid.toList i))
    else 0
  have h₀ : decodedWordAt21 Z T n (word w) = v (FreeMonoid.ofList w) := by
    unfold decodedWordAt21 word
    exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)
  have h₁ : v (FreeMonoid.ofList w) =
      cast (congrArg Y.c.X hw) (blockValue21 Z T w) := by
    exact dif_pos hw
  exact (congrArg (fun y => Z.put n y) (h₀.trans h₁)).trans
    (put_blockValue_cast21 Z T w n hw)

theorem put_decodedWordAt21 (n : ℤ) (x : Words k (Sigma J))
    (hx : x ∈ BarTriangular.Homogeneous k (susp J) (n-1)) :
    Z.put n (decodedWordAt21 Z T n x) = taylor f x := by
  let L : Words k (Sigma J) →ₗ[k] Letters k B :=
    (Z.put n).comp (decodedWordAt21 Z T n) - taylor f
  have hz : L x = 0 := by
    refine linear_kill L (P:=fun w => degree (susp J) w = n-1) ?_ hx
    intro w hw
    change Z.put n (decodedWordAt21 Z T n (word w)) - taylor f (word w) = 0
    have e : degree (susp J) w + 1 = n := by omega
    have hread : taylor f (word w) = f w := by
      rw [taylor_word]
      cases w with
      | nil => exact T.empty.symm
      | cons a l => rfl
    exact sub_eq_zero.mpr ((put_decodedWordAt_basis21 Z T n w e).trans hread.symm)
  exact sub_eq_zero.mp hz

#print axioms decodedWordAt21
#print axioms put_decodedWordAt21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
