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

theorem put_decodedWordAt21 (n : ℤ) (x : Words k (Sigma J))
    (hx : x ∈ BarTriangular.Homogeneous k (susp J) (n-1)) :
    Z.put n (decodedWordAt21 Z T n x) = taylor f x := by
  let v : FreeMonoid (Sigma J) → Y.c.X n := fun i =>
    if h : degree (susp J) (FreeMonoid.toList i) + 1 = n then
      cast (congrArg Y.c.X h) (blockValue21 Z T (FreeMonoid.toList i))
    else 0
  let g : FreeMonoid (Sigma J) → Letters k B := fun i =>
    match FreeMonoid.toList i with | [] => 0 | a :: l => f (a :: l)
  change Z.put n (x.sum fun i a => a • v i) = x.sum (fun i a => a • g i)
  rw [map_finsuppSum]
  apply Finsupp.sum_congr
  intro i hi
  have e : degree (susp J) (FreeMonoid.toList i) + 1 = n := by
    have d := (Finsupp.mem_supported k x).mp hx i hi
    omega
  have emptyOrCons : f (FreeMonoid.toList i) =
      match FreeMonoid.toList i with | [] => 0 | a :: l => f (a :: l) := by
    cases FreeMonoid.toList i with
    | nil => exact T.empty
    | cons a l => rfl
  change Z.put n (x i • v i) = x i • g i
  dsimp only [v,g]
  rw [dif_pos e,map_smul]
  exact congrArg (fun z : Letters k B => x i • z)
    ((put_blockValue_cast21 Z T (FreeMonoid.toList i) n e).trans emptyOrCons)

#print axioms decodedWordAt21
#print axioms put_decodedWordAt21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
