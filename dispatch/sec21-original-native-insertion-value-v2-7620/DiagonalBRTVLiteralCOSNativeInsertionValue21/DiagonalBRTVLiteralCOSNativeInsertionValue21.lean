import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21
import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21

/-! Decode the actual finite support of the original insertion at its
one target degree. Its Code read is exactly the Taylor insertion term,
not a sum over a new word model or a comparison of dg maps. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

private theorem nativeInsertionCoeffDegree21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) (a : FreeMonoid (Sigma J))
    (ha : a ∈ (insertionBar (susp J) m (word w)).support) :
    degree (susp J) (FreeMonoid.toList a) + 1 = (degree (susp J) w + 1) + 1 :=
  congrArg (fun n : ℤ => n+1) (cosOriginalInsertion_coeff_grade21 hm w a ha)

private def nativeInsertionTerm21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) (a : FreeMonoid (Sigma J)) (r : k) :
    Y.c.X ((degree (susp J) w+1)+1) := by
  classical
  exact if ha : a ∈ (insertionBar (susp J) m (word w)).support then
    r • cast (congrArg Y.c.X (nativeInsertionCoeffDegree21 hm w a ha))
      (blockValue21 Z T (FreeMonoid.toList a))
    else 0

def nativeInsertionValue21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) : Y.c.X ((degree (susp J) w+1)+1) :=
  (insertionBar (susp J) m (word w)).sum (nativeInsertionTerm21 Z T hm w)

private theorem put_nativeInsertionTerm21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) (a : FreeMonoid (Sigma J)) (r : k)
    (ha : a ∈ (insertionBar (susp J) m (word w)).support) :
    Z.put ((degree (susp J) w+1)+1) (nativeInsertionTerm21 Z T hm w a r) =
      taylor f (Finsupp.single a r) := by
  rw [nativeInsertionTerm21,dif_pos ha,map_smul,
    put_blockValue_cast21 Z T (FreeMonoid.toList a) _ (nativeInsertionCoeffDegree21 hm w a ha)]
  have hsingle : (Finsupp.single a r : Words k (Sigma J)) =
      r • word (FreeMonoid.toList a) := by
    change MonoidAlgebra.single a r = r • MonoidAlgebra.single a (1:k)
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  have hword : taylor f (word (FreeMonoid.toList a)) = f (FreeMonoid.toList a) := by
    rw [taylor_word]
    cases FreeMonoid.toList a with
    | nil => exact T.empty.symm
    | cons _ _ => rfl
  rw [hsingle,map_smul,hword]

theorem put_nativeInsertionValue21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) :
    Z.put ((degree (susp J) w+1)+1) (nativeInsertionValue21 Z T hm w) =
      taylor f (insertionBar (susp J) m (word w)) := by
  let v := insertionBar (susp J) m (word w)
  change Z.put _ (v.sum (nativeInsertionTerm21 Z T hm w)) = taylor f v
  calc
    _ = v.sum (fun a r => Z.put _ (nativeInsertionTerm21 Z T hm w a r)) := by
      rw [map_finsuppSum]
    _ = v.sum (fun a r => taylor f (Finsupp.single a r)) :=
      Finsupp.sum_congr (fun a ha => put_nativeInsertionTerm21 Z T hm w a (v a) ha)
    _ = taylor f (v.sum Finsupp.single) := by rw [map_finsuppSum]
    _ = _ := congrArg (taylor f) (Finsupp.sum_single v)

#print axioms nativeInsertionCoeffDegree21
#print axioms put_nativeInsertionTerm21
#print axioms put_nativeInsertionValue21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
