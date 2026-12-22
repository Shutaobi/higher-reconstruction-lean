import HigherReconstruction.DiagonalBRTVLiteralCOSNativeSignedSplitValue21

/-! Sum the actual signed target split values on the original ordered
split list. The guard only exposes its membership proof: neither
endpoints nor repeated occurrences are removed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

def nativeSplitListValue21 (w : List (Sigma J)) :
    (List (Sigma J) × List (Sigma J)) → Y.c.X ((degree (susp J) w+1)+1) := by
  classical
  exact fun
    | (l,r) => if h : (l,r) ∈ splits w then nativeSignedSplitValue21 Z T h else 0

theorem nativeSplitListValue_mem21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w) :
    nativeSplitListValue21 Z T w (l,r) = nativeSignedSplitValue21 Z T h := by
  rw [nativeSplitListValue21,dif_pos h]

theorem nativeSplitListValue_empty21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w)
    (h₀ : l=[] ∨ r=[]) : nativeSplitListValue21 Z T w (l,r) = 0 :=
  (nativeSplitListValue_mem21 Z T h).trans (nativeSignedSplitValue_empty21 Z T h h₀)

def nativeSplitSumValue21 (w : List (Sigma J)) : Y.c.X ((degree (susp J) w+1)+1) :=
  ((splits w).map (nativeSplitListValue21 Z T w)).sum

theorem put_nativeSplitSumValue21 (w : List (Sigma J)) :
    Z.put ((degree (susp J) w+1)+1) (nativeSplitSumValue21 Z T w) =
      ((splits w).map (fun a => Bridge.bil Z.raw (f a.1) (f a.2))).sum := by
  rw [nativeSplitSumValue21,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,r⟩ h
  exact (congrArg (Z.put ((degree (susp J) w+1)+1))
    (nativeSplitListValue_mem21 Z T h)).trans (put_nativeSignedSplitValue21 Z T h)

#print axioms nativeSplitListValue_mem21
#print axioms nativeSplitListValue_empty21
#print axioms put_nativeSplitSumValue21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
