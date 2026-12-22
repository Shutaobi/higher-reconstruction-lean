import Mathlib.Data.Finset.Card
import HigherReconstruction.BarDesuspension
import HigherReconstruction.PeifferCountUnary

/-! Finite masks of the actual interior positions of one original
ordered word. Index i means the cut after the prefix of length i+1.
The sign here is calculated from that suspended prefix and the
number of earlier cuts; identifying it with every term of the
normalized differential is a separate comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type}

abbrev NormalizedCobInterior21 (w : List (Sigma J)) := Fin (w.length-1)
abbrev NormalizedCobCutMask21 (w : List (Sigma J)) := Finset (NormalizedCobInterior21 w)

def normalizedCobFirstCutIndex21 (w : List (Sigma J)) (hw : 2 ≤ w.length) : NormalizedCobInterior21 w :=
  ⟨0,by omega⟩

def normalizedCobMaskCutExponent21 (w : List (Sigma J)) (M : NormalizedCobCutMask21 w)
    (i : NormalizedCobInterior21 w) : ℤ :=
  degree (susp J) (w.take (i.val+1)) + ((M.filter fun j => j<i).card : ℤ) + 1

def normalizedCobMaskCutSign21 (k : Type) [Field k] (w : List (Sigma J))
    (M : NormalizedCobCutMask21 w) (i : NormalizedCobInterior21 w) : k :=
  koszulSign k (normalizedCobMaskCutExponent21 w M i)

theorem normalizedCobMaskPrefixCount_erase21 {w : List (Sigma J)} (M : NormalizedCobCutMask21 w)
    (p i : NormalizedCobInterior21 w) (hp : p ∈ M) (hpi : p<i) :
    ((M.filter fun j => j<i).card : ℤ) =
      (((M.erase p).filter fun j => j<i).card : ℤ) + 1 := by
  have he : (M.erase p).filter (fun j => j<i) = (M.filter fun j => j<i).erase p := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨h₁,h₂,h₃⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨⟨h₁,h₂⟩,h₃⟩
  rw [he]
  have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hp,hpi⟩)
  exact_mod_cast hc.symm

theorem normalizedCobMaskCutSign_first21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M : NormalizedCobCutMask21 w) :
    normalizedCobMaskCutSign21 k w M (normalizedCobFirstCutIndex21 w hw) =
      koszulSign k (degree (susp J) (w.take 1)+1) := by
  have hm : M.filter (fun j => j < normalizedCobFirstCutIndex21 w hw) = ∅ := by
    ext j
    have hj : ¬ j < normalizedCobFirstCutIndex21 w hw := by
      change ¬ j.val < 0
      exact Nat.not_lt_zero _
    simp [hj]
  have hP : w.take ((normalizedCobFirstCutIndex21 w hw).val+1) = w.take 1 := rfl
  unfold normalizedCobMaskCutSign21 normalizedCobMaskCutExponent21
  rw [hm,hP,Finset.card_empty,Nat.cast_zero,add_zero]

theorem normalizedCobMaskCutSign_erase21 {w : List (Sigma J)} (M : NormalizedCobCutMask21 w)
    (p i : NormalizedCobInterior21 w) (hp : p ∈ M) (hpi : p<i) :
    normalizedCobMaskCutSign21 k w M i =
      -normalizedCobMaskCutSign21 k w (M.erase p) i := by
  have he : normalizedCobMaskCutExponent21 w M i =
      normalizedCobMaskCutExponent21 w (M.erase p) i + 1 := by
    unfold normalizedCobMaskCutExponent21
    rw [normalizedCobMaskPrefixCount_erase21 M p i hp hpi]
    omega
  exact (congrArg (koszulSign k) he).trans
    (BarDesuspension.neg_sign (normalizedCobMaskCutExponent21 w (M.erase p) i)).symm

#print axioms normalizedCobMaskPrefixCount_erase21
#print axioms normalizedCobMaskCutSign_first21
#print axioms normalizedCobMaskCutSign_erase21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
