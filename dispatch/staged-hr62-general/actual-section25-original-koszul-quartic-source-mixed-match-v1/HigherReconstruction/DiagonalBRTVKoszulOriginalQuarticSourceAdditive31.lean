import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Additive bookkeeping for the five source insertions. The three
zero pairs in this statement are separately supplied by the actual
left/right nested M₂ identities and the same typed cross-term identity.
The two Flat scalar reads are the original cochain linear maps. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem koszulQuarticSource_additiveMatch31 {X : Type*} [AddCommGroup X]
    {d₁ d₂ d₃ d₄ d₅ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ y₁ y₂ y₃ y₄ y₅
      l₁ l₂ l₃ l₄ kL kR : X}
    (h₁ : d₁+(-t₁ + -t₂)=l₁+(y₁+kL))
    (h₂ : d₂+(t₃ + -t₄)=l₂+(y₂+l₃))
    (h₃ : d₃+(t₅+t₆)=kR+(y₃+l₄))
    (h₄ : d₄-t₇=y₄)
    (h₅ : d₅+t₈=y₅)
    (hL : l₁+l₂=0) (hR : l₃+l₄=0) (hK : kL+kR=0) :
    d₁+d₂+d₃+d₄+d₅ =
      (t₁+t₂-t₃+t₄-t₅-t₆+t₇-t₈) + (y₁+y₂+y₃+y₄+y₅) := by
  calc
    _ = (t₁+t₂-t₃+t₄-t₅-t₆+t₇-t₈) +
        ((d₁+(-t₁ + -t₂))+(d₂+(t₃ + -t₄))+(d₃+(t₅+t₆))+(d₄-t₇)+(d₅+t₈)) := by abel
    _ = (t₁+t₂-t₃+t₄-t₅-t₆+t₇-t₈) +
        ((y₁+y₂+y₃+y₄+y₅)+((l₁+l₂)+(l₃+l₄)+(kL+kR))) := by
          rw [h₁,h₂,h₃,h₄,h₅]
          abel
    _ = _ := by simp only [hL,hR,hK,add_zero]

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}

theorem koszulQuarticFlatDiff_smul31 (n : ℤ) (q : k) (F : (SideData.KoszulC b).X n) :
    Square.diff b (into b false n (q • F)) = q • Square.diff b (into b false n F) := by
  simpa only [map_smul,into_diff] using (into_diff b (e:=false) (n:=n) (q • F)).symm

theorem koszulQuarticFlatLift_smul31 (A : Retraction b) (n : ℤ) (q : k) (y : J I n → k) :
    into b false n (A.s n (q • y)) = q • into b false n (A.s n y) := by
  simp only [map_smul]

#print axioms koszulQuarticSource_additiveMatch31
#print axioms koszulQuarticFlatDiff_smul31
#print axioms koszulQuarticFlatLift_smul31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
