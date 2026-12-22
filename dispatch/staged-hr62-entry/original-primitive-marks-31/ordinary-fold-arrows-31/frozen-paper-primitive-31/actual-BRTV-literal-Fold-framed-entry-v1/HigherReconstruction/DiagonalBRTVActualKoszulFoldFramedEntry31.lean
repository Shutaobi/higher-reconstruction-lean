import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedRaw31

/-! The four native blocks lie in the original literal BRTV matrix
entry space at the actual integer degree, not only modulo two labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))

theorem foldFramedRaw_grade31 {n : ℤ} (f : Homogeneous A.base B.base n) :
    foldFramedRaw31 hA hB f ∈
      (foldFramedFactor31 A hA).size.entries (foldFramedFactor31 B hB).size (P k I) n := by
  apply (Z2.Shape.parity _ _ _ _ _).mpr
  change ∀ (a : foldFramedIndex31 B 0 ⊕ foldFramedIndex31 B 1)
      (b : foldFramedIndex31 A 0 ⊕ foldFramedIndex31 A 1),
    (n+Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) a)%2 ≠
      Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) b % 2 → foldFramedRaw31 hA hB f a b = 0
  rintro (a|a) (b|b) h
  · have hn : n%2 ≠ 0 := by change (n+0)%2 ≠ (0 : ℤ)%2 at h; omega
    simp only [foldFramedRaw_odd31 hA hB f hn, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
  · have hn : n%2 = 0 := by change (n+0)%2 ≠ (1 : ℤ)%2 at h; omega
    simp only [foldFramedRaw_even31 hA hB f hn, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have hn : n%2 = 0 := by change (n+1)%2 ≠ (0 : ℤ)%2 at h; omega
    simp only [foldFramedRaw_even31 hA hB f hn, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · have hn : n%2 ≠ 0 := by change (n+1)%2 ≠ (1 : ℤ)%2 at h; omega
    simp only [foldFramedRaw_odd31 hA hB f hn, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

def foldFramedEntry31 {n : ℤ} (f : Homogeneous A.base B.base n) :
    (foldFramedFactor31 A hA).size.entries (foldFramedFactor31 B hB).size (P k I) n :=
  ⟨foldFramedRaw31 hA hB f,foldFramedRaw_grade31 hA hB f⟩

#print axioms foldFramedRaw_grade31
#print axioms foldFramedEntry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
