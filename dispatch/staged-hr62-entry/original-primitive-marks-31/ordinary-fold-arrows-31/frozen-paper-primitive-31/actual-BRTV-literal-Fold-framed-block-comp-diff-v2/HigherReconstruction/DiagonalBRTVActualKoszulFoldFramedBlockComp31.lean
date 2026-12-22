import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedEntry31

/-! Literal composition of any pair of compatible parity blocks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
  (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))

theorem foldFramedBlock_comp31 {n m : ℤ} (f : Homogeneous A.base B.base n)
    (g : Homogeneous B.base C.base m) (p q r : ℤ)
    (h : q%2=(p+n)%2) (j : r%2=(q+m)%2) (e : r%2=(p+(n+m))%2) :
    foldFramedBlock31 hA hC (compose g f) p r e =
      foldFramedBlock31 hB hC g q r j * foldFramedBlock31 hA hB f p q h := by
  unfold foldFramedBlock31
  rw [foldParityRangeHom_comp31 f g p q r h j e,
    LinearMap.toMatrix_comp (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)
      (foldFramedBasis31 C hC r)]

#print axioms foldFramedBlock_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
