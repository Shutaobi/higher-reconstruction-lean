import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityHom31

/-! Linearity of actual all-degree Fold, before selecting matrix bases. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem foldTotalHom_add31 {n : ℤ} (f g : Homogeneous A.base B.base n) :
    foldTotalHom31 (f+g) = foldTotalHom31 f + foldTotalHom31 g := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalHom31 (f+g) (foldTotalIn31 A i x) =
    foldTotalHom31 f (foldTotalIn31 A i x) + foldTotalHom31 g (foldTotalIn31 A i x)
  rw [foldTotalHom_on31, foldTotalHom_on31, foldTotalHom_on31]
  exact map_add (foldTotalIn31 B (target i n)) (f i x) (g i x)

theorem foldParityRangeHom_add31 {n : ℤ} (f g : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    foldParityRangeHom31 (f+g) p q h =
      foldParityRangeHom31 f p q h + foldParityRangeHom31 g p q h :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalHom_add31 f g) x.val)

theorem foldParityRangeHom_smul31 {n : ℤ} (a : P k I) (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    foldParityRangeHom31 (a • f) p q h = a • foldParityRangeHom31 f p q h :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalHom_smul31 a f) x.val)

#print axioms foldTotalHom_add31
#print axioms foldParityRangeHom_add31
#print axioms foldParityRangeHom_smul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
