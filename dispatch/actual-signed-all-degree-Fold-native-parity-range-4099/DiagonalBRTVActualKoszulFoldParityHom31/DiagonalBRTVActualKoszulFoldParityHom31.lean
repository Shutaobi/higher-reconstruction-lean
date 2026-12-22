import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31

/-! Every genuine homogeneous Fold map respects the actual two parity
projections, with the shift by its true integer degree. It descends
to the same finite projective parity ranges as the original Fold MF. -/
noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : KoszulBounded31 F}

theorem foldParityProject_hom31 {n : ℤ} (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    (foldParityProject31 B q).comp (foldTotalHom31 f) =
      (foldTotalHom31 f).comp (foldParityProject31 A p) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 B q (foldTotalHom31 f (foldTotalIn31 A i x)) =
    foldTotalHom31 f (foldParityProject31 A p (foldTotalIn31 A i x))
  rw [foldTotalHom_on31,foldParityProject_on31,foldParityProject_on31]
  by_cases hi : i%2=p%2
  · have hh : (target i n)%2=q%2 := by rw [target_eq]; omega
    rw [if_pos hh,if_pos hi,foldTotalHom_on31]
  · have hh : (target i n)%2≠q%2 := by rw [target_eq]; omega
    rw [if_neg hh,if_neg hi,map_zero]

def foldParityRangeHom31 {n : ℤ} (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 B q :=
  ((foldTotalHom31 f).domRestrict _).codRestrict _ (by
    intro x
    obtain ⟨z,hz⟩ := x.property
    exact ⟨foldTotalHom31 f z,
      (LinearMap.congr_fun (foldParityProject_hom31 f p q h) z).trans (congrArg (foldTotalHom31 f) hz)⟩)

theorem foldParityRangeHom_read31 {n : ℤ} (f : Homogeneous A.base B.base n)
    (p q : ℤ) (h : q%2=(p+n)%2) (x : foldParityRange31 A p) :
    (foldParityRangeHom31 f p q h x).val = foldTotalHom31 f x.val := rfl

theorem foldParityRangeHom_comp31 {n m : ℤ} (f : Homogeneous A.base B.base n)
    (g : Homogeneous B.base C.base m) (p q r : ℤ)
    (h : q%2=(p+n)%2) (j : r%2=(q+m)%2) (e : r%2=(p+(n+m))%2) :
    foldParityRangeHom31 (compose g f) p r e =
      (foldParityRangeHom31 g q r j).comp (foldParityRangeHom31 f p q h) :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalHom_comp31 g f) x.val)

theorem foldParityRangeHom_strictZero31 (f : A ⟶ B) (p : ℤ) :
    foldParityRangeHom31 (ofChain (A:=A.base) (B:=B.base) f.val).val p p (by rw [add_zero]) =
      foldParityRangeMap31 f p :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalHom_strictZero31 f) x.val)

#print axioms foldParityProject_hom31
#print axioms foldParityRangeHom_read31
#print axioms foldParityRangeHom_comp31
#print axioms foldParityRangeHom_strictZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
