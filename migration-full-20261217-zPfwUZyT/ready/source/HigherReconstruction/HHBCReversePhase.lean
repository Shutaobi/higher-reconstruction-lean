import HigherReconstruction.LDTransfer
/-! The degree phase at both marked endpoints cancels on the actual
cohomology of a COS path. The reverse transfer reads the same quotient
after precomposing by the native degree phase. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open COS HHBarMap.DGSide
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k : Type u} [Field k] {X Y : Live k}

private theorem phase_sq (n : ℤ) :
    koszulSign k n * koszulSign k n = 1 := by unfold koszulSign; split <;> simp

def phase (W : Type u) [AddCommGroup W] [Module k W] (n : ℤ) : W ≃ₗ[k] W where
  toLinearMap := koszulSign k n • LinearMap.id
  invFun x := koszulSign k n • x
  left_inv x := by change koszulSign k n • koszulSign k n • x = x; rw [smul_smul,phase_sq,one_smul]
  right_inv x := by change koszulSign k n • koszulSign k n • x = x; rw [smul_smul,phase_sq,one_smul]

theorem path_phase (p : Zigzag X.val Y.val) (n : ℤ) (x : H X.val n) :
    (phase (k:=k) (H Y.val n) n).symm
      (p.equiv n (phase (k:=k) (H X.val n) n x)) = p.equiv n x := by
  change koszulSign k n • p.equiv n (koszulSign k n • x) = _
  rw [map_smul,smul_smul,phase_sq,one_smul]

theorem marked_path_phase {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (p : Zigzag X.val Y.val) (n : ℤ)
    (α : V ≃ₗ[k] H X.val n) (β : W ≃ₗ[k] H Y.val n) (v : V) :
    (β.trans (phase (k:=k) (H Y.val n) n)).symm
      (p.equiv n ((α.trans (phase (k:=k) (H X.val n) n)) v)) =
      β.symm (p.equiv n (α v)) := by
  change β.symm ((phase (k:=k) (H Y.val n) n).symm (p.equiv n
    (phase (k:=k) (H X.val n) n (α v)))) = _
  rw [path_phase]

theorem reverse_phase (P : Coordinates Y) (R : Frame Y)
    (q : Letters k P.I →ₗ[k] Letters k R.I)
    (Γ : Letters k P.I →ₗ[k] Letters k P.I)
    (γ : ∀ n (z : Cy Y n), Γ (P.r.symm z.val) = P.r.symm ((koszulSign k n • z : Cy Y n).val))
    (read : ∀ n (z : Cy Y n), q (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries Y.val.W Y.val.d n).mkQ z)))
    (n : ℤ) (z : Cy Y n) :
    (q.comp Γ) (P.r.symm z.val) =
      R.mark.symm (DFinsupp.single n
        ((phase (k:=k) (H Y.val n) n).symm ((At.boundaries Y.val.W Y.val.d n).mkQ z))) := by
  rw [LinearMap.comp_apply,γ,read,map_smul]
  rfl

#print axioms path_phase
#print axioms marked_path_phase
#print axioms reverse_phase
end HigherReconstruction.HHPrimitive.Anchor.Local
end
