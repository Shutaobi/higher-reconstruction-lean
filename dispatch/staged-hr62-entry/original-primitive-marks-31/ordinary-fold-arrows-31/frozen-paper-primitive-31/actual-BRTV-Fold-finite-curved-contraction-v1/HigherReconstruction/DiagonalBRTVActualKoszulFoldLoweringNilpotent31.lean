import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31

/-! A negative-two homogeneous operator on the actual finite window,
not a different filtered model, yields a nilpotent total map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable (A : KoszulBounded31 F)

theorem foldTotalHom_negTwo_pow_on31
    (f : Homogeneous A.base A.base (-2)) (m : ℕ) (i : ℤ) (x : A.base.cochain.X i) :
    ∃ y : A.base.cochain.X (i-2*(m:ℤ)),
      ((foldTotalHom31 f)^m) (foldTotalIn31 A i x) = foldTotalIn31 A (i-2*(m:ℤ)) y := by
  induction m with
  | zero =>
      have h : i=i-2*((0:ℕ):ℤ) := by omega
      refine ⟨castComponent A.base h x,?_⟩
      rw [pow_zero]
      exact (foldTotalIn_cast31 A h x).symm
  | succ m hm =>
      obtain ⟨z,hz⟩ := hm
      have h : target (i-2*(m:ℤ)) (-2) = i-2*((m+1:ℕ):ℤ) := by rw [target_eq]; omega
      refine ⟨castComponent A.base h (f _ z),?_⟩
      rw [pow_succ']
      change foldTotalHom31 f (((foldTotalHom31 f)^m) (foldTotalIn31 A i x)) = _
      rw [hz,foldTotalHom_on31]
      exact (foldTotalIn_cast31 A h (f _ z)).symm

theorem foldTotalHom_negTwo_nilpotent31 (f : Homogeneous A.base A.base (-2)) :
    (foldTotalHom31 f)^((A.base.upper-A.base.lower).toNat+1)=0 := by
  let m := (A.base.upper-A.base.lower).toNat+1
  change (foldTotalHom31 f)^m = 0
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change ((foldTotalHom31 f)^m) (foldTotalIn31 A i x) = 0
  by_cases hi : i ≤ A.base.upper
  · obtain ⟨y,hy⟩ := foldTotalHom_negTwo_pow_on31 A f m i x
    have ho : i-2*(m:ℤ) < A.base.lower := by dsimp only [m]; omega
    rw [hy,A.base.outside_zero _ (Or.inl ho) y,map_zero]
  · rw [A.base.outside_zero i (Or.inr (lt_of_not_ge hi)) x,map_zero,map_zero]

#print axioms foldTotalHom_negTwo_pow_on31
#print axioms foldTotalHom_negTwo_nilpotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
