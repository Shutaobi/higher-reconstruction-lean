import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31

/-! On the actual bounded total carrier, a positive-two homogeneous
endomorphism is nilpotent by its original finite upper window. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

theorem foldTotalHom_posTwo_pow_on31
    (f : Homogeneous A.base A.base 2) (m : ℕ) (i : ℤ) (x : A.base.cochain.X i) :
    ∃ y : A.base.cochain.X (i+2*(m:ℤ)),
      ((foldTotalHom31 f)^m) (foldTotalIn31 A i x) = foldTotalIn31 A (i+2*(m:ℤ)) y := by
  induction m with
  | zero =>
      have h : i=i+2*((0:ℕ):ℤ) := by omega
      refine ⟨castComponent A.base h x,?_⟩
      rw [pow_zero]
      exact (foldTotalIn_cast31 A h x).symm
  | succ m hm =>
      obtain ⟨z,hz⟩ := hm
      have h : target (i+2*(m:ℤ)) 2 = i+2*((m+1:ℕ):ℤ) := by rw [target_eq]; omega
      refine ⟨castComponent A.base h (f _ z),?_⟩
      rw [pow_succ']
      change foldTotalHom31 f (((foldTotalHom31 f)^m) (foldTotalIn31 A i x)) = _
      rw [hz,foldTotalHom_on31]
      exact (foldTotalIn_cast31 A h (f _ z)).symm

theorem foldTotalHom_posTwo_nilpotent31 (f : Homogeneous A.base A.base 2) :
    (foldTotalHom31 f)^((A.base.upper-A.base.lower).toNat+1)=0 := by
  let m := (A.base.upper-A.base.lower).toNat+1
  change (foldTotalHom31 f)^m = 0
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change ((foldTotalHom31 f)^m) (foldTotalIn31 A i x) = 0
  by_cases hi : A.base.lower ≤ i
  · obtain ⟨y,hy⟩ := foldTotalHom_posTwo_pow_on31 A f m i x
    have ho : A.base.upper < i+2*(m:ℤ) := by dsimp only [m]; omega
    rw [hy,A.base.outside_zero _ (Or.inr ho) y,map_zero]
  · rw [A.base.outside_zero i (Or.inl (lt_of_not_ge hi)) x,map_zero,map_zero]

#print axioms foldTotalHom_posTwo_pow_on31
#print axioms foldTotalHom_posTwo_nilpotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
