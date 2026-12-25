import HigherReconstruction.PaperJoins.Sec052NativeHHPointSquare
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open FixedPhi.Ordinary
universe u
variable {k R S A B X Y : Type u} [Field k] [Ring R] [Ring S] [Ring A] [Ring B]
  [Algebra k R] [Algebra k S] [Algebra (O k) R] [Algebra (O k) S]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [Algebra k A] [Algebra k B]
  [IsLocalRing (O k)] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (P : Parameter k A R) (Q : Parameter k B S) (φ : A ≃ₐ[k] B)
  (a : X ≃ₗ[k] Principal k R) (b : Y ≃ₗ[k] Principal k S)
  (e : X ≃ₗ[k] Y)
set_option maxHeartbeats 1100000 in
theorem nativeWordFromActualPhiRead52
    (comm : ∀ x, b (e x) = (P.intrinsic Q φ).loc (a x))
    (f : List A → (X →ₗ[k] k)) (w : List B) (z : Y) :
    let ja := nativePrincipalDualRead52 a
    let jb := nativePrincipalDualRead52 b
    jb (push (P.intrinsic Q φ).change (fun xs => ja.symm (f xs)) w) z =
      f (w.map φ.symm) (e.symm z) := by
  intro ja jb
  let e₀ := (a.trans (P.intrinsic Q φ).loc).trans b.symm
  have same (x : X) : e x = e₀ x := by
    apply b.injective
    change b (e x) = b (b.symm ((P.intrinsic Q φ).loc (a x)))
    rw [b.apply_symm_apply]
    exact comm x
  have inv : e₀.symm z = e.symm z := by
    apply e₀.injective
    exact (e₀.apply_symm_apply z).trans
      ((e.apply_symm_apply z).symm.trans (same (e.symm z)))
  exact (nativePrincipalPhiWord52 P Q φ a b f w z).trans
    (congrArg (f (w.map φ.symm)) inv)
#print axioms nativeWordFromActualPhiRead52
end HigherReconstruction.ResidueDual.Parameter
end
