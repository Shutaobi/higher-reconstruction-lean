import HigherReconstruction.HHBarUnfoldBase
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Bijectivity of the lifted unary term from a bijective parity unary term
alone. The inverse is constructed on basis labels, without assuming a supplied
Taylor inverse, a finite homogeneous fibre, or bounded degrees. -/

variable {f : List A → Letters k B}

theorem move_shift_origin (d : Bool) (g : A → ℤ) (x : A × ℤ) :
    move d g (wt d g x) (Finsupp.single x.1 (1:k)) = Finsupp.single x 1 := by
  obtain ⟨a,j⟩ := x
  rw [move_single]
  have e : (wt d g (a,j) - g a)/step d = j := by
    cases d <;> simp only [wt, step] <;> omega
  change Finsupp.single (a,(wt d g (a,j) - g a)/step d) (1:k) = _
  rw [e]

theorem Parity.unary_move (hf : Parity g h 0 f) (d : Bool) (n : ℤ) (x : Letters k A) :
    unary (lift d g h 0 f) (move d g n x) = move d h n (unary f x) := by
  have e : (unary (lift d g h 0 f)).comp (move d g n) = (move d h n).comp (unary f) := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, move_single, unary_single,
      unary_single, lift, cross_one, sign_zero, one_smul]
    change move d h (wt d g (a,(n-g a)/step d) + 0 + 0) (f [a]) = move d h n (f [a])
    rw [add_zero, add_zero]
    generalize e : f [a] = v
    conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single v, map_finsuppSum]
    apply Finsupp.sum_congr
    intro b hb
    have hp : h b ≡ g a [ZMOD 2] := by
      subst v
      simpa [degree] using hf [a] b hb
    have eb : (wt d g (a,(n-g a)/step d) - h b)/step d = (n-h b)/step d := by
      cases d <;> simp only [Int.ModEq, wt, step] at hp ⊢ <;> omega
    rw [move_single, move_single, eb]
  exact LinearMap.congr_fun e x

def unroll (d : Bool) (g : A → ℤ) (h : B → ℤ)
    (e : Letters k A ≃ₗ[k] Letters k B) : Letters k (B × ℤ) →ₗ[k] Letters k (A × ℤ) :=
  Finsupp.linearCombination k fun b =>
    move d g (wt d h b) (e.symm (Finsupp.single b.1 1))

theorem unroll_apply (d : Bool) (g : A → ℤ) (h : B → ℤ)
    (e : Letters k A ≃ₗ[k] Letters k B) (n : ℤ) {y : Letters k (B × ℤ)}
    (hy : ∀ b ∈ y.support, wt d h b = n) :
    unroll d g h e y = move d g n (e.symm (forget y)) := by
  rw [unroll, Finsupp.linearCombination_apply]
  conv_rhs => rw [← Finsupp.sum_single y, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  apply Finsupp.sum_congr
  intro b hb
  rw [hy b hb, forget_single, ← map_smul, ← map_smul, Finsupp.smul_single', mul_one]

theorem Parity.bij (hf : Parity g h 0 f) (d : Bool) (iso : Function.Bijective (unary f)) :
    Function.Bijective (unary (lift d g h 0 f)) := by
  let e := LinearEquiv.ofBijective (unary f) iso
  have el : (unroll d g h e).comp (unary (lift d g h 0 f)) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro x r
    rw [show Finsupp.single x r = r • Finsupp.single x (1:k) by simp, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.id_apply, unary_single]
    have hx : ∀ b ∈ (lift d g h 0 f [x]).support, wt d h b = wt d g x := by
      intro b hb
      simpa [degree] using hf.grade d [x] (by simp) b hb
    rw [unroll_apply d g h e _ hx, forget_lift, cross_one, sign_zero, one_smul,
      List.map_cons, List.map_nil, ← unary_single f x.1]
    change move d g _ (e.symm (e _)) = _
    rw [e.symm_apply_apply, move_shift_origin]
  have er : (unary (lift d g h 0 f)).comp (unroll d g h e) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro x r
    rw [show Finsupp.single x r = r • Finsupp.single x (1:k) by simp, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.id_apply, unroll, Finsupp.linearCombination_single,
      one_smul, hf.unary_move]
    change move d h _ (e (e.symm _)) = _
    rw [e.apply_symm_apply, move_shift_origin]
  exact ⟨Function.LeftInverse.injective (f:=unary (lift d g h 0 f)) (g:=unroll d g h e)
    (fun x => LinearMap.congr_fun el x),fun y => ⟨_,LinearMap.congr_fun er y⟩⟩

#print axioms Parity.unary_move
#print axioms Parity.bij
end HigherReconstruction.Characteristic.Unfold
