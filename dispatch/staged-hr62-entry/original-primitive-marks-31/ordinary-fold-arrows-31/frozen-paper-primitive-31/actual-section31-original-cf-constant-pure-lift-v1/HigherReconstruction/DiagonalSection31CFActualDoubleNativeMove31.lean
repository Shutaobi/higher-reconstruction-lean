import HigherReconstruction.HHBarUnfoldLaurent

/-! Doubling the original native output label equals the odd move
on its paritied support. No commutation of all fixed cochains with
Laurent multiplication is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
variable {k B : Type*} [Field k]

theorem printedCFDoubleNativeMove31 (g : B → ℤ) (n : ℤ) (Z : Letters k B)
    (hg : ∀ b ∈ Z.support, g b ≡ n [ZMOD 2]) :
    double (move false g n Z) = move true g n Z := by
  conv_lhs => rw [← Finsupp.sum_single Z,map_finsuppSum,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single Z,map_finsuppSum]
  apply Finsupp.sum_congr
  intro b hb
  rw [move_single,double_single,move_single]
  have hp := hg b hb
  change (g b)%2 = n%2 at hp
  have q : 2*((n-g b)/2) = (n-g b)/1 := by omega
  change Finsupp.single (b,2*((n-g b)/2)) (Z b) =
    Finsupp.single (b,(n-g b)/1) (Z b)
  rw [q]

#print axioms printedCFDoubleNativeMove31
end HigherReconstruction.Characteristic.Unfold
