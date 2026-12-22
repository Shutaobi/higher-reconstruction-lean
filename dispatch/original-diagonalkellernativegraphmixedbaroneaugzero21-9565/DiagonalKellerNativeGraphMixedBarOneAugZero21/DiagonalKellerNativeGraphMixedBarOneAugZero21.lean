import HigherReconstruction.DiagonalKellerNativeGraphMixedBarLeftOneLinear21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarRightOneLinear21

/-! The augmentation kills each actual linear arity-one horizontal
boundary on the entire original four-factor tensor cell. This is the
linear extension of the two checked exterior-minus-seam identities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem zeroAug_tmulFour_ext21
    {A U X B V : Type*} [AddCommGroup A] [Module k A] [AddCommGroup U] [Module k U]
    [AddCommGroup X] [Module k X] [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    (f : (A ⊗[k] (U ⊗[k] (X ⊗[k] B))) →ₗ[k] V)
    (h : ∀ a u x b, f (a ⊗ₜ[k] (u ⊗ₜ[k] (x ⊗ₜ[k] b)))=0) : f=0 := by
  apply TensorProduct.ext'
  intro a z
  change f (a ⊗ₜ[k] z)=0
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x b => exact h a u x b
    | add y z hy hz => simp [TensorProduct.tmul_add,hy,hz]
  | add y z hy hz => simp [TensorProduct.tmul_add,hy,hz]

theorem nativeKellerMixedBarZeroAug_leftOneLinear21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (a₀ : S) (p : ℤ) :
    (nativeKellerMixedBarZeroAug21 F a b (n+p)).comp
      (nativeKellerMixedBarLeftOneBoundaryLM21 F a b i a₀ p) = 0 := by
  apply zeroAug_tmulFour_ext21
  intro uA vA x uB
  exact (congrArg (nativeKellerMixedBarZeroAug21 F a b (n+p))
    (nativeKellerMixedBarLeftOneBoundaryLM_pure21 F a b i a₀ p uA vA x uB)).trans
    (nativeKellerMixedBarZeroAug_leftOneBoundary21 F a b i a₀ p uA vA x uB)

theorem nativeKellerMixedBarZeroAug_rightOneLinear21 {n : ℤ}
    (i : NativeKellerMixedBarZeroIndex21 S T n) (b₁ : T) (p : ℤ) :
    (nativeKellerMixedBarZeroAug21 F a b (n+p)).comp
      (nativeKellerMixedBarRightOneBoundaryLM21 F a b i b₁ p) = 0 := by
  apply zeroAug_tmulFour_ext21
  intro uA x vB uB
  exact (congrArg (nativeKellerMixedBarZeroAug21 F a b (n+p))
    (nativeKellerMixedBarRightOneBoundaryLM_pure21 F a b i b₁ p uA x vB uB)).trans
    (nativeKellerMixedBarZeroAug_rightOneBoundary21 F a b i b₁ p uA x vB uB)

#print axioms nativeKellerMixedBarZeroAug_leftOneLinear21
#print axioms nativeKellerMixedBarZeroAug_rightOneLinear21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
