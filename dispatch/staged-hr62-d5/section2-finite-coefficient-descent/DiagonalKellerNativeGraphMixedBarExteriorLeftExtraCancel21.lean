import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftOuter21

/-! The actual first left exterior face cancels the actual left
extra degeneracy on the same arbitrary-arity free tensor cell.
The proof is the original left unit law, extended over each tensor
factor. It is not the remaining simplicial face identities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarExterior_tmulExt21
    {U A W B V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup A] [Module k A]
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    [AddCommGroup V] [Module k V]
    (f g : (U ⊗[k] ((A ⊗[k] W) ⊗[k] B)) →ₗ[k] V)
    (h : ∀ u x z y, f (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      g (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y))) : f=g := by
  apply TensorProduct.ext'
  intro u t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v y =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => exact h u x z y
    | add v w hv hw => simp [TensorProduct.add_tmul,TensorProduct.tmul_add,hv,hw]
  | add t t' ht ht' => simp [TensorProduct.tmul_add,ht,ht']

theorem nativeKellerMixedBarExteriorLeftOuter_extra21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add p)).comp
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r) = LinearMap.id := by
  apply nativeKellerMixedBarExterior_tmulExt21
  intro u x z y
  let face := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add p)
  let extra := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  change face (extra (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y))) = u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)
  exact (congrArg face (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I p r u x z y)).trans
    ((nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a) I r (zero_add p)
      (L.id a) u x z y).trans
      (congrArg (fun v : (L.hom a₁ a).X p => v ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) (L.unit u).1))

#print axioms nativeKellerMixedBarExteriorLeftOuter_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
