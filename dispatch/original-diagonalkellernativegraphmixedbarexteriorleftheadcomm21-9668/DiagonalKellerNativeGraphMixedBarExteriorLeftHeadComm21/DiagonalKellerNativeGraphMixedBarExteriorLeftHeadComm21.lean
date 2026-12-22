import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftHeadMerge21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftOuter21

/-! The first shifted horizontal face commutes with the original
left extra degeneration, with the actual old suspended head sign.
For an exterior arrow of degree j the target's underlying head
product differs from the raw exterior product by twist (j-1).
No equality for the remainder of the horizontal face list is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarExteriorHead_ext21
    {U V A W B Z : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]
    [AddCommGroup B] [Module k B] [AddCommGroup Z] [Module k Z]
    (f g : (U ⊗[k] (((V ⊗[k] A) ⊗[k] W) ⊗[k] B)) →ₗ[k] Z)
    (h : ∀ u v x z y, f (u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      g (u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y))) : f=g := by
  apply TensorProduct.ext'
  intro u r
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul t y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q z =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul v x => exact h u v x z y
      | add q q' hq hq' => simp [TensorProduct.add_tmul,TensorProduct.tmul_add,hq,hq']
    | add t t' ht ht' => simp [TensorProduct.add_tmul,TensorProduct.tmul_add,ht,ht']
  | add r r' hr hr' => simp [TensorProduct.tmul_add,hr,hr']

theorem nativeKellerMixedBarExteriorLeftHeadMerge_extra21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ) :
    (nativeKellerMixedBarExteriorLeftHeadMerge21 F a b (a₂:=a₂) I j p r).comp
        (nativeKellerMixedBarExteriorLeftExtra21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) =
      twist (j-1) ((nativeKellerMixedBarExteriorLeftExtra21 F a b I (j+p) r).comp
        (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p))) := by
  apply nativeKellerMixedBarExteriorHead_ext21
  intro u v x z y
  let J := nativeGraphKellerIndexPrepend21 a₂ p I
  let t := u ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
  let h := nativeKellerMixedBarExteriorLeftHeadMerge21 F a b (a₂:=a₂) I j p r
  let d₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b I (j+p) r
  let m := L.m (rfl : j+p=j+p) u v
  let pack (w : (L.hom a₁ a).X (j+p)) :
      NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a (j+p) I) 0 r :=
    (L.id a) ⊗ₜ[k] (((w ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)
  have hL : h (s t)=pack (twist (j-1) m) :=
    (congrArg h (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b J j r u (v ⊗ₜ[k] x) z y)).trans
      (nativeKellerMixedBarExteriorLeftHeadMerge_pure21 F a b (a₂:=a₂) I j p r (L.id a) u v x z y)
  have hR : s' (d₀ t)=pack m :=
    (congrArg s' (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
      (rfl : j+p=j+p) u v x z y)).trans
        (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I (j+p) r m x z y)
  have hTwist : pack (twist (j-1) m)=twist (j-1) (pack m) := by
    by_cases e : (j-1)%2=0
    · simp only [twist,if_pos e]
    · simp only [twist,if_neg e,pack,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  change h (s t)=(twist (j-1) (s'.comp d₀)) t
  calc
    _ = pack (twist (j-1) m) := hL
    _ = twist (j-1) (pack m) := hTwist
    _ = twist (j-1) (s' (d₀ t)) := congrArg (twist (j-1)) hR.symm
    _ = _ := by
      by_cases e : (j-1)%2=0
      · simp only [twist,if_pos e,LinearMap.comp_apply]
      · simp only [twist,if_neg e,LinearMap.neg_apply,LinearMap.comp_apply]

#print axioms nativeKellerMixedBarExteriorLeftHeadMerge_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
