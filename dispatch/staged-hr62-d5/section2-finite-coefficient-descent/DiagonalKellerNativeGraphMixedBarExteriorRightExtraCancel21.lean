import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightExtra21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightOuter21

/-! The actual right exterior unit identity on the whole original
mixed tensor. The raw identity is the right unit law. The signed
right exterior and right extra have the same shorter-inside phase,
so their signed composite is also the identity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarExteriorRightTriple_ext21 {O C R V : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup C] [Module k C]
    [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (f g : (O ⊗[k] (C ⊗[k] R)) →ₗ[k] V)
    (h : ∀ o x e, f (o ⊗ₜ[k] (x ⊗ₜ[k] e)) = g (o ⊗ₜ[k] (x ⊗ₜ[k] e))) : f=g := by
  apply TensorProduct.ext'
  intro o z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x e => exact h o x e
  | add z₀ z₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedBarExteriorRightRawOuter_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightRawOuter21 F a b I b j (add_zero r)).comp
      (nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r) = LinearMap.id := by
  apply nativeKellerMixedBarExteriorRightTriple_ext21
  intro o x e
  let d := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b j (add_zero r)
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  change d (s (o ⊗ₜ[k] (x ⊗ₜ[k] e)))=o ⊗ₜ[k] (x ⊗ₜ[k] e)
  exact (congrArg d (nativeKellerMixedBarExteriorRightRawExtra_read21 F a b I j r o x e)).trans
    ((nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b j (add_zero r) o x e (M.id b)).trans
      (congrArg (fun f : (M.hom b b₁).X r => o ⊗ₜ[k] (x ⊗ₜ[k] f)) (M.unit e).2))

theorem nativeKellerMixedBarExteriorRightOuter_extra21 {b₁ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ) :
    (nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b j (add_zero r)).comp
      (nativeKellerMixedBarExteriorRightExtra21 F a b I j r) = LinearMap.id := by
  let d := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b j (add_zero r)
  let s := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  have h : d.comp s=LinearMap.id := nativeKellerMixedBarExteriorRightRawOuter_extra21 F a b I j r
  change (-(twist σ d)).comp (-(twist σ s))=LinearMap.id
  by_cases e : σ%2=0
  · simp only [twist,if_pos e]
    apply LinearMap.ext
    intro x
    change -(d (-(s x)))=x
    exact (congrArg Neg.neg (map_neg d (s x))).trans
      ((neg_neg _).trans (LinearMap.congr_fun h x))
  · simp only [twist,if_neg e,neg_neg]
    exact h

#print axioms nativeKellerMixedBarExteriorRightRawOuter_extra21
#print axioms nativeKellerMixedBarExteriorRightOuter_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
