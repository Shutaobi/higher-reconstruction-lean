import HigherReconstruction.DiagonalWalkActualGraphMixedTensorInjective31

/-! The simultaneous *actual* graph restriction kernel in each degree
is exactly the product of mixed tensors. The induced linear equivalence
here makes no claim about identification of its differential with
Keller's two-sided bar complex. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 159000

theorem nativeHochActualTensor_valueOfWalk_of_zero31 {r n : ℤ} {x y : S}
    (f : multilinearTerms31 L r) (w : Walk L x y) (h : w.deg+r=n)
    (h₀ : nativeHochActualTensorLinear31 L r f x y (nativeHochShapeOf31 w)=0) :
    rawCoeff31 f.val w h=0 := by
  let e : nativeHochDeg31 (nativeHochShapeOf31 w)+r=n :=
    (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
  let a := nativeHochPureTensor31 (nativeHochShapeOf31 w) (nativeHochValues31 w)
  let E := nativeHochActualTensorLinear31 L r f x y (nativeHochShapeOf31 w)
  calc
    _ = rawDiffTransportLM31 (L.hom x y) e (E a) :=
      (nativeHochActualTensor_valueOfWalk31 f w h).trans (rawDiffTransportLM31_apply (L.hom x y) e (E a)).symm
    _ = rawDiffTransportLM31 (L.hom x y) e 0 := by
      change rawDiffTransportLM31 (L.hom x y) e
        (nativeHochActualTensorLinear31 L r f x y (nativeHochShapeOf31 w) a)=_
      rw [h₀,LinearMap.zero_apply]
    _ = 0 := map_zero _

variable (F : L.Embedding M) (r : ℤ)
local notation "B" => (Table.Graph.glue F)

theorem actualGraphMixedTensorMap_surjective31 : Function.Surjective (actualGraphMixedTensorMap31 F r) := by
  intro f
  let E := nativeHochActualTensorLinear31 B r
  let A := E.symm (nativeGraphMixedTensorExtend31 F r f)
  have hA : E A=nativeGraphMixedTensorExtend31 F r f := E.apply_symm_apply _
  have h₀ : A ∈ actualGraphMixedKer31 F r := by
    apply (actualGraphMixedKer_mem31 F r A).mpr
    constructor
    · apply (actualWalkPull31_zero_iff (left_total F) A).mpr
      intro x y n w e
      let w' := w.map (Table.Graph.left F)
      have e' : w'.deg+r=n := by rw [deg_map];exact e
      apply nativeHochActualTensor_valueOfWalk_of_zero31 A w' e'
      change E A (.inl x) (.inl y) (nativeHochShapeOf31 w')=0
      rw [hA]
      exact nativeGraphMixedTensorExtend_left31 F r f (nativeHochShapeOf31 w')
    · apply (actualWalkPull31_zero_iff (right_total F) A).mpr
      intro x y n w e
      let w' := w.map (Table.Graph.right F)
      have e' : w'.deg+r=n := by rw [deg_map];exact e
      apply nativeHochActualTensor_valueOfWalk_of_zero31 A w' e'
      change E A (.inr x) (.inr y) (nativeHochShapeOf31 w')=0
      rw [hA]
      exact nativeGraphMixedTensorExtend_right31 F r f (nativeHochShapeOf31 w')
  refine ⟨⟨A,h₀⟩,?_⟩
  change nativeGraphMixedTensorRestrict31 F r (E A)=f
  rw [hA,nativeGraphMixedTensorRestrict_extend31]

def actualGraphMixedTensorEquiv31 : actualGraphMixedKer31 F r ≃ₗ[k] NativeGraphMixedTensor31 F r :=
  LinearEquiv.ofBijective (actualGraphMixedTensorMap31 F r)
    ⟨actualGraphMixedTensorMap_injective31 F r,actualGraphMixedTensorMap_surjective31 F r⟩

#print axioms nativeHochActualTensor_valueOfWalk_of_zero31
#print axioms actualGraphMixedTensorMap_surjective31
#print axioms actualGraphMixedTensorEquiv31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
