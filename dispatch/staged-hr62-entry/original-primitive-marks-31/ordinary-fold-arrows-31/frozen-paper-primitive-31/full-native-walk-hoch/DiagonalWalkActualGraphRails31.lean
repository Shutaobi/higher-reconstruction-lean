import HigherReconstruction.DiagonalWalkActualTensorRestriction31
import HigherReconstruction.DiagonalWalkNativeGraphLeftTensorExt31
import HigherReconstruction.DiagonalWalkNativeGraphRightTensorExt31

/-! Degreewise surjectivity of the two literal restrictions from the
original triangular graph. The result concerns actual cochains,
not cohomology or a chain section; the mixed cylinder term remains. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) (r : ℤ)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 159000
local notation "B" => (Table.Graph.glue F)

theorem nativeGraphIntCast_cancel31 {X : ℤ → Type*} {i j : ℤ} (e : i=j) (x : X j) :
    (e ▸ (e.symm ▸ x))=x := by subst j;rfl

def actualGraphRailsExtension31 (a : multilinearTerms31 L r) (b : multilinearTerms31 M r) :
    multilinearTerms31 B r :=
  (nativeHochActualTensorLinear31 B r).symm
    (nativeGraphLeftTensorExt31 F (nativeHochActualTensorLinear31 L r a) +
      nativeGraphRightTensorExt31 F (nativeHochActualTensorLinear31 M r b))

theorem actualGraphRailsExtension_left31 (a : multilinearTerms31 L r) (b : multilinearTerms31 M r) :
    actualWalkPull31 (left_total F) r (actualGraphRailsExtension31 F r a b)=a := by
  let A := nativeHochActualTensorLinear31 L r a
  let C := nativeHochActualTensorLinear31 M r b
  let Z := actualGraphRailsExtension31 F r a b
  have hZ : nativeHochActualTensorLinear31 B r Z =
      nativeGraphLeftTensorExt31 F A+nativeGraphRightTensorExt31 F C :=
    (nativeHochActualTensorLinear31 B r).apply_symm_apply _
  apply (nativeHochActualTensorLinear31 L r).injective
  funext x y s
  apply nativeHochTensor_ext31 s
  intro a'
  let t := nativeHochShapeMap31 (Table.Graph.left F) s
  let b' := nativeHochTensorMap31 (Table.Graph.left F) s (nativeHochPureTensor31 s a')
  let e := congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.left F) s)
  have h := nativeActualTensorPull_read31 (left_total F) Z s a'
  change nativeHochActualTensorLinear31 L r (actualWalkPull31 (left_total F) r Z)
    x y s (nativeHochPureTensor31 s a') =
      e ▸ nativeHochActualTensorLinear31 B r Z (.inl x) (.inl y) t b' at h
  rw [hZ] at h
  have hs : (nativeGraphLeftTensorExt31 F A+nativeGraphRightTensorExt31 F C) (.inl x) (.inl y) t b' =
      e.symm ▸ A x y s (nativeHochPureTensor31 s a') := by
    change nativeGraphLeftTensorExt31 F A (.inl x) (.inl y) t b'+
      nativeGraphRightTensorExt31 F C (.inl x) (.inl y) t b'=_
    rw [nativeGraphLeftTensorExt_left31,nativeGraphRightTensorExt_left31,add_zero]
  exact h.trans ((congrArg (fun z => e ▸ z) hs).trans (nativeGraphIntCast_cancel31 e _))

theorem actualGraphRailsExtension_right31 (a : multilinearTerms31 L r) (b : multilinearTerms31 M r) :
    actualWalkPull31 (right_total F) r (actualGraphRailsExtension31 F r a b)=b := by
  let A := nativeHochActualTensorLinear31 L r a
  let C := nativeHochActualTensorLinear31 M r b
  let Z := actualGraphRailsExtension31 F r a b
  have hZ : nativeHochActualTensorLinear31 B r Z =
      nativeGraphLeftTensorExt31 F A+nativeGraphRightTensorExt31 F C :=
    (nativeHochActualTensorLinear31 B r).apply_symm_apply _
  apply (nativeHochActualTensorLinear31 M r).injective
  funext x y s
  apply nativeHochTensor_ext31 s
  intro a'
  let t := nativeHochShapeMap31 (Table.Graph.right F) s
  let b' := nativeHochTensorMap31 (Table.Graph.right F) s (nativeHochPureTensor31 s a')
  let e := congrArg (·+r) (nativeHochShapeMap_deg31 (Table.Graph.right F) s)
  have h := nativeActualTensorPull_read31 (right_total F) Z s a'
  change nativeHochActualTensorLinear31 M r (actualWalkPull31 (right_total F) r Z)
    x y s (nativeHochPureTensor31 s a') =
      e ▸ nativeHochActualTensorLinear31 B r Z (.inr x) (.inr y) t b' at h
  rw [hZ] at h
  have hs : (nativeGraphLeftTensorExt31 F A+nativeGraphRightTensorExt31 F C) (.inr x) (.inr y) t b' =
      e.symm ▸ C x y s (nativeHochPureTensor31 s a') := by
    change nativeGraphLeftTensorExt31 F A (.inr x) (.inr y) t b'+
      nativeGraphRightTensorExt31 F C (.inr x) (.inr y) t b'=_
    rw [nativeGraphLeftTensorExt_right31,nativeGraphRightTensorExt_right31,zero_add]
  exact h.trans ((congrArg (fun z => e ▸ z) hs).trans (nativeGraphIntCast_cancel31 e _))

theorem actualGraphRails_degreeSurjective31 :
    Function.Surjective (fun x : multilinearTerms31 B r =>
      (actualWalkPull31 (left_total F) r x,actualWalkPull31 (right_total F) r x)) := by
  intro y
  exact ⟨actualGraphRailsExtension31 F r y.1 y.2,
    Prod.ext (actualGraphRailsExtension_left31 F r y.1 y.2)
      (actualGraphRailsExtension_right31 F r y.1 y.2)⟩

#print axioms actualGraphRailsExtension_left31
#print axioms actualGraphRailsExtension_right31
#print axioms actualGraphRails_degreeSurjective31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
