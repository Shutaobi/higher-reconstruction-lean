import HigherReconstruction.DiagonalWalkNativeGraphMixedTensor31
import HigherReconstruction.DiagonalWalkActualGraphMixedKernel31
import HigherReconstruction.DiagonalWalkNativeGraphMixedWalkShape31
import HigherReconstruction.DiagonalWalkActualTensorReadWalk31

/-! The actual simultaneous restriction kernel is determined by the
ordinary tensors of the *original* one-seam graph inputs in every degree. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) (r : ℤ)
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 154000
local notation "B" => (Table.Graph.glue F)

def actualGraphMixedTensorMap31 : actualGraphMixedKer31 F r →ₗ[k] NativeGraphMixedTensor31 F r :=
  (nativeGraphMixedTensorRestrict31 F r).comp
    ((nativeHochActualTensorLinear31 B r).toLinearMap.comp (actualGraphMixedKer31 F r).subtype)

theorem nativeGraphMixedTensor_restrict_at31 {f g : NativeHochTensorCochains31 B r}
    (h : nativeGraphMixedTensorRestrict31 F r f=nativeGraphMixedTensorRestrict31 F r g)
    {c : T} {b : S} (m : NativeGraphMixedShapeData31 c b)
    (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inl b))
    (e : s=nativeGraphMixedShapeOfData31 F m) : f (.inr c) (.inl b) s=g (.inr c) (.inl b) s := by
  subst s
  exact congrFun (congrFun (congrFun h c) b) m

theorem actualGraphMixedTensorMap_injective31 : Function.Injective (actualGraphMixedTensorMap31 F r) := by
  intro f g h
  let E := nativeHochActualTensorLinear31 B r
  change nativeGraphMixedTensorRestrict31 F r (E f.val)=nativeGraphMixedTensorRestrict31 F r (E g.val) at h
  obtain ⟨hfL,hfR⟩ := (actualGraphMixedKer_mem31 F r f.val).mp f.property
  obtain ⟨hgL,hgR⟩ := (actualGraphMixedKer_mem31 F r g.val).mp g.property
  have hL : ∀ {x y : S} {n : ℤ} (w : Walk L x y)
      (e : w.deg+r=n), rawCoeff31 f.val.val (w.map (Table.Graph.left F)) (by rw [deg_map];exact e) =
        rawCoeff31 g.val.val (w.map (Table.Graph.left F)) (by rw [deg_map];exact e) := by
    intro x y n w e
    exact (((actualWalkPull31_zero_iff (left_total F) f.val).mp hfL) w e).trans
      ((((actualWalkPull31_zero_iff (left_total F) g.val).mp hgL) w e).symm)
  have hR : ∀ {x y : T} {n : ℤ} (w : Walk M x y)
      (e : w.deg+r=n), rawCoeff31 f.val.val (w.map (Table.Graph.right F)) (by rw [deg_map];exact e) =
        rawCoeff31 g.val.val (w.map (Table.Graph.right F)) (by rw [deg_map];exact e) := by
    intro x y n w e
    exact (((actualWalkPull31_zero_iff (right_total F) f.val).mp hfR) w e).trans
      ((((actualWalkPull31_zero_iff (right_total F) g.val).mp hgR) w e).symm)
  have hX : ∀ {c d : T} {a b : S} {p n : ℤ} (v : Walk L a b)
      (s : (M.hom d (F.obj a)).X p) (z : Walk M c d)
      (e : v.deg+(p-1+z.deg)+r=n),
      rawCoeff31 f.val.val (nativeGraphMixedWalk31 F v s z) (by rw [nativeGraphMixedWalk_deg31];exact e) =
        rawCoeff31 g.val.val (nativeGraphMixedWalk31 F v s z) (by rw [nativeGraphMixedWalk_deg31];exact e) := by
    intro c d a b p n v s z e
    let w := nativeGraphMixedWalk31 F v s z
    let m : NativeGraphMixedShapeData31 c b := ⟨d,a,p,nativeHochShapeOf31 v,nativeHochShapeOf31 z⟩
    have hs : nativeHochShapeOf31 w=nativeGraphMixedShapeOfData31 F m := nativeGraphMixedWalk_shape31 F v s z
    have H := nativeGraphMixedTensor_restrict_at31 F r h m (nativeHochShapeOf31 w) hs
    have e' : w.deg+r=n := by rw [nativeGraphMixedWalk_deg31];exact e
    let a' := nativeHochPureTensor31 (nativeHochShapeOf31 w) (nativeHochValues31 w)
    have e'' : nativeHochDeg31 (nativeHochShapeOf31 w)+r=n :=
      (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans e'
    exact (nativeHochActualTensor_valueOfWalk31 f.val w e').trans
      ((congrArg (fun D => (e'' ▸ D a' : (M.hom c (F.obj b)).X n)) H).trans
        (nativeHochActualTensor_valueOfWalk31 g.val w e').symm)
  have H : @rawCoeff31 _ _ _ B r f.val.val=@rawCoeff31 _ _ _ B r g.val.val :=
    nativeGraphTermsExt31 F f.val.property g.val.property hL hR hX
  apply Subtype.ext
  apply Subtype.ext
  exact (rawOfTerms_rawCoeff31 f.val.val).symm.trans
    ((congrArg (fun q : TermsAt B r => rawOfTerms31 q) H).trans (rawOfTerms_rawCoeff31 g.val.val))

#print axioms nativeGraphMixedTensor_restrict_at31
#print axioms actualGraphMixedTensorMap_injective31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
