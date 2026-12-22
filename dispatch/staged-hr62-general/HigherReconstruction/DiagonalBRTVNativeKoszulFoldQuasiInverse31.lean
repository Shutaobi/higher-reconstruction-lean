import HigherReconstruction.DiagonalBRTVNativeKoszulFoldConePrimitivePair31

/-! A true strict K quasi-isomorphism between bounded termwise
projectives has a homotopy inverse after Fold. The inverse is the
(2,1) block of the actual odd cone primitive. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

structure NativeFoldInverse31 where
  inv : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 A
  sourceH : Module.End (P k I) (foldTotalCarrier31 A)
  targetH : Module.End (P k I) (foldTotalCarrier31 B)
  comm : ∀ z, foldTotalCurved31 A (inv z) = inv (foldTotalCurved31 B z)
  sourceLaw : ∀ z, inv (foldTotalMap31 f z) -
    (foldTotalCurved31 A (sourceH z) + sourceH (foldTotalCurved31 A z)) = z
  targetLaw : ∀ z, foldTotalCurved31 B (targetH z) +
    foldTotalMap31 f (inv z) + targetH (foldTotalCurved31 B z) = z
  invParity : ∀ p z, foldParityProject31 A (p+1+1) (inv z) = inv (foldParityProject31 B p z)
  sourceParity : ∀ p z, foldParityProject31 A (p+1+1) (sourceH z) =
    sourceH (foldParityProject31 A (p+1) z)
  targetParity : ∀ p z, foldParityProject31 B (p+1) (targetH z) =
    targetH (foldParityProject31 B p z)

def nativeFoldInverse_of_quasi31 (hf : quasi31 F f)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) : NativeFoldInverse31 f := by
  let W := (coneFoldPrimitivePair31 f hf hA hB).choose
  have hW := (coneFoldPrimitivePair31 f hf hA hB).choose_spec
  let inv := (LinearMap.snd _ _ _).comp (W.comp (LinearMap.id.prod 0))
  let hB' := (LinearMap.fst _ _ _).comp (W.comp (LinearMap.id.prod 0))
  let hA' := (LinearMap.snd _ _ _).comp (W.comp ((0 : foldTotalCarrier31 A →ₗ[P k I]
    foldTotalCarrier31 B).prod LinearMap.id))
  have eB (z : foldTotalCarrier31 B) :
      coneFoldCurvedPair31 f (z,0) = (foldTotalCurved31 B z,0) := by
    rw [coneFoldCurvedPair_apply31,map_zero,map_zero,add_zero,neg_zero]
  have eA (z : foldTotalCarrier31 A) :
      coneFoldCurvedPair31 f (0,z) = (foldTotalMap31 f z,-foldTotalCurved31 A z) := by
    rw [coneFoldCurvedPair_apply31,map_zero,zero_add]
  have comm (z : foldTotalCarrier31 B) : foldTotalCurved31 A (inv z) = inv (foldTotalCurved31 B z) := by
    have h := hW.1 (z,0)
    rw [eB,coneFoldCurvedPair_apply31] at h
    have h' : -(foldTotalCurved31 A (inv z)) + inv (foldTotalCurved31 B z) = 0 := congrArg Prod.snd h
    calc
      _ = foldTotalCurved31 A (inv z) + (-(foldTotalCurved31 A (inv z)) + inv (foldTotalCurved31 B z)) := by
        rw [h',add_zero]
      _ = _ := by abel
  have hs (z : foldTotalCarrier31 A) : inv (foldTotalMap31 f z) -
      (foldTotalCurved31 A (hA' z) + hA' (foldTotalCurved31 A z)) = z := by
    have h := hW.1 (0,z)
    rw [eA,coneFoldCurvedPair_apply31] at h
    have h' : -(foldTotalCurved31 A (hA' z)) +
        (W (foldTotalMap31 f z,-foldTotalCurved31 A z)).2 = z := congrArg Prod.snd h
    have hpair : (foldTotalMap31 f z,-foldTotalCurved31 A z) =
        (foldTotalMap31 f z,0) - (0,foldTotalCurved31 A z) :=
      Prod.ext (sub_zero _).symm (zero_sub _).symm
    rw [hpair,map_sub] at h'
    change -(foldTotalCurved31 A (hA' z)) + (inv (foldTotalMap31 f z) - hA' (foldTotalCurved31 A z)) = z at h'
    calc
      _ = -(foldTotalCurved31 A (hA' z)) + (inv (foldTotalMap31 f z) - hA' (foldTotalCurved31 A z)) := by abel
      _ = _ := h'
  have ht (z : foldTotalCarrier31 B) : foldTotalCurved31 B (hB' z) +
      foldTotalMap31 f (inv z) + hB' (foldTotalCurved31 B z) = z := by
    have h := hW.1 (z,0)
    rw [eB,coneFoldCurvedPair_apply31] at h
    exact congrArg Prod.fst h
  refine ⟨inv,hA',hB',comm,hs,ht,?_,?_,?_⟩
  · intro p z
    have h := congrArg Prod.snd (hW.2 p (p+1) rfl (z,0))
    change foldParityProject31 A (p+1+1) (inv z) =
      (W (foldParityProject31 B p z,foldParityProject31 A (p+1) 0)).2 at h
    rw [map_zero] at h
    exact h
  · intro p z
    have h := congrArg Prod.snd (hW.2 p (p+1) rfl (0,z))
    change foldParityProject31 A (p+1+1) (hA' z) =
      (W (foldParityProject31 B p 0,foldParityProject31 A (p+1) z)).2 at h
    rw [map_zero] at h
    exact h
  · intro p z
    have h := congrArg Prod.fst (hW.2 p (p+1) rfl (z,0))
    change foldParityProject31 B (p+1) (hB' z) =
      (W (foldParityProject31 B p z,foldParityProject31 A (p+1) 0)).1 at h
    rw [map_zero] at h
    exact h

#print axioms nativeFoldInverse_of_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
