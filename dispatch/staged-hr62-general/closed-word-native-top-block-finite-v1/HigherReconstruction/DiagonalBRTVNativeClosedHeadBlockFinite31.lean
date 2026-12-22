import HigherReconstruction.DiagonalBRTVNativeHeadSectorsFinite31
import HigherReconstruction.DiagonalBRTVClosedTensorFiniteSpan31

/-! Every internally closed native positive word block is a finite sum
of terms with a closed actual homogeneous perfect head and a closed
actual tail, plus a boundary in the *same* native block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

abbrev NativeClosedHeadTerm31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ) :=
  Σ X : {X : BoundedCoh R // K X},
    DiagonalTensor.ClosedTensorPair31 (nativeHeadSuspensionInternal31 k K X.val B)
      (nativeInternalBlockCochain31 k K A n X.val) q

def nativeClosedHeadBlockTerm31 (A B : BoundedCoh R) (n : ℕ) {q : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n q) : (block k K A (n+1) B q : Type (u+1)) :=
  nativeHeadTotalIn31 k K A B n j.1 q
    (DiagonalTensor.closedTensorTerm31 (nativeHeadSuspensionInternal31 k K j.1.val B)
      (nativeInternalBlockCochain31 k K A n j.1.val) j.2)

theorem nativeClosedHeadBlockTerm_closed31 (A B : BoundedCoh R) (n : ℕ) {q : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n q) :
    internalN k K A (n+1) B q (nativeClosedHeadBlockTerm31 k K A B n j) = 0 := by
  rw [nativeClosedHeadBlockTerm31,nativeHeadTotalIn_d31,DiagonalTensor.closedTensorTerm_closed31,map_zero]

theorem nativeClosedHeadBlock_in_span31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A (n+1) B (q+1) : Type (u+1)))
    (hz : internalN k K A (n+1) B (q+1) z = 0) :
    z ∈ Submodule.span k (Set.range (nativeClosedHeadBlockTerm31 k K A B n (q:=q+1))) ⊔
      LinearMap.range (internalN k K A (n+1) B q) := by
  classical
  let z' := nativeHeadSectorsOut31 k K A B n (q+1) z
  let G := Submodule.span k (Set.range (nativeClosedHeadBlockTerm31 k K A B n (q:=q+1)))
  let H := LinearMap.range (internalN k K A (n+1) B q)
  have hZ : nativeHeadSectorsD31 k K A B n (q+1) z' = 0 := by
    change nativeHeadSectorsD31 k K A B n (q+1)
      (nativeHeadSectorsOut31 k K A B n (q+1) z) = 0
    rw [nativeHeadSectorsOut_d31,hz,map_zero]
  obtain ⟨s,_,hsum⟩ := nativeHeadSectors_finiteExpansion31 k K A B n (q+1) z'
  have he : (∑ X ∈ s, nativeHeadTotalIn31 k K A B n X (q+1)
      (nativeHeadSectorAt31 k K A B n (q+1) X z')) = z := by
    have hg := congrArg (nativeHeadSectorsIn31 k K A B n (q+1)) hsum
    rw [map_sum] at hg
    simpa only [nativeHeadSectorsIn_lof31,z',nativeHeadSectorsIn_out31] using hg
  change z ∈ G ⊔ H
  rw [← he]
  apply Submodule.sum_mem
  intro X _
  let x := nativeHeadSectorAt31 k K A B n (q+1) X z'
  let f := nativeHeadTotalIn31 k K A B n X (q+1)
  have hx : DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
      (nativeInternalBlockCochain31 k K A n X.val) (q+1) x = 0 :=
    (nativeHeadSectorAt_d31 k K A B n (q+1) X z').symm.trans (by rw [hZ,map_zero])
  obtain ⟨t,a,w,hw⟩ := DiagonalTensor.closedTensorFiniteSpan31
    (nativeHeadSuspensionInternal31 k K X.val B) (nativeInternalBlockCochain31 k K A n X.val) q x hx
  change f x ∈ G ⊔ H
  rw [← hw,map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem G _ (Submodule.subset_span ⟨⟨X,i⟩,rfl⟩)
  · exact ⟨nativeHeadTotalIn31 k K A B n X q w,nativeHeadTotalIn_d31 k K A B n X q w⟩

theorem nativeClosedHeadBlock_finite31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A (n+1) B (q+1) : Type (u+1)))
    (hz : internalN k K A (n+1) B (q+1) z = 0) :
    ∃ (s : Finset (NativeClosedHeadTerm31 k K A B n (q+1)))
      (a : NativeClosedHeadTerm31 k K A B n (q+1) → k)
      (w : (block k K A (n+1) B q : Type (u+1))),
      (∑ j ∈ s, a j • nativeClosedHeadBlockTerm31 k K A B n j) +
        internalN k K A (n+1) B q w = z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (nativeClosedHeadBlock_in_span31 k K A B n q z hz)
  obtain ⟨u,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u.support,u,v,rfl⟩

#print axioms nativeClosedHeadBlockTerm_closed31
#print axioms nativeClosedHeadBlock_in_span31
#print axioms nativeClosedHeadBlock_finite31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
