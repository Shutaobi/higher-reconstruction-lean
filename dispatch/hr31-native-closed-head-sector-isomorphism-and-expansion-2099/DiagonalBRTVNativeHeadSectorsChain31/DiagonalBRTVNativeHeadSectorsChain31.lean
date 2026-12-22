import HigherReconstruction.DiagonalBRTVNativeHeadSectorsIso31
import HigherReconstruction.DiagonalBRTVNativeHeadTotalChain31

/-! The direct sum of the actual head-sector tensor differentials
is carried in both directions by the previously constructed literal
indexing bijections. Thus a native internal cycle is exactly a finitely
supported family of cycles of those unchanged tensor complexes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def nativeHeadSectorsD31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ) :
    NativeHeadSectors31 k K A B n q →ₗ[k] NativeHeadSectors31 k K A B n (q+1) := by
  classical
  exact DirectSum.toModule k {X : BoundedCoh R // K X} (NativeHeadSectors31 k K A B n (q+1))
    (fun X => (nativeHeadSectorsLof31 k K A B n (q+1) X).comp
      (DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
        (nativeInternalBlockCochain31 k K A n X.val) q))

theorem nativeHeadSectorsD_lof31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) (z : NativeHeadSector31 k K A B n X q) :
    nativeHeadSectorsD31 k K A B n q (nativeHeadSectorsLof31 k K A B n q X z) =
      nativeHeadSectorsLof31 k K A B n (q+1) X
        (DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
          (nativeInternalBlockCochain31 k K A n X.val) q z) := by
  rw [nativeHeadSectorsD31,nativeHeadSectorsLof31,DirectSum.toModule_lof]
  rfl

theorem nativeHeadSectorsIn_d31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : NativeHeadSectors31 k K A B n q) :
    internalN k K A (n+1) B q (nativeHeadSectorsIn31 k K A B n q z) =
      nativeHeadSectorsIn31 k K A B n (q+1) (nativeHeadSectorsD31 k K A B n q z) := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro X t
    change internalN k K A (n+1) B q
      (nativeHeadSectorsIn31 k K A B n q (nativeHeadSectorsLof31 k K A B n q X t)) =
      nativeHeadSectorsIn31 k K A B n (q+1)
        (nativeHeadSectorsD31 k K A B n q (nativeHeadSectorsLof31 k K A B n q X t))
    rw [nativeHeadSectorsIn_lof31,nativeHeadSectorsD_lof31,nativeHeadSectorsIn_lof31]
    exact nativeHeadTotalIn_d31 k K A B n X q t
  · intro x y hx hy
    simp only [map_add,hx,hy]

theorem nativeHeadSectorsOut_d31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A (n+1) B q : Type (u+1))) :
    nativeHeadSectorsD31 k K A B n q (nativeHeadSectorsOut31 k K A B n q z) =
      nativeHeadSectorsOut31 k K A B n (q+1) (internalN k K A (n+1) B q z) := by
  have h : nativeHeadSectorsIn31 k K A B n (q+1)
      (nativeHeadSectorsD31 k K A B n q (nativeHeadSectorsOut31 k K A B n q z)) =
      nativeHeadSectorsIn31 k K A B n (q+1)
        (nativeHeadSectorsOut31 k K A B n (q+1) (internalN k K A (n+1) B q z)) := by
    rw [← nativeHeadSectorsIn_d31,nativeHeadSectorsIn_out31,nativeHeadSectorsIn_out31]
  simpa only [nativeHeadSectorsOut_in31] using congrArg
    (nativeHeadSectorsOut31 k K A B n (q+1)) h

#print axioms nativeHeadSectorsD_lof31
#print axioms nativeHeadSectorsIn_d31
#print axioms nativeHeadSectorsOut_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
