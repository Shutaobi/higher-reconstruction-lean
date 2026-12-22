import HigherReconstruction.DiagonalBRTVNativeHeadSectors31
import HigherReconstruction.DiagonalBRTVNativeHeadRegrade31

/-! The head-sector indexing changes are inverse on the entire native
block. This is not a quotient or a chosen quasi-inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

theorem nativeHeadSectorsIn_out31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A (n+1) B q : Type (u+1))) :
    nativeHeadSectorsIn31 k K A B n q (nativeHeadSectorsOut31 k K A B n q z) = z := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro j t
    change nativeHeadSectorsIn31 k K A B n q (nativeHeadSectorsOut31 k K A B n q
      (layerIn k K (A:=A) (B:=B) n q j t)) = layerIn k K (A:=A) (B:=B) n q j t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x w =>
        cases x with
        | up g =>
            rw [nativeHeadSectorsOut_pure31,nativeHeadSectorsIn_lof31,nativeHeadTotalIn_pure31,
              nativeHeadRegrade_trans31,nativeHeadRegrade_self31]
            rfl
  · intro x y hx hy
    simp only [map_add,hx,hy]

theorem nativeHeadSectorsOut_in31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : NativeHeadSectors31 k K A B n q) :
    nativeHeadSectorsOut31 k K A B n q (nativeHeadSectorsIn31 k K A B n q z) = z := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro X t
    change nativeHeadSectorsOut31 k K A B n q
      (nativeHeadSectorsIn31 k K A B n q (nativeHeadSectorsLof31 k K A B n q X t)) =
        nativeHeadSectorsLof31 k K A B n q X t
    rw [nativeHeadSectorsIn_lof31]
    induction t using DiagonalTensor.induction_space
        (nativeHeadSuspensionInternal31 k K X.val B) (nativeInternalBlockCochain31 k K A n X.val) with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | basic i x w =>
        obtain ⟨r,rfl⟩ : ∃ r : ℤ, i = nativeHeadSectorPlace31 q r :=
          ⟨i.q,(nativeHeadSectorPlace_eq31 i).symm⟩
        cases x with
        | up g =>
            rw [nativeHeadTotalIn_pure31,nativeHeadSectorsOut_pure31,
              nativeHeadRegrade_trans31,nativeHeadRegrade_self31]
            rfl
  · intro x y hx hy
    simp only [map_add,hx,hy]

#print axioms nativeHeadSectorsIn_out31
#print axioms nativeHeadSectorsOut_in31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
