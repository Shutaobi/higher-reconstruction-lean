import HigherReconstruction.DiagonalBRTVNativeHeadTotalIn31

/-! Changes indexing only: the native (X, tail degree) summands become
the direct sum over X of the anti-diagonal head and tail tensor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

abbrev NativeHeadSector31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X}) (q : ℤ) :=
  DiagonalTensor.space (nativeHeadSuspensionInternal31 k K X.val B)
    (nativeInternalBlockCochain31 k K A n X.val) q

abbrev NativeHeadSectors31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ) :=
  ⨁ X : {X : BoundedCoh R // K X}, NativeHeadSector31 k K A B n X q

def nativeHeadSectorsLof31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) :
    NativeHeadSector31 k K A B n X q →ₗ[k] NativeHeadSectors31 k K A B n q := by
  classical
  exact DirectSum.lof k {X : BoundedCoh R // K X}
    (fun Y => NativeHeadSector31 k K A B n Y q) X

def nativeHeadSectorsIn31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ) :
    NativeHeadSectors31 k K A B n q →ₗ[k] (block k K A (n+1) B q : Type (u+1)) := by
  classical
  exact DirectSum.toModule k {X : BoundedCoh R // K X} (block k K A (n+1) B q : Type (u+1))
    (fun X => nativeHeadTotalIn31 k K A B n X q)

theorem nativeHeadSectorsIn_lof31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) (z : NativeHeadSector31 k K A B n X q) :
    nativeHeadSectorsIn31 k K A B n q (nativeHeadSectorsLof31 k K A B n q X z) =
      nativeHeadTotalIn31 k K A B n X q z := by
  rw [nativeHeadSectorsIn31,nativeHeadSectorsLof31,DirectSum.toModule_lof]

def nativeHeadSectorPlace31 (q r : ℤ) : DiagonalTensor.Place q :=
  ⟨q-r,r,by omega⟩

theorem nativeHeadSectorPlace_eq31 {q : ℤ} (i : DiagonalTensor.Place q) :
    nativeHeadSectorPlace31 q i.q = i := by
  rcases i with ⟨p,r,h⟩
  have hp : p=q-r := by omega
  subst p
  rfl

theorem nativeHeadSectorDegreeBack31 (q r : ℤ) :
    q+1-r = (nativeHeadSectorPlace31 q r).p+1 := by
  change q+1-r=(q-r)+1
  omega

private def nativeHeadSectorsOutCell31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (i : OneIdx K) :
    ((block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
      (block k K A n i.1.val i.2 : Type (u+1))) →ₗ[k] NativeHeadSectors31 k K A B n q := by
  classical
  let C := nativeHeadSuspensionInternal31 k K i.1.val B
  let D := nativeInternalBlockCochain31 k K A n i.1.val
  exact (nativeHeadSectorsLof31 k K A B n q i.1).comp
    ((DirectSum.lof k (DiagonalTensor.Place q) (DiagonalTensor.cells C D q)
        (nativeHeadSectorPlace31 q i.2)).comp
      (TensorProduct.map (nativeHeadBlockShift31 k K (X:=i.1.val) (B:=B)
        (nativeHeadSectorDegreeBack31 q i.2)) LinearMap.id))

def nativeHeadSectorsOut31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ) :
    (block k K A (n+1) B q : Type (u+1)) →ₗ[k] NativeHeadSectors31 k K A B n q := by
  classical
  exact DirectSum.toModule k (OneIdx K) (NativeHeadSectors31 k K A B n q)
    (fun i => nativeHeadSectorsOutCell31 k K A B n q i)

theorem nativeHeadSectorsOut_pure31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (w : (block k K A n i.1.val i.2 : Type (u+1))) :
    nativeHeadSectorsOut31 k K A B n q
      (layerIn k K (A:=A) (B:=B) n q i (ULift.up g ⊗ₜ[k] w)) =
      nativeHeadSectorsLof31 k K A B n q i.1
        (DiagonalTensor.pure (nativeHeadSuspensionInternal31 k K i.1.val B)
          (nativeInternalBlockCochain31 k K A n i.1.val) (nativeHeadSectorPlace31 q i.2)
          (ULift.up (regrade (nativeHeadSectorDegreeBack31 q i.2) g)) w) := by
  classical
  calc
    _ = nativeHeadSectorsOutCell31 k K A B n q i (ULift.up g ⊗ₜ[k] w) :=
      DirectSum.toModule_lof (R:=k)
        (M:=fun j : OneIdx K => (block k K j.1.val 0 B (q+1-j.2) : Type (u+1)) ⊗[k]
          (block k K A n j.1.val j.2 : Type (u+1)))
        (φ:=nativeHeadSectorsOutCell31 k K A B n q) i (ULift.up g ⊗ₜ[k] w)
    _ = _ := by
      simp only [nativeHeadSectorsOutCell31,LinearMap.comp_apply,TensorProduct.map_tmul]
      let j := nativeHeadSectorPlace31 q i.2
      exact congrArg
        (fun x : (block k K i.1.val 0 B (j.p+1) : Type (u+1)) =>
          nativeHeadSectorsLof31 k K A B n q i.1
            (DiagonalTensor.pure (nativeHeadSuspensionInternal31 k K i.1.val B)
              (nativeInternalBlockCochain31 k K A n i.1.val) j x w))
        (nativeHeadBlockShift_up31 k K (nativeHeadSectorDegreeBack31 q i.2) g)

#print axioms nativeHeadSectorsIn_lof31
#print axioms nativeHeadSectorPlace_eq31
#print axioms nativeHeadSectorsOut_pure31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
