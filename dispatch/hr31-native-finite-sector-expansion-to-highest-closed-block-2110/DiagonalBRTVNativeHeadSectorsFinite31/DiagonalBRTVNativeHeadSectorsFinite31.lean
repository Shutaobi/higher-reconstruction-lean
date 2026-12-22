import HigherReconstruction.DiagonalBRTVNativeHeadSectorsChain31

/-! Componentwise identities and finite support for the literal sum
over perfect objects, proved on its direct injections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

private def nativeHeadSectorAtCell31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X Y : {X : BoundedCoh R // K X}) :
    NativeHeadSector31 k K A B n Y q →ₗ[k] NativeHeadSector31 k K A B n X q := by
  classical
  by_cases h : Y=X
  · subst Y
    exact LinearMap.id
  · exact 0

def nativeHeadSectorAt31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) :
    NativeHeadSectors31 k K A B n q →ₗ[k] NativeHeadSector31 k K A B n X q := by
  classical
  exact DirectSum.toModule k {X : BoundedCoh R // K X} (NativeHeadSector31 k K A B n X q)
    (nativeHeadSectorAtCell31 k K A B n q X)

theorem nativeHeadSectorAt_same31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) (z : NativeHeadSector31 k K A B n X q) :
    nativeHeadSectorAt31 k K A B n q X (nativeHeadSectorsLof31 k K A B n q X z) = z := by
  rw [nativeHeadSectorAt31,nativeHeadSectorsLof31,DirectSum.toModule_lof]
  simp [nativeHeadSectorAtCell31]

theorem nativeHeadSectorAt_ne31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X Y : {X : BoundedCoh R // K X}) (h : Y≠X) (z : NativeHeadSector31 k K A B n Y q) :
    nativeHeadSectorAt31 k K A B n q X (nativeHeadSectorsLof31 k K A B n q Y z) = 0 := by
  rw [nativeHeadSectorAt31,nativeHeadSectorsLof31,DirectSum.toModule_lof]
  simp [nativeHeadSectorAtCell31,h]

theorem nativeHeadSectorAt_d31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (X : {X : BoundedCoh R // K X}) (z : NativeHeadSectors31 k K A B n q) :
    nativeHeadSectorAt31 k K A B n (q+1) X (nativeHeadSectorsD31 k K A B n q z) =
      DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
        (nativeInternalBlockCochain31 k K A n X.val) q (nativeHeadSectorAt31 k K A B n q X z) := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro Y y
    change nativeHeadSectorAt31 k K A B n (q+1) X
      (nativeHeadSectorsD31 k K A B n q (nativeHeadSectorsLof31 k K A B n q Y y)) =
      DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
        (nativeInternalBlockCochain31 k K A n X.val) q
        (nativeHeadSectorAt31 k K A B n q X (nativeHeadSectorsLof31 k K A B n q Y y))
    rw [nativeHeadSectorsD_lof31]
    by_cases h : Y=X
    · subst Y
      rw [nativeHeadSectorAt_same31,nativeHeadSectorAt_same31]
    · rw [nativeHeadSectorAt_ne31 k K A B n (q+1) X Y h,
        nativeHeadSectorAt_ne31 k K A B n q X Y h,map_zero]
  · intro x y hx hy
    simp only [map_add,hx,hy]

theorem nativeHeadSectors_finiteExpansion31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : NativeHeadSectors31 k K A B n q) :
    ∃ s : Finset {X : BoundedCoh R // K X},
      (∀ X, X ∉ s → nativeHeadSectorAt31 k K A B n q X z = 0) ∧
      (∑ X ∈ s, nativeHeadSectorsLof31 k K A B n q X
        (nativeHeadSectorAt31 k K A B n q X z)) = z := by
  classical
  refine DirectSum.induction_on z ?_ ?_ ?_
  · refine ⟨∅, ?_, ?_⟩
    · intro X _
      rw [map_zero]
    · exact Finset.sum_empty
  · intro X zX
    change ∃ s : Finset {Y : BoundedCoh R // K Y}, (∀ Y, Y ∉ s → nativeHeadSectorAt31 k K A B n q Y
      (nativeHeadSectorsLof31 k K A B n q X zX) = 0) ∧
      (∑ Y ∈ s, nativeHeadSectorsLof31 k K A B n q Y
        (nativeHeadSectorAt31 k K A B n q Y (nativeHeadSectorsLof31 k K A B n q X zX))) =
      nativeHeadSectorsLof31 k K A B n q X zX
    refine ⟨{X}, ?_, ?_⟩
    · intro Y hY
      have h : X≠Y := fun e => hY (Finset.mem_singleton.2 e.symm)
      exact nativeHeadSectorAt_ne31 k K A B n q Y X h zX
    · rw [Finset.sum_singleton,nativeHeadSectorAt_same31]
  · intro x y hx hy
    obtain ⟨s,hs,hx⟩ := hx
    obtain ⟨t,ht,hy⟩ := hy
    refine ⟨s∪t, ?_, ?_⟩
    · intro X h
      rw [map_add,hs X (fun e => h (Finset.mem_union_left _ e)),
        ht X (fun e => h (Finset.mem_union_right _ e)),zero_add]
    · let lx := fun X => nativeHeadSectorsLof31 k K A B n q X
        (nativeHeadSectorAt31 k K A B n q X x)
      let ly := fun X => nativeHeadSectorsLof31 k K A B n q X
        (nativeHeadSectorAt31 k K A B n q X y)
      have hxl : (∑ X ∈ s, lx X) = ∑ X ∈ s∪t, lx X :=
        Finset.sum_subset Finset.subset_union_left (fun X _ h => by
          change nativeHeadSectorsLof31 k K A B n q X (nativeHeadSectorAt31 k K A B n q X x) = 0
          rw [hs X h,map_zero])
      have hyl : (∑ X ∈ t, ly X) = ∑ X ∈ s∪t, ly X :=
        Finset.sum_subset Finset.subset_union_right (fun X _ h => by
          change nativeHeadSectorsLof31 k K A B n q X (nativeHeadSectorAt31 k K A B n q X y) = 0
          rw [ht X h,map_zero])
      simp only [map_add,Finset.sum_add_distrib]
      change (∑ X ∈ s∪t, lx X) + (∑ X ∈ s∪t, ly X) = x+y
      rw [← hxl,← hyl]
      exact congrArg₂ (·+·) hx hy

#print axioms nativeHeadSectorAt_same31
#print axioms nativeHeadSectorAt_ne31
#print axioms nativeHeadSectorAt_d31
#print axioms nativeHeadSectors_finiteExpansion31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
