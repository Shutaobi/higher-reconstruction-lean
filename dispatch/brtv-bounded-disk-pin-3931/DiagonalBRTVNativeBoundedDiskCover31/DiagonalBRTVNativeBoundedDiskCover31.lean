import HigherReconstruction.DiagonalBRTVNativeBoundedDisk31

/-! The actual augmentation from bounded disks onto the given
bounded coherent complex. Its two components are the chosen
term cover and the differential from the preceding term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {S : Type u} [CommRing S]

private theorem nativeDiskCochainD_cast31 (A : BoundedCoh S) {i j : ℤ} (h : i=j)
    (x : A.cochain.X i) :
    A.cochain.d j (castComponent A h x) =
      castComponent A (congrArg (fun t : ℤ => t+1) h) (A.cochain.d i x) := by
  cases h
  rfl

def nativeDiskPrev31 (A : BoundedCoh S) (i : ℤ) :
    A.cochain.X (i-1) →ₗ[S] A.cochain.X i :=
  (castComponent A (show (i-1)+1 = i by omega)).comp (A.cochain.d (i-1))

theorem nativeDiskPrev_d_cancel31 (A : BoundedCoh S) (i : ℤ) (x : A.cochain.X (i-1)) :
    A.cochain.d i (nativeDiskPrev31 A i x) = 0 := by
  change A.cochain.d i
    (castComponent A (show (i-1)+1 = i by omega) (A.cochain.d (i-1) x)) = 0
  rw [nativeDiskCochainD_cast31,A.cochain.dd,map_zero]

theorem nativeDiskPrev_next_cast31 (A : BoundedCoh S) (i : ℤ) (x : A.cochain.X i) :
    nativeDiskPrev31 A (i+1) (castComponent A (nativeDiskPrevNext31 i) x) =
      A.cochain.d i x := by
  change castComponent A (show ((i+1)-1)+1 = i+1 by omega)
    (A.cochain.d ((i+1)-1) (castComponent A (nativeDiskPrevNext31 i) x)) = A.cochain.d i x
  rw [nativeDiskCochainD_cast31]
  exact castComponent_trans A _ _ (A.cochain.d i x)

def nativeBoundedDiskProjection31 (A : BoundedCoh S) : nativeBoundedDisk31 A ⟶ A :=
  (show Chain (nativeBoundedDisk31 A).cochain A.cochain from {
    app i := ((nativeFreeSlotProj31 A i).comp (LinearMap.fst S _ _)) +
      ((nativeDiskPrev31 A i).comp (nativeFreeSlotProj31 A (i-1))).comp (LinearMap.snd S _ _)
    comm i z := by
      change A.cochain.d i
          (nativeFreeSlotProj31 A i z.1 + nativeDiskPrev31 A i (nativeFreeSlotProj31 A (i-1) z.2)) =
        nativeFreeSlotProj31 A (i+1) 0 + nativeDiskPrev31 A (i+1)
          (nativeFreeSlotProj31 A ((i+1)-1) (nativeFreeSlotCast31 A (nativeDiskPrevNext31 i) z.1))
      rw [map_add,nativeDiskPrev_d_cancel31,add_zero,map_zero,zero_add,
        nativeFreeSlotProj_cast31,nativeDiskPrev_next_cast31] })

theorem nativeBoundedDiskProjection_read31 (A : BoundedCoh S) (i : ℤ)
    (x : nativeFreeSlot31 A i) (y : nativeFreeSlot31 A (i-1)) :
    (nativeBoundedDiskProjection31 A).app i (x,y) =
      nativeFreeSlotProj31 A i x + nativeDiskPrev31 A i (nativeFreeSlotProj31 A (i-1) y) := rfl

theorem nativeBoundedDiskProjection_onto31 (A : BoundedCoh S) (i : ℤ) :
    Function.Surjective ((nativeBoundedDiskProjection31 A).app i) := by
  intro y
  obtain ⟨x,hx⟩ := nativeFreeSlotProj_onto31 A i y
  refine ⟨(x,0),?_⟩
  rw [nativeBoundedDiskProjection_read31,map_zero,map_zero,add_zero,hx]

#print axioms nativeDiskPrev_d_cancel31
#print axioms nativeDiskPrev_next_cast31
#print axioms nativeBoundedDiskProjection31
#print axioms nativeBoundedDiskProjection_onto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
