import HigherReconstruction.DiagonalBRTVNativeBoundedDiskCover31
import HigherReconstruction.DiagonalBRTVNativeTermwiseSES31
import HigherReconstruction.FCBound

/-! The actual termwise kernel of the bounded disk cover. Its terms are
finite by Noetherianity, and each reduces exactly the original free
syzygy bound by one through the true cover. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cochain)
open FiniteQuotient.Recognition.Periodic (Bound bound_step cover)
universe u
variable {S : Type u} [CommRing S] (A : BoundedCoh S)

def nativeDiskKernelCochain31 : Cochain.{u,u} S where
  X i := LinearMap.ker ((nativeBoundedDiskProjection31 A).app i)
  d i := (((nativeBoundedDisk31 A).cochain.d i).comp
      (LinearMap.ker ((nativeBoundedDiskProjection31 A).app i)).subtype).codRestrict
    (LinearMap.ker ((nativeBoundedDiskProjection31 A).app (i+1))) (fun x => by
      change (nativeBoundedDiskProjection31 A).app (i+1) ((nativeBoundedDisk31 A).cochain.d i x.val) = 0
      rw [← (nativeBoundedDiskProjection31 A).comm,x.property,map_zero])
  dd i x := Subtype.ext ((nativeBoundedDisk31 A).cochain.dd i x.val)

variable [IsNoetherianRing S]

def nativeBoundedDiskKernel31 : BoundedCoh S where
  cochain := nativeDiskKernelCochain31 A
  finiteTerm i := by
    letI : Module.Finite S ((nativeBoundedDisk31 A).cochain.X i) :=
      (nativeBoundedDisk31 A).finiteTerm i
    change Module.Finite S (LinearMap.ker ((nativeBoundedDiskProjection31 A).app i))
    infer_instance
  lower := (nativeBoundedDisk31 A).lower
  upper := (nativeBoundedDisk31 A).upper
  outside i h := by
    letI : Subsingleton ((nativeBoundedDisk31 A).cochain.X i) :=
      (nativeBoundedDisk31 A).outside i h
    change Subsingleton (LinearMap.ker ((nativeBoundedDiskProjection31 A).app i))
    infer_instance

def nativeBoundedDiskKernelIn31 : nativeBoundedDiskKernel31 A ⟶ nativeBoundedDisk31 A :=
  (show Chain (nativeBoundedDiskKernel31 A).cochain (nativeBoundedDisk31 A).cochain from {
    app i := (LinearMap.ker ((nativeBoundedDiskProjection31 A).app i)).subtype
    comm _ _ := rfl })

theorem nativeBoundedDiskTermwiseSES31 :
    NativeTermwiseSES31 (nativeBoundedDiskKernelIn31 A) (nativeBoundedDiskProjection31 A) where
  kill _ x := x.property
  inject _ := Subtype.val_injective
  onto := nativeBoundedDiskProjection_onto31 A
  kernel _ x h := ⟨⟨x,h⟩,rfl⟩

theorem nativeBoundedDiskKernel_bound31 {n : ℕ}
    (h : ∀ i : ℤ, Bound S (n+1) (A.cochain.X i)) (i : ℤ) :
    Bound S n ((nativeBoundedDiskKernel31 A).cochain.X i) := by
  letI : Module.Finite S ((nativeBoundedDisk31 A).cochain.X i) := (nativeBoundedDisk31 A).finiteTerm i
  letI : Module.Free S ((nativeBoundedDisk31 A).cochain.X i) := nativeDiskTerm_free31 A i
  let p := (nativeBoundedDiskProjection31 A).app i
  letI : Module.Finite S (LinearMap.ker p) := by
    change Module.Finite S (LinearMap.ker ((nativeBoundedDiskProjection31 A).app i))
    infer_instance
  change Bound S n (LinearMap.ker p)
  exact bound_step (N:=LinearMap.ker p) (h i) (cover p (nativeBoundedDiskProjection_onto31 A i))

#print axioms nativeDiskKernelCochain31
#print axioms nativeBoundedDiskKernel31
#print axioms nativeBoundedDiskTermwiseSES31
#print axioms nativeBoundedDiskKernel_bound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
