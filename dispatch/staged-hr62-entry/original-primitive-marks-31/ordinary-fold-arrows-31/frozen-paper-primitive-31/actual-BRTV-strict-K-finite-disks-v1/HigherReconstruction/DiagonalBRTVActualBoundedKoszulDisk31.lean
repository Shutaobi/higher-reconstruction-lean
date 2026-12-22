import HigherReconstruction.DiagonalBRTVActualKFreeExtension31
import HigherReconstruction.DiagonalBRTVNativeBoundedDiskCover31

/-! A finite bounded free K(P,F)-disk cover of the original strict
bounded object. The native ordinary disk selects coherent lifts and
the actual free extension supplies all four K slots and a strict
augmentation onto each term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)
set_option maxRecDepth 4300

def actualBoundedKoszulDisk31 : KoszulBounded31 F :=
  literalKFreeCone31 F (nativeBoundedDisk31 A.base)

theorem actualBoundedKoszulDiskFree31 (i : ℤ) :
    Module.Free (P k I) ((actualBoundedKoszulDisk31 A).base.cochain.X i) := by
  let B := nativeBoundedDisk31 A.base
  letI : Module.Free (P k I) (B.cochain.X i) := nativeDiskTerm_free31 A.base i
  letI : Module.Free (P k I) (B.cochain.X (i+1)) := nativeDiskTerm_free31 A.base (i+1)
  change Module.Free (P k I) (B.cochain.X i × B.cochain.X (i+1))
  exact Module.Free.of_basis ((Module.Free.chooseBasis (P k I) (B.cochain.X i)).prod
    (Module.Free.chooseBasis (P k I) (B.cochain.X (i+1))))

theorem actualBoundedKoszulDiskProjective31 :
    NativeBoundedProjective31 (actualBoundedKoszulDisk31 A).base := by
  intro i
  letI : Module.Free (P k I) ((actualBoundedKoszulDisk31 A).base.cochain.X i) :=
    actualBoundedKoszulDiskFree31 A i
  infer_instance

def actualBoundedKoszulDiskProj31 : actualBoundedKoszulDisk31 A ⟶ A :=
  actualKFreeExtension31 (nativeBoundedDisk31 A.base) A (nativeBoundedDiskProjection31 A.base)

theorem actualBoundedKoszulDiskProj_onto31 (i : ℤ) :
    Function.Surjective ((actualBoundedKoszulDiskProj31 A).val.app i) :=
  actualKFreeExtension_onto31 (nativeBoundedDisk31 A.base) A
    (nativeBoundedDiskProjection31 A.base) (nativeBoundedDiskProjection_onto31 A.base) i

theorem actualBoundedKoszulDiskProj_four31 (i : ℤ)
    (a : nativeFreeSlot31 A.base i) (b : nativeFreeSlot31 A.base (i-1))
    (c : nativeFreeSlot31 A.base (i+1)) (e : nativeFreeSlot31 A.base ((i+1)-1)) :
    (actualBoundedKoszulDiskProj31 A).val.app i ((a,b),(c,e)) =
      (nativeFreeSlotProj31 A.base i a + nativeDiskPrev31 A.base i
        (nativeFreeSlotProj31 A.base (i-1) b)) +
      actualKoszulHPrev31 A i (nativeFreeSlotProj31 A.base (i+1) c +
        nativeDiskPrev31 A.base (i+1) (nativeFreeSlotProj31 A.base ((i+1)-1) e)) := rfl

#print axioms actualBoundedKoszulDisk31
#print axioms actualBoundedKoszulDiskFree31
#print axioms actualBoundedKoszulDiskProjective31
#print axioms actualBoundedKoszulDiskProj_onto31
#print axioms actualBoundedKoszulDiskProj_four31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
