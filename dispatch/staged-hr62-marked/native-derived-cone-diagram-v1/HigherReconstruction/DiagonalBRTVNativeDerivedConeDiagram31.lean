import HigherReconstruction.DiagonalBRTVNativeShiftFirstDerived31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The literal native cone diagram and its three consecutive
zero composites in FirstDerived. This supplies the actual arrow
sequence; it does not assert that an independent target Dist
field agrees with these diagrams. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

def zeroChainMap31 (A B : BoundedCoh R) : A ⟶ B :=
  (show Chain A.cochain B.cochain from {
    app := fun _ => 0
    comm := by intros; simp })

variable {A B : BoundedCoh R} (f : A ⟶ B)

def chainConeIn31 : B ⟶ chainCone31 f :=
  chainFromCycle
    (NativeCone31.targetIn (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property)
    (NativeCone31.targetIn_closed (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property)

def chainConeOut31 : chainCone31 f ⟶ shiftOne31 A :=
  (show Chain (chainCone31 f).cochain (shiftOne31 A).cochain from {
    app := fun _ => LinearMap.snd R _ _
    comm := fun _ _ => rfl })

theorem qAc_cone_first_second31 :
    (qAc R).map f ≫ (qAc R).map (chainConeIn31 f) =
      (qAc R).map (zeroChainMap31 A (chainCone31 f)) := by
  rw [← Functor.map_comp]
  apply NativeHomotopy.qAc_eq_of_nativeHomotopy
  refine ⟨fun i => (0 : A.cochain.X (i+1) →ₗ[R] B.cochain.X i).prod LinearMap.id, ?_⟩
  intro i x
  let F : Chain A.cochain B.cochain := f
  apply Prod.ext
  · change F.app (i+1) x - 0 = (B.cochain.d i 0 + F.app (i+1) x) + 0
    rw [map_zero, zero_add, add_zero, sub_zero]
  · change (0 : A.cochain.X (i+1+1)) - 0 =
      -(A.cochain.d (i+1) x) + A.cochain.d (i+1) x
    rw [sub_zero, neg_add_cancel]

theorem qAc_cone_second_third31 :
    (qAc R).map (chainConeIn31 f) ≫ (qAc R).map (chainConeOut31 f) =
      (qAc R).map (zeroChainMap31 B (shiftOne31 A)) := by
  rw [← Functor.map_comp]
  rfl

theorem qAc_cone_third_shift_first31 :
    (qAc R).map (chainConeOut31 f) ≫ (shiftFirstDerived31 R).map ((qAc R).map f) =
      (qAc R).map (zeroChainMap31 (chainCone31 f) (shiftOne31 B)) := by
  rw [shiftFirstDerived_map31, ← Functor.map_comp]
  apply NativeHomotopy.qAc_eq_of_nativeHomotopy
  refine ⟨fun _ => LinearMap.fst R _ _, ?_⟩
  intro i x
  let F : Chain A.cochain B.cochain := f
  change F.app (i+1+1) x.2 - 0 =
    -(B.cochain.d (i+1) x.1) + (B.cochain.d (i+1) x.1 + F.app (i+1+1) x.2)
  rw [sub_zero, ← add_assoc, neg_add_cancel, zero_add]

#print axioms chainConeIn31
#print axioms chainConeOut31
#print axioms qAc_cone_first_second31
#print axioms qAc_cone_second_third31
#print axioms qAc_cone_third_shift_first31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
