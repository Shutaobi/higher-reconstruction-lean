import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeHomotopy21
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The same four-slot Cone(U) becomes isomorphic in qAc to the same
signed J'[1]. Its displayed maps are precisely qAc(P) and qAc(I).
There is no change to U, the supplied pushout, or the chosen j'. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointProjectedDoubleConeQAcIso21 :
    (qAc R).obj (literalJointProjectedDoubleCone21 s (Q:=Q) (T:=T) J' S' top g) ≅
      (qAc R).obj (nativeShift31 (object J') 1) := by
  let C : BoundedCoh R := literalJointProjectedDoubleCone21 s (Q:=Q) (T:=T) J' S' top g
  let L : BoundedCoh R := nativeShift31 (object J') 1
  let p : C ⟶ L := literalJointProjectedDoubleConeProject21 s (Q:=Q) (T:=T) J' S' top g
  let i : L ⟶ C := literalJointProjectedDoubleConeInclude21 s (Q:=Q) (T:=T) J' S' top g
  have hi : i ≫ p = 𝟙 L :=
    literalJointProjectedDoubleCone_include_project21 s (Q:=Q) (T:=T) J' S' top g
  have hp : BoundedCoh.NativeHomotopy.NativeHomotopic (A:=C) (B:=C) (𝟙 C) (p ≫ i) :=
    literalJointProjectedDoubleCone_contract21 s (Q:=Q) (T:=T) J' S' top g
  refine (show (qAc R).obj C ≅ (qAc R).obj L from {
    hom := (qAc R).map p
    inv := (qAc R).map i
    hom_inv_id := ?_
    inv_hom_id := ?_ })
  · calc
      _ = (qAc R).map (p ≫ i) := (Functor.map_comp (qAc R) p i).symm
      _ = (qAc R).map (𝟙 C) :=
        (BoundedCoh.NativeHomotopy.qAc_eq_of_nativeHomotopy (A:=C) (B:=C) hp).symm
      _ = _ := CategoryTheory.Functor.map_id (qAc R) C
  · calc
      _ = (qAc R).map (i ≫ p) := (Functor.map_comp (qAc R) i p).symm
      _ = (qAc R).map (𝟙 L) := congrArg (fun f : L ⟶ L => (qAc R).map f) hi
      _ = _ := CategoryTheory.Functor.map_id (qAc R) L

theorem literalJointProjectedDoubleConeQAcIso_hom21 :
    (literalJointProjectedDoubleConeQAcIso21 s (Q:=Q) (T:=T) J' S' top g).hom =
      (qAc R).map (literalJointProjectedDoubleConeProject21 s (Q:=Q) (T:=T) J' S' top g) :=
  rfl

theorem literalJointProjectedDoubleConeQAcIso_inv21 :
    (literalJointProjectedDoubleConeQAcIso21 s (Q:=Q) (T:=T) J' S' top g).inv =
      (qAc R).map (literalJointProjectedDoubleConeInclude21 s (Q:=Q) (T:=T) J' S' top g) :=
  rfl

#print axioms literalJointProjectedDoubleConeQAcIso21
#print axioms literalJointProjectedDoubleConeQAcIso_hom21
#print axioms literalJointProjectedDoubleConeQAcIso_inv21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
