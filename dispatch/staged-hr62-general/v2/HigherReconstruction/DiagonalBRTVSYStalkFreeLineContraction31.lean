import HigherReconstruction.DiagonalBRTVSYStalkGenericLimitHZero

/-!
The literal degree-minus-one representative for the free rank one stalk
in the actual three-term singular Yoneda limit. It is specified at stage
one, not chosen from vanishing of a cohomology class. This is only one
object, not a dg table of all bounded complexes.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineContraction31
open scoped TensorProduct BigOperators
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- The ordinary coherent rank-one module, in the existing degree-zero stalk model. -/
def freeLine (R : Type u) [CommRing R] : Coh R where
  M := R

local notation "L" => freeLine R

private def carrierRead : stage k L 0 →ₗ[k] R where
  toFun := fun x => x
  map_add' _ _ := rfl
  map_smul' a x := by
    change algebraMap k R a * (show R from x) = a • (show R from x)
    exact (Algebra.smul_def a _).symm

/-- x ↦ -[x] ⊗ 1 on the actual stage-zero carrier. -/
def epsAtOne : GenericDiagram.MinusRows k L L 1 :=
  -(((TensorProduct.mk k (Reduced k R) (stage k L 0)).flip (show stage k L 0 from (1:R))).comp
    (((LinearMap.range (Algebra.linearMap k R)).mkQ).comp (carrierRead k R)))

theorem epsAtOne_apply (x : stage k L 0) :
    epsAtOne k R x = -(letter k (show R from x) ⊗ₜ[k] (show stage k L 0 from (1:R))) := rfl

private theorem incomingOne_read {M N : Coh R}
    (g : GenericDiagram.MinusRows k M N 1) (w : Fin 1 → R) (x : stage k M 0) :
    GenericDiagram.incoming k M N 1 g (GenericRaw.pack k M 1 w x) =
      StalkStages.acts k N 1 (w 0) (g x) - g (action k M (w 0) x) := by
  have hraw : GenericRaw.raw k 0 1 g w x =
      -(StalkStages.acts k N 1 (w 0) (g x)) + g (action k M (w 0) x) := by
    change -(StalkStages.acts k N 1 (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
      (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
      GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
    simp only [GenericRaw.pack, GenericRaw.actedWord, LinearMap.id_apply, Fin.sum_univ_zero,
      add_zero, GenericRaw.eps_zero, one_smul]
  change (-(GenericTensorDescend.coface k R M (N:=N) 0 1)) g (GenericRaw.pack k M 1 w x) = _
  rw [LinearMap.neg_apply, LinearMap.neg_apply, GenericTensorDescend.coface_pure, hraw]
  abel

theorem epsAtOne_incoming :
    GenericDiagram.incoming k L L 1 (epsAtOne k R) = (LinearMap.id : Row k L L 1) := by
  apply GenericTensorDescend.ext_packed k R L (stage k L 1) 1
  intro w x
  rw [incomingOne_read k R, LinearMap.id_apply, GenericRaw.pack_succ]
  let a := w 0
  have hax : (show R from action k L a x) = a * (show R from x) := rfl
  have hActOne : StalkStages.acts k L 0 (show R from x) (show stage k L 0 from (1:R)) = x := by
    change (show R from x) * 1 = (show R from x)
    exact mul_one _
  change StalkStages.acts k L 1 a (epsAtOne k R x) - epsAtOne k R (action k L a x) =
    letter k a ⊗ₜ[k] x
  rw [epsAtOne_apply k R x, epsAtOne_apply k R (action k L a x), hax,
    map_neg (StalkStages.acts k L 1 a),
    StalkStages.acts_step k L 0 a (show R from x) (show stage k L 0 from (1:R)), hActOne]
  first
  | rw [neg_sub, sub_neg_eq_add, sub_add_cancel]
  | abel
    exact add_sub_cancel_left _ _

private theorem ordinaryId_stageOne :
    GenericLimit.jZero k L L 1 (LinearMap.id : Row k L L 1) =
      GenericLimit.jZero k L L 0 (atZero k (M:=L) (N:=L) (LinearMap.id : R →ₗ[R] R)) := by
  let x := atZero k (M:=L) (N:=L) (LinearMap.id : R →ₗ[R] R)
  have hstep : GenericDiagram.rise k (GenericDiagram.shiftZero k L L) 0 1
      (Nat.le.step (Nat.le_refl 0)) x = GenericDiagram.shiftZero k L L 0 x := by
    rw [GenericDiagram.rise_apply, GenericDiagram.along_succ, GenericDiagram.along_self]
    exact Nat.le_refl 0
  have hId : GenericDiagram.shiftZero k L L 0 x = (LinearMap.id : Row k L L 1) :=
    atStage_id k (M:=L) 1
  have hcol := Module.DirectLimit.of_f (f := GenericDiagram.rise k (GenericDiagram.shiftZero k L L))
    (hij := Nat.le.step (Nat.le_refl 0)) (x := x)
  change GenericLimit.jZero k L L 1
      (GenericDiagram.rise k (GenericDiagram.shiftZero k L L) 0 1 (Nat.le.step (Nat.le_refl 0)) x) =
    GenericLimit.jZero k L L 0 x at hcol
  rw [hstep, hId] at hcol
  exact hcol

def epsInLimit : GenericLimit.MinusLimit k L L :=
  GenericLimit.jMinus k L L 1 (epsAtOne k R)

theorem epsInLimit_d :
    (GenericLimitHZero.cochainWindow k L L).d (-1) (epsInLimit k R) =
      GenericLimit.jZero k L L 0 (atZero k (M:=L) (N:=L) (LinearMap.id : R →ₗ[R] R)) := by
  change GenericLimit.dIn k L L (GenericLimit.jMinus k L L 1 (epsAtOne k R)) = _
  rw [GenericLimit.dIn_apply_of, epsAtOne_incoming]
  exact ordinaryId_stageOne k R

#print axioms epsAtOne_apply
#print axioms epsAtOne_incoming
#print axioms epsInLimit_d
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineContraction31
end
