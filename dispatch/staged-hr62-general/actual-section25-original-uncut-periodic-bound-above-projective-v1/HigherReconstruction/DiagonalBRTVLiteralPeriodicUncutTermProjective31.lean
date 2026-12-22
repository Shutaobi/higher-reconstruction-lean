import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugQuasi31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatBrutalProjective31

/-! The actual infinite source used by the original Coker augmentation is
bounded above and termwise projective as a raw integer cochain. Its
negative terms are not truncated, and the Coker cap is not claimed to
be projective. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncut_boundedAboveProjective31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) :
    let C := actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial)
    (∀ i : ℤ, 0 < i → Subsingleton (C.X i)) ∧
      ∀ i : ℤ, Module.Projective R (C.X i) := by
  intro C
  let T := actualLiteralFreeSourceRows31 s Q a initial
  have hT (j : ℕ) : Module.Projective R (T.term j).M :=
    actualLiteralFreeSliceAt_projective31 s Q initial j
  have hzero : Module.Projective R (actualNativeNegativeNatZero31 R).M :=
    actualNativeNegativeNatBrutal_termProjective31 T 0 hT (Int.ofNat 1)
  constructor
  · intro i hi
    cases i with
    | ofNat j =>
      cases j with
      | zero => exact False.elim ((lt_irrefl (0 : ℤ)) hi)
      | succ j =>
          change Subsingleton (Fin 0 → R)
          exact ⟨fun x y => funext fun t => Fin.elim0 t⟩
    | negSucc j => exact False.elim (by omega)
  · intro i
    cases i with
    | ofNat j =>
      cases j with
      | zero => exact hT 0
      | succ j => exact hzero
    | negSucc j => exact hT (j + 1)

#print axioms actualLiteralFreeSourceUncut_boundedAboveProjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
