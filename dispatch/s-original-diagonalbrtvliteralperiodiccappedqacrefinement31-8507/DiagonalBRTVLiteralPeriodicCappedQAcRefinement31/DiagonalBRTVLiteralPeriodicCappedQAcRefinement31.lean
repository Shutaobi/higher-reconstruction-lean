import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedRoof31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! Original finite Coker caps compare over the same stalk. A
sufficiently deeper cap has a comparison already before localization;
its first-quotient image is the unique map over that stalk. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk.StalkBounded

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

theorem actualLiteralFreeSourceCappedQAcRefinement31 (m n : ℕ) (h : m + 2 ≤ n) :
    let C := actualLiteralFreeSourceCapped31 s Q a initial
    let N := actualLiteralConnectingCokerAt31 s Q initial 0
    let b (i : ℕ) : C i ⟶ object N := actualLiteralFreeSourceCappedAug31 s Q a initial i
    ∃ f : C n ⟶ C m, (quasiIso R) f ∧
      f ≫ b m = b n ∧ IsIso ((qAc R).map f) ∧
      (qAc R).map f ≫ (qAc R).map (b m) = (qAc R).map (b n) ∧
      ∀ c : (qAc R).obj (C n) ⟶ (qAc R).obj (C m),
        c ≫ (qAc R).map (b m) = (qAc R).map (b n) → c = (qAc R).map f := by
  let C := actualLiteralFreeSourceCapped31 s Q a initial
  let N := actualLiteralConnectingCokerAt31 s Q initial 0
  let b (i : ℕ) : C i ⟶ object N := actualLiteralFreeSourceCappedAug31 s Q a initial i
  have hm : (quasiIso R) (b m) := actualLiteralFreeSourceCappedAug_quasi31 s Q a initial m
  have hn : -(n : ℤ) < (C m).lower := by
    change -(n : ℤ) < -((m : ℤ) + 1)
    omega
  obtain ⟨f,hf,hcomm⟩ := actualLiteralFreeSourceCappedRoof31 s Q a initial n
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hn (b m) hm
  have hEq : f ≫ b m = b n := hcomm
  have hq : (qAc R).map f ≫ (qAc R).map (b m) = (qAc R).map (b n) :=
    ((qAc R).map_comp f (b m)).symm.trans
      (congrArg (fun y : C n ⟶ object N => (qAc R).map y) hEq)
  letI : IsIso ((qAc R).map (b m)) := qAc_inverts (b m) hm
  refine ⟨f, hf, hEq, qAc_inverts f hf, hq, ?_⟩
  intro c hc
  exact (cancel_mono ((qAc R).map (b m))).mp (hc.trans hq.symm)

#print axioms actualLiteralFreeSourceCappedQAcRefinement31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
