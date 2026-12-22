import HigherReconstruction.DiagonalBRTVLiteralPeriodicReducedRealD31
import HigherReconstruction.DiagonalBRTVFoldReducedDualPeriodicExact31

/-! Transfer the physically checked reduced Fold dual identity to
the original two literal coherent middles, along the prescribed
realization squares and not along an arbitrary parity isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralPeriodicEvenDualExact31 (hF : F ≠ 0)
    (φ : (s.actualLiteralEvenFreeCoh31 Q).M →ₗ[R] R)
    (hφ : ∀ y, φ (actualLiteralPeriodicReducedDOne31 s Q y) = 0) :
    ∃ ψ : (s.literalShiftFreeCoh31 Q).M →ₗ[R] R,
      ∀ x, ψ (actualLiteralPeriodicReducedDZero31 s Q x) = φ x := by
  let E := actualLiteralPeriodicEvenRealIso31 s Q
  let O := actualLiteralPeriodicOddRealIso31 s Q
  let φ' := φ.comp E.symm.toLinearMap
  have hh (y : Fold.Row Q.realize (-1) → R) : φ' (foldReducedDOne31 s Q.realize y) = 0 := by
    obtain ⟨z,rfl⟩ := O.surjective y
    change φ (E.symm (foldReducedDOne31 s Q.realize (actualLiteralPeriodicOddRealIso31 s Q z))) = 0
    rw [← actualLiteralPeriodicReducedDOne_real31]
    change φ (E.symm (E (actualLiteralPeriodicReducedDOne31 s Q z))) = 0
    rw [E.symm_apply_apply]
    exact hφ z
  obtain ⟨ψ,hψ⟩ := foldReducedEvenDualExact31 s Q.realize hF φ' hh
  refine ⟨ψ.comp O.toLinearMap,?_⟩
  intro x
  change ψ (actualLiteralPeriodicOddRealIso31 s Q (actualLiteralPeriodicReducedDZero31 s Q x)) = φ x
  rw [actualLiteralPeriodicReducedDZero_real31, hψ]
  change φ (E.symm (E x)) = φ x
  rw [E.symm_apply_apply]

theorem actualLiteralPeriodicOddDualExact31 (hF : F ≠ 0)
    (φ : (s.literalShiftFreeCoh31 Q).M →ₗ[R] R)
    (hφ : ∀ y, φ (actualLiteralPeriodicReducedDZero31 s Q y) = 0) :
    ∃ ψ : (s.actualLiteralEvenFreeCoh31 Q).M →ₗ[R] R,
      ∀ x, ψ (actualLiteralPeriodicReducedDOne31 s Q x) = φ x := by
  let E := actualLiteralPeriodicEvenRealIso31 s Q
  let O := actualLiteralPeriodicOddRealIso31 s Q
  let φ' := φ.comp O.symm.toLinearMap
  have hh (y : Fold.Row Q.realize 0 → R) : φ' (foldReducedDZero31 s Q.realize y) = 0 := by
    obtain ⟨z,rfl⟩ := E.surjective y
    change φ (O.symm (foldReducedDZero31 s Q.realize (actualLiteralPeriodicEvenRealIso31 s Q z))) = 0
    rw [← actualLiteralPeriodicReducedDZero_real31]
    change φ (O.symm (O (actualLiteralPeriodicReducedDZero31 s Q z))) = 0
    rw [O.symm_apply_apply]
    exact hφ z
  obtain ⟨ψ,hψ⟩ := foldReducedOddDualExact31 s Q.realize hF φ' hh
  refine ⟨ψ.comp E.toLinearMap,?_⟩
  intro x
  change ψ (actualLiteralPeriodicEvenRealIso31 s Q (actualLiteralPeriodicReducedDOne31 s Q x)) = φ x
  rw [actualLiteralPeriodicReducedDOne_real31, hψ]
  change φ (O.symm (O x)) = φ x
  rw [O.symm_apply_apply]

#print axioms actualLiteralPeriodicEvenDualExact31
#print axioms actualLiteralPeriodicOddDualExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
