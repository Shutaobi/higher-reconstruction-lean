import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVAffine

/-! The -1,0 calculation behind BRTV Construction 2.52 on the actual
literal parity factors. The two arrows in degrees -1 and 0 are
d=d₁ and h=d₀, so the existing Factor identities give dh+hd=F.
The quotient is the actual s.entryCok, not a replacement label. -/

noncomputable section
universe u v

namespace HigherReconstruction.PointRecovery.Morita.Z2
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T : Label f}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

theorem Factor.oddToEven_injective31 (Z : Factor B f)
    (hnz : Function.Injective (fun x : B => f*x)) : Function.Injective Z.d₁ := by
  intro x y e
  have h := congrArg Z.d₀ e
  rw [Z.odd_sq,Z.odd_sq] at h
  apply Subtype.ext
  funext j
  apply hnz
  exact congrFun (congrArg (fun u : Z.size.part B (-1) => u.val) h) j

theorem Factor.ordinaryAugmentation_exact31 (Z : Factor B f)
    (hnz : Function.Injective (fun x : B => f*x)) :
    Function.Injective Z.d₁ ∧ Function.Surjective (LinearMap.range Z.d₁).mkQ ∧
      (∀ y : Z.size.part B 0, (LinearMap.range Z.d₁).mkQ y = 0 ↔ ∃ x, Z.d₁ x = y) := by
  refine ⟨Z.oddToEven_injective31 hnz,(LinearMap.range Z.d₁).mkQ_surjective,?_⟩
  intro y
  exact Submodule.Quotient.mk_eq_zero (LinearMap.range Z.d₁)

theorem literalClosed_d₀31 (x : (literal φ f).dg.ZMap Q T 0)
    (y : Q.down.size.part B 0) :
    literalZeroBlock31 φ x.val (-1) (Q.down.d₀ y) =
      T.down.d₀ (literalZeroBlock31 φ x.val 0 y) := by
  apply Subtype.ext
  change (raw φ x.val).mulVec (Q.down.D.mulVec y.val) =
    T.down.D.mulVec ((raw φ x.val).mulVec y.val)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,literalClosed_commutes31 φ x]

/-- The two maps in degrees -1 and 0 commute with both the actual
differential and the actual degree -1 action of the Koszul algebra. -/
theorem literalClosed_twoTermSquares31 (x : (literal φ f).dg.ZMap Q T 0) :
    (literalZeroBlock31 φ x.val 0).comp Q.down.d₁ =
      T.down.d₁.comp (literalZeroBlock31 φ x.val (-1)) ∧
    (literalZeroBlock31 φ x.val (-1)).comp Q.down.d₀ =
      T.down.d₀.comp (literalZeroBlock31 φ x.val 0) :=
  ⟨LinearMap.ext (literalClosed_d₁31 φ x), LinearMap.ext (literalClosed_d₀31 φ x)⟩

#print axioms Factor.oddToEven_injective31
#print axioms Factor.ordinaryAugmentation_exact31
#print axioms literalClosed_d₀31
#print axioms literalClosed_twoTermSquares31
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}

/-- The two-term complex on the literal source factor is quasi to
its own degree-zero cokernel, via this exact augmented sequence.
The arrow on that degree-zero object is the original R-linear
quotient map supplied by the given fibre, as the square states. -/
theorem literalOrlovAugmentationSquare31 (a : Affine F)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    (Function.Injective Q.down.d₁ ∧ Function.Surjective (LinearMap.range Q.down.d₁).mkQ ∧
      (∀ z : Q.down.size.part (P k I) 0, (LinearMap.range Q.down.d₁).mkQ z = 0 ↔
        ∃ y, Q.down.d₁ y = z)) ∧
    (Function.Injective T.down.d₁ ∧ Function.Surjective (LinearMap.range T.down.d₁).mkQ ∧
      (∀ z : T.down.size.part (P k I) 0, (LinearMap.range T.down.d₁).mkQ z = 0 ↔
        ∃ y, T.down.d₁ y = z)) ∧
    (∀ z : Q.down.size.part (P k I) 0,
      s.onLiteralClosedCoker31 x ((LinearMap.range Q.down.d₁).mkQ z) =
        (LinearMap.range T.down.d₁).mkQ
          (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 z)) :=
  ⟨Q.down.ordinaryAugmentation_exact31 a.nonzerodivisor,
    T.down.ordinaryAugmentation_exact31 a.nonzerodivisor,
    s.onLiteralClosedCoker_mk31 x⟩

#print axioms literalOrlovAugmentationSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
