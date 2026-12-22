import HigherReconstruction.DiagonalBRTVNativeKRestrictionGraded31
import HigherReconstruction.DiagonalBRTVLiteralOrlovTwoTerm31
import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeDegrees31

/-! Actual P-bounded two-term Koszul modules realizing the literal
matrix factorizations, with d=d₁ and the generator action h=d₀. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita BoundedCoh
open SYStalk.StalkBounded
universe u
variable {B : Type u} [CommRing B] {f : B}
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalKoszulOdd31 (Q : Z2.Label f) : Coh B where
  M := Q.down.size.part B (-1)
  finite := Q.down.finite (-1)

def literalKoszulEven31 (Q : Z2.Label f) : Coh B where
  M := Q.down.size.part B 0
  finite := Q.down.finite 0

abbrev literalKoszulComplex31 (Q : Z2.Label f) : BoundedCoh B :=
  ordinaryStalkCone31 (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁

abbrev literalKoszulMinusOne31 (Q : Z2.Label f) :
    (literalKoszulComplex31 Q).cochain.X (-1) ≃ₗ[B] Q.down.size.part B (-1) :=
  ordinaryStalkCone31_minusOne (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁

abbrev literalKoszulZero31 (Q : Z2.Label f) :
    (literalKoszulComplex31 Q).cochain.X 0 ≃ₗ[B] Q.down.size.part B 0 :=
  ordinaryStalkCone31_zero (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁

theorem literalKoszul_d_minusOne31 (Q : Z2.Label f) (z : Q.down.size.part B (-1)) :
    literalKoszulZero31 Q
      ((literalKoszulComplex31 Q).cochain.d (-1) ((literalKoszulMinusOne31 Q).symm z)) =
      Q.down.d₁ z :=
  ordinaryStalkCone31_d_minusOne (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ z

theorem literalKoszul_d_read31 (Q : Z2.Label f)
    (z : (literalKoszulComplex31 Q).cochain.X (-1)) :
    literalKoszulZero31 Q ((literalKoszulComplex31 Q).cochain.d (-1) z) =
      Q.down.d₁ (literalKoszulMinusOne31 Q z) :=
  ordinaryStalkCone31_d_read (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ z

/-- The action of the strict Koszul algebra's generator. This maps
the actual even term back to the actual odd term by d₀. -/
def literalKoszulH31 (Q : Z2.Label f) :
    Homogeneous (literalKoszulComplex31 Q) (literalKoszulComplex31 Q) (-1) := fun i =>
  if e : i=0 then
    (castComponent (literalKoszulComplex31 Q) (show (-1:ℤ) = target i (-1) by
      rw [e,target_eq]; decide)).comp
      ((literalKoszulMinusOne31 Q).symm.toLinearMap.comp
        (Q.down.d₀.comp ((literalKoszulZero31 Q).toLinearMap.comp
          (castComponent (literalKoszulComplex31 Q) e))))
  else 0

theorem literalKoszulH_zero31 (Q : Z2.Label f) (x : (literalKoszulComplex31 Q).cochain.X 0) :
    literalKoszulH31 Q 0 x =
      (literalKoszulMinusOne31 Q).symm (Q.down.d₀ (literalKoszulZero31 Q x)) := rfl

theorem literalKoszulH_other31 (Q : Z2.Label f) (i : ℤ) (hi : i≠0)
    (x : (literalKoszulComplex31 Q).cochain.X i) : literalKoszulH31 Q i x = 0 := by
  simp only [literalKoszulH31,dif_neg hi,LinearMap.zero_apply]

theorem literalKoszulH_square31 (Q : Z2.Label f) :
    compose (literalKoszulH31 Q) (literalKoszulH31 Q) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  change compose (literalKoszulH31 Q) (literalKoszulH31 Q) i x = 0
  rw [compose_eval]
  by_cases hi : i=0
  · subst i
    rw [literalKoszulH_other31 Q _ (by decide : target 0 (-1) ≠ 0),map_zero]
  · rw [literalKoszulH_other31 Q i hi,map_zero,map_zero]

theorem literalKoszulH_d31 (Q : Z2.Label f) :
    (show Homogeneous (literalKoszulComplex31 Q) (literalKoszulComplex31 Q) 0 from
      delta (-1) (literalKoszulH31 Q)) = f • idHom (literalKoszulComplex31 Q) := by
  funext i
  apply LinearMap.ext
  intro x
  change (show (literalKoszulComplex31 Q).cochain.X i from delta (-1) (literalKoszulH31 Q) i x) = f • x
  by_cases h₀ : i=0
  · subst i
    have hd : (literalKoszulComplex31 Q).cochain.d (-1) (literalKoszulH31 Q 0 x) = f • x := by
      apply (literalKoszulZero31 Q).injective
      rw [literalKoszulH_zero31,literalKoszul_d_minusOne31 Q,Q.down.even,map_smul]
    rw [delta_eval]
    change (show (literalKoszulComplex31 Q).cochain.X 0 from
        (literalKoszulComplex31 Q).cochain.d (-1) (literalKoszulH31 Q 0 x)) -
      (-1:B) • (show (literalKoszulComplex31 Q).cochain.X 0 from
        literalKoszulH31 Q 1 ((literalKoszulComplex31 Q).cochain.d 0 x)) = f • x
    rw [literalKoszulH_other31 Q 1 (by decide),smul_zero,sub_zero,hd]
  · by_cases h₁ : i=(-1)
    · subst i
      have hd : literalKoszulH31 Q 0 ((literalKoszulComplex31 Q).cochain.d (-1) x) = f • x := by
        apply (literalKoszulMinusOne31 Q).injective
        rw [literalKoszulH_zero31,LinearEquiv.apply_symm_apply,literalKoszul_d_read31 Q,Q.down.odd_sq,map_smul]
      rw [delta_eval]
      change (show (literalKoszulComplex31 Q).cochain.X (-1) from
          (literalKoszulComplex31 Q).cochain.d (-2) (literalKoszulH31 Q (-1) x)) -
        (-1:B) • (show (literalKoszulComplex31 Q).cochain.X (-1) from
          literalKoszulH31 Q 0 ((literalKoszulComplex31 Q).cochain.d (-1) x)) = f • x
      rw [literalKoszulH_other31 Q (-1) (by decide),map_zero,neg_smul,one_smul,sub_neg_eq_add,
        zero_add,hd]
    · letI : Subsingleton ((literalKoszulComplex31 Q).cochain.X i) :=
        ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q)
          Q.down.d₁ i h₁ h₀
      exact Subsingleton.elim _ _

def literalKoszulModule31 {k I : Type u} [Field k] {F : FormalDiagonalHessian.P k I}
    (Q : Z2.Label F) :
    Fibre.KoszulGradedAction31 (literalKoszulComplex31 Q) F :=
  ⟨literalKoszulH31 Q,literalKoszulH_square31 Q,literalKoszulH_d31 Q⟩

#print axioms literalKoszul_d_minusOne31
#print axioms literalKoszul_d_read31
#print axioms literalKoszulH_zero31
#print axioms literalKoszulH_other31
#print axioms literalKoszulH_square31
#print axioms literalKoszulH_d31
#print axioms literalKoszulModule31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
