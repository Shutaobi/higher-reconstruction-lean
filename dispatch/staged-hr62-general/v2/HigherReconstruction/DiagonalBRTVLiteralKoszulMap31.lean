import HigherReconstruction.DiagonalBRTVLiteralKoszulModule31

/-! A literal closed actual parity arrow gives a strict closed arrow
between the two-term Koszul modules, with no abstract replacement. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I} {Q T : Z2.Label F}
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalKoszulMap31 :
    Homogeneous (literalKoszulComplex31 Q) (literalKoszulComplex31 T) 0 := fun i =>
  if e : i=0 then
    (castComponent (literalKoszulComplex31 T) e.symm).comp
      ((literalKoszulZero31 T).symm.toLinearMap.comp
        ((Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0).comp
          ((literalKoszulZero31 Q).toLinearMap.comp (castComponent (literalKoszulComplex31 Q) e))))
  else if e : i=(-1:ℤ) then
    (castComponent (literalKoszulComplex31 T) e.symm).comp
      ((literalKoszulMinusOne31 T).symm.toLinearMap.comp
        ((Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1)).comp
          ((literalKoszulMinusOne31 Q).toLinearMap.comp (castComponent (literalKoszulComplex31 Q) e))))
  else 0

theorem literalKoszulMap_even_read31 (z : (literalKoszulComplex31 Q).cochain.X 0) :
    literalKoszulZero31 T (literalKoszulMap31 x 0 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 (literalKoszulZero31 Q z) :=
  (literalKoszulZero31 T).apply_symm_apply _

theorem literalKoszulMap_odd_read31 (z : (literalKoszulComplex31 Q).cochain.X (-1)) :
    literalKoszulMinusOne31 T (literalKoszulMap31 x (-1) z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) (literalKoszulMinusOne31 Q z) :=
  (literalKoszulMinusOne31 T).apply_symm_apply _

theorem literalKoszulMap_other31 (i : ℤ) (h₀ : i≠0) (h₁ : i≠(-1))
    (z : (literalKoszulComplex31 Q).cochain.X i) :
    literalKoszulMap31 x i z = 0 := by
  simp only [literalKoszulMap31,dif_neg h₀,dif_neg h₁,LinearMap.zero_apply]

def literalKoszulChain31 : Chain (literalKoszulComplex31 Q).cochain (literalKoszulComplex31 T).cochain where
  app := literalKoszulMap31 x
  comm i z := by
    by_cases h₁ : i=(-1)
    · subst i
      apply (literalKoszulZero31 T).injective
      calc
        _ = T.down.d₁ (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1)
            (literalKoszulMinusOne31 Q z)) :=
          (literalKoszul_d_read31 T (literalKoszulMap31 x (-1) z)).trans
            (congrArg T.down.d₁ (literalKoszulMap_odd_read31 x z))
        _ = Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0
            (Q.down.d₁ (literalKoszulMinusOne31 Q z)) :=
          (Z2.literalClosed_d₁31 (algebraMap k (P k I)) x (literalKoszulMinusOne31 Q z)).symm
        _ = _ :=
          (congrArg (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0)
            (literalKoszul_d_read31 Q z).symm).trans
              (literalKoszulMap_even_read31 x ((literalKoszulComplex31 Q).cochain.d (-1) z)).symm
    · by_cases h₂ : i+1=(-1)
      · have h₀ : i≠0 := by omega
        have hz : z=0 := @Subsingleton.elim _ (ordinaryStalkCone31_outside
          (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ i h₁ h₀) z 0
        simp only [hz,map_zero]
      · letI : Subsingleton ((literalKoszulComplex31 T).cochain.X (i+1)) :=
          ordinaryStalkCone31_outside (M:=literalKoszulOdd31 T) (N:=literalKoszulEven31 T)
            T.down.d₁ (i+1) h₂ (by omega)
        exact Subsingleton.elim _ _

theorem literalKoszulMap_commutesH31 :
    compose (literalKoszulMap31 x) (literalKoszulModule31 Q).h =
      compose (literalKoszulModule31 T).h (literalKoszulMap31 x) := by
  funext i
  apply LinearMap.ext
  intro z
  change literalKoszulMap31 x (target i (-1)) (literalKoszulH31 Q i z) =
    literalKoszulH31 T i (literalKoszulMap31 x i z)
  by_cases hi : i=0
  · subst i
    apply (literalKoszulMinusOne31 T).injective
    simp only [literalKoszulH_zero31,LinearEquiv.apply_symm_apply,literalKoszulMap_even_read31]
    exact Z2.literalClosed_d₀31 (algebraMap k (P k I)) x (literalKoszulZero31 Q z)
  · rw [literalKoszulH_other31 Q i hi,literalKoszulH_other31 T i hi,map_zero]

#print axioms literalKoszulMap_even_read31
#print axioms literalKoszulMap_odd_read31
#print axioms literalKoszulChain31
#print axioms literalKoszulMap_commutesH31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
