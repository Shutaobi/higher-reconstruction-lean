import HigherReconstruction.DiagonalBRTVLiteralKoszulModule31

/-! The actual augmentation from the strict two-term Koszul module
to its own R-cokernel stalk, restricted along the fixed fibre. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev literalKoszulCokStalk31 : BoundedCoh (P k I) :=
  restrictNativeBounded31 s (object (s.entryCok Q.down))

theorem literalKoszulCokStalk_d31 (i : ℤ)
    (x : (literalKoszulCokStalk31 s Q).cochain.X i) :
    (literalKoszulCokStalk31 s Q).cochain.d i x = 0 := rfl

def literalKoszulAugCok31 : Q.down.size.part (P k I) 0 →ₗ[P k I]
    (literalKoszulCokStalk31 s Q).cochain.X 0 where
  toFun z := (LinearMap.range Q.down.d₁).mkQ z
  map_add' := (LinearMap.range Q.down.d₁).mkQ.map_add
  map_smul' a z := by
    change (LinearMap.range Q.down.d₁).mkQ (a • z) =
      s.π a • (show (s.entryCok Q.down).M from (LinearMap.range Q.down.d₁).mkQ z)
    exact ((LinearMap.range Q.down.d₁).mkQ.map_smul a z).trans
      (s.descended Q.down.killed a ((LinearMap.range Q.down.d₁).mkQ z)).symm

def literalKoszulAugMap31 :
    Homogeneous (literalKoszulComplex31 Q) (literalKoszulCokStalk31 s Q) 0 :=
  fun i => if e : i=0 then
    (castComponent (literalKoszulCokStalk31 s Q) e.symm).comp
      ((literalKoszulAugCok31 s Q).comp
        ((literalKoszulZero31 Q).toLinearMap.comp (castComponent (literalKoszulComplex31 Q) e)))
  else 0

theorem literalKoszulAugMap_zero31 (x : (literalKoszulComplex31 Q).cochain.X 0) :
    literalKoszulAugMap31 s Q 0 x =
      (show (literalKoszulCokStalk31 s Q).cochain.X 0 from
        (LinearMap.range Q.down.d₁).mkQ (literalKoszulZero31 Q x)) := rfl

theorem literalKoszulAugMap_other31 (i : ℤ) (hi : i≠0)
    (x : (literalKoszulComplex31 Q).cochain.X i) :
    literalKoszulAugMap31 s Q i x = 0 := by
  simp only [literalKoszulAugMap31,dif_neg hi,LinearMap.zero_apply]

def literalKoszulAugChain31 :
    Chain (literalKoszulComplex31 Q).cochain (literalKoszulCokStalk31 s Q).cochain where
  app := literalKoszulAugMap31 s Q
  comm i x := by
    rw [literalKoszulCokStalk_d31]
    by_cases hi : i+1=0
    · have e : i=(-1:ℤ) := by omega
      subst i
      have hz : (show (literalKoszulCokStalk31 s Q).cochain.X 0 from
          (LinearMap.range Q.down.d₁).mkQ (literalKoszulZero31 Q
            ((literalKoszulComplex31 Q).cochain.d (-1) x))) = 0 := by
        rw [literalKoszul_d_read31 Q]
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range Q.down.d₁)).2 ⟨_,rfl⟩
      exact ((literalKoszulAugMap_zero31 s Q
        ((literalKoszulComplex31 Q).cochain.d (-1) x)).trans hz).symm
    · exact (literalKoszulAugMap_other31 s Q (i+1) hi _).symm

theorem literalKoszulAugChain_zero31 (x : (literalKoszulComplex31 Q).cochain.X 0) :
    (literalKoszulAugChain31 s Q).app 0 x =
      (show (literalKoszulCokStalk31 s Q).cochain.X 0 from
        (LinearMap.range Q.down.d₁).mkQ (literalKoszulZero31 Q x)) :=
  literalKoszulAugMap_zero31 s Q x

theorem literalKoszulAugCommutesH31 :
    compose (literalKoszulAugMap31 s Q) (literalKoszulModule31 Q).h =
      compose (restrictNativeKoszulAction31 s (object (s.entryCok Q.down))).h
        (literalKoszulAugMap31 s Q) := by
  funext i
  apply LinearMap.ext
  intro x
  have rhs :
      compose (restrictNativeKoszulAction31 s (object (s.entryCok Q.down))).h
        (literalKoszulAugMap31 s Q) i x = 0 := by
    rw [compose_eval]
    exact map_zero _
  have lhs : compose (literalKoszulAugMap31 s Q) (literalKoszulH31 Q) i x = 0 := by
    rw [compose_eval]
    by_cases hi : i=0
    · subst i
      rw [literalKoszulAugMap_other31 s Q _ (by decide : target 0 (-1) ≠ 0),map_zero]
    · rw [literalKoszulH_other31 Q i hi,map_zero,map_zero]
  exact lhs.trans rhs.symm

#print axioms literalKoszulAugMap_zero31
#print axioms literalKoszulAugChain31
#print axioms literalKoszulAugChain_zero31
#print axioms literalKoszulAugCommutesH31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
