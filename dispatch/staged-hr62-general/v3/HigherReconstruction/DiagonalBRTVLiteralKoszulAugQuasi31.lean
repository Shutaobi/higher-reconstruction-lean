import HigherReconstruction.DiagonalBRTVLiteralKoszulAugmentation31

/-! The same actual augmentation is a quasi-isomorphism, by explicit
cycle lifts and boundary detection on the true bounded carriers. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalKoszulAugQuasi31 (a : Affine F) : Quasi (literalKoszulAugChain31 s Q) where
  lift n y _ := by
    by_cases hi : n+1=0
    · have e : n=(-1:ℤ) := by omega
      subst n
      obtain ⟨z,hz⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective (show Q.down.cok from y)
      refine ⟨(literalKoszulZero31 Q).symm z,?_,0,?_⟩
      · letI : Subsingleton ((literalKoszulComplex31 Q).cochain.X ((-1:ℤ)+1+1)) :=
          ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q)
            Q.down.d₁ ((-1:ℤ)+1+1) (by decide) (by decide)
        exact Subsingleton.elim _ _
      · change (literalKoszulAugChain31 s Q).app 0 ((literalKoszulZero31 Q).symm z) +
          (show (literalKoszulCokStalk31 s Q).cochain.X 0 from
            ((literalKoszulCokStalk31 s Q).cochain.d (-1)) 0) = y
        rw [literalKoszulAugChain_zero31,LinearEquiv.apply_symm_apply,literalKoszulCokStalk_d31,add_zero]
        exact hz
    · letI : Subsingleton ((literalKoszulCokStalk31 s Q).cochain.X (n+1)) :=
        SYStalk.StalkComplex.nonzero_degree_trivial (s.entryCok Q.down) (n+1) hi
      exact ⟨0,map_zero _,0,Subsingleton.elim _ _⟩
  detect n x hx hw := by
    by_cases hi : n+1=0
    · have e : n=(-1:ℤ) := by omega
      subst n
      obtain ⟨w,hw⟩ := hw
      rw [literalKoszulCokStalk_d31] at hw
      have hzraw : (LinearMap.range Q.down.d₁).mkQ (literalKoszulZero31 Q x) = 0 :=
        (literalKoszulAugChain_zero31 s Q x).symm.trans hw.symm
      obtain ⟨z,hz⟩ :=
        ((Q.down.ordinaryAugmentation_exact31 a.nonzerodivisor).2.2 _).mp hzraw
      refine ⟨(literalKoszulMinusOne31 Q).symm z,(literalKoszulZero31 Q).injective ?_⟩
      exact (literalKoszul_d_minusOne31 Q z).trans hz
    · by_cases hj : n+1=(-1:ℤ)
      · have e : n=(-2:ℤ) := by omega
        subst n
        have hd : (literalKoszulComplex31 Q).cochain.d (-1) x = 0 := hx
        have hz : Q.down.d₁ (literalKoszulMinusOne31 Q x) = 0 :=
          (literalKoszul_d_read31 Q x).symm.trans
            ((congrArg (literalKoszulZero31 Q) hd).trans (map_zero _))
        have xz : x = 0 := by
          apply (literalKoszulMinusOne31 Q).injective
          apply Q.down.oddToEven_injective31 a.nonzerodivisor
          exact hz.trans (by simp only [map_zero])
        exact ⟨0,(map_zero _).trans xz.symm⟩
      · letI : Subsingleton ((literalKoszulComplex31 Q).cochain.X (n+1)) :=
          ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q)
            Q.down.d₁ (n+1) hj hi
        exact ⟨0,Subsingleton.elim _ _⟩

#print axioms literalKoszulAugQuasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
