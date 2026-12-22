import HigherReconstruction.DiagonalBRTVLiteralPeriodicUncutAugQuasi31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! A raw quasi-isomorphism to the actual zero-degree stalk is a
native Cover: its kernel cycles have primitives still in the same
kernel. Apply it to the same uncut periodic augmentation, not to a
finite brutal truncation or to an alternative model of that Coker. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQuasiToStalk_cover31 {D : Cochain.{u,u} R}
    (M : Coh R) (p : Chain D (StalkComplex.single M)) (hp : Quasi p) :
    Cover p := by
  let S := StalkComplex.single M
  have hd (i : ℤ) (z : S.X i) : S.d i z = 0 := by
    by_cases e : i + 1 = 0
    · have he : i = Int.negSucc 0 := by omega
      subst i
      rfl
    · exact @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M (i + 1) e) _ _
  have hit (i : ℤ) (z : S.X (i + 1)) :
      ∃ w : D.X (i + 1), D.d (i + 1) w = 0 ∧ p.app (i + 1) w = z := by
    obtain ⟨w,hw,y,hy⟩ := hp.lift i z (hd (i + 1) z)
    refine ⟨w,hw,?_⟩
    have he : p.app (i + 1) w + S.d i y = z := hy
    rw [hd i y,add_zero] at he
    exact he
  constructor
  · intro j z
    obtain ⟨i,e⟩ : ∃ i : ℤ, i + 1 = j := ⟨j - 1, by omega⟩
    subst j
    obtain ⟨w,_,hw⟩ := hit i z
    exact ⟨w,hw⟩
  · intro n x hx hpx
    obtain ⟨i,e⟩ : ∃ i : ℤ, i + 1 = n := ⟨n - 1, by omega⟩
    subst n
    obtain ⟨y,hy⟩ := hp.detect (i + 1) x hx
      ⟨0,(hd (i + 1) 0).trans hpx.symm⟩
    obtain ⟨z,hz,hpz⟩ := hit i (p.app (i + 1) y)
    refine ⟨y - z, ?_, ?_⟩
    · rw [map_sub,hy,hz,sub_zero]
    · rw [map_sub,hpz,sub_self]

#print axioms actualNativeQuasiToStalk_cover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita DiagonalTower SYStalk
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem actualLiteralFreeSourceUncutAug_cover31
    (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) :
    Cover (actualLiteralFreeSourceUncutAug31 s Q a initial) :=
  actualNativeQuasiToStalk_cover31 (actualLiteralConnectingCokerAt31 s Q initial 0)
    (actualLiteralFreeSourceUncutAug31 s Q a initial)
    (actualLiteralFreeSourceUncutAug_quasi31 s Q a initial)

#print axioms actualLiteralFreeSourceUncutAug_cover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
