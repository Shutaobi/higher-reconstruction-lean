import HigherReconstruction.DiagonalBRTVActualKoszulConeCohZero31

/-! Literal cone vanishing gives the old elementwise quasi laws in
exactly the required two rows. Lifting a class in degree n+1 uses
cone cohomology there; detecting it uses the preceding cone row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B) (n : ℤ)

theorem nativeKoszulCone_quasiLiftAt31 (h : NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n)
    (y : B.base.cochain.X (n+1)) (hy : B.base.cochain.d (n+1) y = 0) :
    ∃ x : A.base.cochain.X (n+1), A.base.cochain.d (n+1) x = 0 ∧
      ∃ w : B.base.cochain.X n, f.val.app (n+1) x + B.base.cochain.d n w = y := by
  have h₀ : (nativeKoszulCone31 f).base.cochain.d (n+1) (y,0) = 0 := by
    apply Prod.ext
    · change B.base.cochain.d (n+1) y + f.val.app (n+1+1) 0 = 0
      rw [hy,map_zero,add_zero]
    · change -A.base.cochain.d (n+1+1) 0 = 0
      rw [map_zero,neg_zero]
  obtain ⟨z,hz⟩ := h (y,0) h₀
  have hz₀ : B.base.cochain.d n z.1 + f.val.app (n+1) z.2 = y := congrArg Prod.fst hz
  have hz₁ : -A.base.cochain.d (n+1) z.2 = 0 := congrArg Prod.snd hz
  exact ⟨z.2,neg_eq_zero.mp hz₁,z.1,(add_comm _ _).trans hz₀⟩

theorem nativeKoszulCone_quasiDetectAt31 (h : NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n)
    (x : A.base.cochain.X (n+1+1)) (hx : A.base.cochain.d (n+1+1) x = 0)
    (w : B.base.cochain.X (n+1)) (hw : B.base.cochain.d (n+1) w = f.val.app (n+1+1) x) :
    ∃ y : A.base.cochain.X (n+1), A.base.cochain.d (n+1) y = x := by
  have h₀ : (nativeKoszulCone31 f).base.cochain.d (n+1) (-w,x) = 0 := by
    apply Prod.ext
    · change B.base.cochain.d (n+1) (-w) + f.val.app (n+1+1) x = 0
      rw [map_neg,hw,neg_add_cancel]
    · change -A.base.cochain.d (n+1+1) x = 0
      rw [hx,neg_zero]
  obtain ⟨z,hz⟩ := h (-w,x) h₀
  refine ⟨-z.2,?_⟩
  rw [map_neg]
  exact congrArg Prod.snd hz

#print axioms nativeKoszulCone_quasiLiftAt31
#print axioms nativeKoszulCone_quasiDetectAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
