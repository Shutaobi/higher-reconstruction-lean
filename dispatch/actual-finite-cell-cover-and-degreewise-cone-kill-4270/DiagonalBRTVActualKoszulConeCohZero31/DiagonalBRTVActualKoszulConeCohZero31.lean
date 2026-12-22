import HigherReconstruction.DiagonalBRTVActualKoszulCellCycleCover31
import HigherReconstruction.DiagonalBRTVActualKoszulCone31

/-! Exact per-degree vanishing of the actual native strict K cone:
a real cycle cover kills the specified row, and already vanishing
higher rows stay zero when the shifted source row is acyclic.
Both outputs are actual cone primitives with their original signs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B) (n : ℤ)

theorem nativeKoszulCone_cohZero_succ31 (hA : NativeKoszulCohZeroAt31 A (n+1))
    (hB : NativeKoszulCohZeroAt31 B n) : NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n := by
  rintro ⟨b,a⟩ h
  have hb : B.base.cochain.d (n+1) b + f.val.app (n+1+1) a = 0 := congrArg Prod.fst h
  have ha : -A.base.cochain.d (n+1+1) a = 0 := congrArg Prod.snd h
  obtain ⟨v,hv⟩ := hA a (neg_eq_zero.mp ha)
  let y := b + f.val.app (n+1) v
  have hy : B.base.cochain.d (n+1) y = 0 := by
    change B.base.cochain.d (n+1) (b+f.val.app (n+1) v) = 0
    rw [map_add,f.val.comm,hv,hb]
  obtain ⟨u,hu⟩ := hB y hy
  refine ⟨(u,-v),?_⟩
  apply Prod.ext
  · change B.base.cochain.d n u + f.val.app (n+1) (-v) = b
    rw [hu,map_neg]
    exact add_neg_cancel_right _ _
  · change -A.base.cochain.d (n+1) (-v) = a
    rw [map_neg,neg_neg,hv]

theorem nativeKoszulCone_cohZero_kill31 (hA : NativeKoszulCohZeroAt31 A (n+1))
    (hB : ∀ x : B.base.cochain.X (n+1), B.base.cochain.d (n+1) x = 0 →
      ∃ y : A.base.cochain.X (n+1), A.base.cochain.d (n+1) y = 0 ∧ f.val.app (n+1) y = x) :
    NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n := by
  rintro ⟨b,a⟩ h
  have hb : B.base.cochain.d (n+1) b + f.val.app (n+1+1) a = 0 := congrArg Prod.fst h
  have ha : -A.base.cochain.d (n+1+1) a = 0 := congrArg Prod.snd h
  obtain ⟨v,hv⟩ := hA a (neg_eq_zero.mp ha)
  let y := b + f.val.app (n+1) v
  have hy : B.base.cochain.d (n+1) y = 0 := by
    change B.base.cochain.d (n+1) (b+f.val.app (n+1) v) = 0
    rw [map_add,f.val.comm,hv,hb]
  obtain ⟨u,hu,he⟩ := hB y hy
  refine ⟨(0,u-v),?_⟩
  apply Prod.ext
  · change B.base.cochain.d n 0 + f.val.app (n+1) (u-v) = b
    rw [map_zero,zero_add,map_sub,he]
    exact add_sub_cancel_right _ _
  · change -A.base.cochain.d (n+1) (u-v) = a
    rw [map_sub,hu,hv,zero_sub,neg_neg]

#print axioms nativeKoszulCone_cohZero_succ31
#print axioms nativeKoszulCone_cohZero_kill31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
