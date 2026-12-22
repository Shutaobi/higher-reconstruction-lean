import HigherReconstruction.DiagonalBRTVActualKoszulCellLift31

/-! An actual termwise pullback of a surjective quasi K-map has
surjective quasi left projection. The proof lifts the prescribed
boundary in the existing complexes; no homotopy-equivalence claim
is substituted for the chain-level lift. The pullback presentation
is checked separately on its concrete kernel of f−s. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C U : KoszulBounded31 F}
variable (f : A ⟶ C) (s : B ⟶ C) (p : U ⟶ A) (q : U ⟶ B)

theorem nativeKoszul_pullback_surj31
    (hpair : ∀ (i : ℤ) (x : A.base.cochain.X i) (y : B.base.cochain.X i),
      f.val.app i x = s.val.app i y →
        ∃ w : U.base.cochain.X i, p.val.app i w=x ∧ q.val.app i w=y)
    (hs : ∀ i, Function.Surjective (s.val.app i)) (i : ℤ) :
    Function.Surjective (p.val.app i) := by
  intro x
  obtain ⟨y,hy⟩ := hs i (f.val.app i x)
  obtain ⟨w,hw,_⟩ := hpair i x y hy.symm
  exact ⟨w,hw⟩

theorem nativeKoszul_pullback_quasi31 (comm : p ≫ f = q ≫ s)
    (hpair : ∀ (i : ℤ) (x : A.base.cochain.X i) (y : B.base.cochain.X i),
      f.val.app i x = s.val.app i y →
        ∃ w : U.base.cochain.X i, p.val.app i w=x ∧ q.val.app i w=y)
    (hsep : ∀ (i : ℤ) (x y : U.base.cochain.X i), p.val.app i x=p.val.app i y →
      q.val.app i x=q.val.app i y → x=y)
    (hs : ∀ i, Function.Surjective (s.val.app i)) (hqs : quasi31 F s) : quasi31 F p := by
  have read (i : ℤ) (x : U.base.cochain.X i) :
      f.val.app i (p.val.app i x) = s.val.app i (q.val.app i x) :=
    congrArg (fun u : U ⟶ C => u.val.app i x) comm
  constructor
  · intro n x hx
    have hfx : C.base.cochain.d (n+1) (f.val.app (n+1) x) = 0 := by
      rw [f.val.comm,hx,map_zero]
    obtain ⟨y,hy,hy'⟩ := nativeKoszul_surj_quasi_liftAttachment31 s hqs hs
      (n+1) (f.val.app (n+1) x) 0 (map_zero _) (by rw [map_zero,hfx])
    obtain ⟨w,hw,hw'⟩ := hpair (n+1) x y hy.symm
    refine ⟨w,?_,0,?_⟩
    · apply hsep (n+1+1)
      · rw [← p.val.comm,hw,hx,map_zero]
      · rw [← q.val.comm,hw',hy',map_zero]
    · rw [hw,map_zero,add_zero]
  · intro n w hw hxw
    obtain ⟨a,ha⟩ := hxw
    have hz : B.base.cochain.d (n+1) (q.val.app (n+1) w) = 0 := by
      rw [q.val.comm,hw,map_zero]
    have hsz : s.val.app (n+1) (q.val.app (n+1) w) =
        C.base.cochain.d n (f.val.app n a) := by
      rw [f.val.comm,ha,read]
    obtain ⟨b,hb,hb'⟩ := nativeKoszul_surj_quasi_liftAttachment31 s hqs hs n
      (f.val.app n a) (q.val.app (n+1) w) hz hsz
    obtain ⟨v,hv,hv'⟩ := hpair n a b hb.symm
    refine ⟨v,?_⟩
    apply hsep (n+1)
    · rw [← p.val.comm,hv,ha]
    · rw [← q.val.comm,hv',hb']

#print axioms nativeKoszul_pullback_surj31
#print axioms nativeKoszul_pullback_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
