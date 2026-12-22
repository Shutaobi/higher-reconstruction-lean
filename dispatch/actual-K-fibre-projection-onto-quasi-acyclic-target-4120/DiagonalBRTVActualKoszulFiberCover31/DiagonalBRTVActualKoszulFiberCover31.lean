import HigherReconstruction.DiagonalBRTVActualKoszulFiberProjection31

/-! The strictly onto fibre projection is a true Cover of the original
bounded cochains when its actual target column is acyclic. The kernel
calculation uses only the genuine first column of Cone(s)[−1]. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (s : A ⟶ B)

theorem nativeKoszulFiberProjection_cover31 (hB : Acyclic B.base.cochain) :
    Cover (nativeKoszulFiberProjection31 s).val := by
  constructor
  · intro i a
    exact ⟨nativeKoszulFiberPair31 s i 0 a,nativeKoszulFiberProjection_pair31 s i 0 a⟩
  · intro n x hx hp
    have hp' : nativeKoszulFiberSnd31 s (n+1) x = 0 := hp
    have he : nativeKoszulFiberPair31 s (n+1) x.1 0 = x :=
      (congrArg (nativeKoszulFiberPair31 s (n+1) x.1) hp'.symm).trans
        (nativeKoszulFiberPair_eta31 s (n+1) x)
    have hdx : (nativeKoszulFiber31 s).base.cochain.d (n+1)
        (nativeKoszulFiberPair31 s (n+1) x.1 0) = 0 :=
      (congrArg ((nativeKoszulFiber31 s).base.cochain.d (n+1)) he).trans hx
    have hx₀ :
        -castComponent B.base (nativeKoszulFiberNextIndex31 (n+1))
          (castComponent B.base (nativeKoszulFiberBackIndex31 (n+1))
            (B.base.cochain.d ((n+1)+(-1)) x.1) + s.val.app (n+1) 0) = 0 :=
      congrArg Prod.fst ((nativeKoszulFiber_d_normal31 s (n+1) x.1 0).symm.trans hdx)
    rw [map_zero,add_zero,neg_eq_zero,castComponent_trans] at hx₀
    let e₁ : ((n+1)+(-1))+1 = ((n+1)+1)+(-1) :=
      (nativeKoszulFiberBackIndex31 (n+1)).trans (nativeKoszulFiberNextIndex31 (n+1))
    have hx₁ : B.base.cochain.d ((n+1)+(-1)) x.1 = 0 := by
      have hy := congrArg (castComponent B.base e₁.symm) hx₀
      rw [castComponent_trans,map_zero] at hy
      exact hy
    let e₀ : (n+(-1))+1 = (n+1)+(-1) :=
      (nativeKoszulFiberBackIndex31 n).trans (nativeKoszulFiberNextIndex31 n)
    let y := castComponent B.base e₀.symm x.1
    have hy : B.base.cochain.d ((n+(-1))+1) (-y) = 0 := by
      change B.base.cochain.d ((n+(-1))+1) (-(castComponent B.base e₀.symm x.1)) = 0
      rw [map_neg,castComponent_d,hx₁,map_zero,neg_zero]
    obtain ⟨b,hb⟩ := hB (n+(-1)) (-y) hy
    refine ⟨nativeKoszulFiberPair31 s n b 0,?_,nativeKoszulFiberProjection_pair31 s n b 0⟩
    have hd :
        -castComponent B.base (nativeKoszulFiberNextIndex31 n)
          (castComponent B.base (nativeKoszulFiberBackIndex31 n)
            (B.base.cochain.d (n+(-1)) b) + s.val.app n 0) = x.1 := by
      rw [map_zero,add_zero,castComponent_trans,hb,map_neg,neg_neg]
      exact (castComponent_trans B.base e₀.symm e₀ x.1).trans rfl
    calc
      _ = nativeKoszulFiberPair31 s (n+1) x.1 0 := by
        rw [nativeKoszulFiber_d_normal31,hd,map_zero]
      _ = x := he

theorem nativeKoszulFiberProjection_quasi31 (hB : Acyclic B.base.cochain) :
    quasi31 F (nativeKoszulFiberProjection31 s) :=
  (nativeKoszulFiberProjection_cover31 s hB).quasi

#print axioms nativeKoszulFiberProjection_cover31
#print axioms nativeKoszulFiberProjection_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
