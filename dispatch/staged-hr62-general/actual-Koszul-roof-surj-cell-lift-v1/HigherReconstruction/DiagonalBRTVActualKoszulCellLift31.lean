import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! In a termwise surjective quasi-isomorphism, a new homogeneous
generator can be lifted with its prescribed boundary: its error is
a cycle in the actual acyclic kernel, not an assumed lifting axiom.
The specialization uses the underlying cochain of the real K map.
This is not an existence statement for a whole semifree resolution. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u v

theorem strictSurjQuasi_kernelStep31 {Λ : Type u} [CommRing Λ]
    {D E : Cochain.{u,v} Λ} (f : Chain D E) (hq : Quasi f)
    (hs : ∀ n, Function.Surjective (f.app n))
    (n : ℤ) (x : D.X (n+1)) (hx : D.d (n+1) x = 0) (hf : f.app (n+1) x = 0) :
    ∃ t : D.X n, D.d n t = x ∧ f.app n t = 0 := by
  obtain ⟨u,hu⟩ := hq.detect n x hx ⟨0,(map_zero _).trans hf.symm⟩
  have hz : E.d n (f.app n u) = 0 := by
    rw [f.comm,hu,hf]
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, n=j+1 := ⟨n-1,by omega⟩
  obtain ⟨z,hz',w,hw⟩ := hq.lift j (f.app (j+1) u) hz
  obtain ⟨v,hv⟩ := hs j w
  refine ⟨u-z-D.d j v,?_,?_⟩
  · rw [map_sub,map_sub,hu,hz',D.dd,sub_zero,sub_zero]
  · rw [map_sub,map_sub,← f.comm,hv,← hw]
    abel

theorem strictSurjQuasi_liftAttachment31 {Λ : Type u} [CommRing Λ]
    {D E : Cochain.{u,v} Λ} (f : Chain D E) (hq : Quasi f)
    (hs : ∀ n, Function.Surjective (f.app n))
    (n : ℤ) (y : E.X n) (z : D.X (n+1)) (hz : D.d (n+1) z=0)
    (hy : f.app (n+1) z=E.d n y) :
    ∃ x : D.X n, f.app n x=y ∧ D.d n x=z := by
  obtain ⟨x,hx⟩ := hs n y
  have hd : D.d (n+1) (D.d n x-z)=0 := by
    rw [map_sub,D.dd,hz,sub_zero]
  have hfd : f.app (n+1) (D.d n x-z)=0 := by
    rw [map_sub,← f.comm,hx,hy,sub_self]
  obtain ⟨e,he,hf⟩ := strictSurjQuasi_kernelStep31 f hq hs n (D.d n x-z) hd hfd
  refine ⟨x-e,?_,?_⟩
  · rw [map_sub,hx,hf,sub_zero]
  · rw [map_sub,he,sub_sub_cancel]

namespace KoszulBounded31
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}

theorem nativeKoszul_surj_quasi_liftAttachment31 (f : A ⟶ B) (hq : quasi31 F f)
    (hs : ∀ n, Function.Surjective (f.val.app n))
    (i : ℤ) (y : B.base.cochain.X i) (z : A.base.cochain.X (i+1))
    (hz : A.base.cochain.d (i+1) z=0)
    (hy : f.val.app (i+1) z=B.base.cochain.d i y) :
    ∃ x : A.base.cochain.X i, f.val.app i x=y ∧ A.base.cochain.d i x=z :=
  strictSurjQuasi_liftAttachment31 f.val hq hs i y z hz hy

#print axioms strictSurjQuasi_kernelStep31
#print axioms strictSurjQuasi_liftAttachment31
#print axioms nativeKoszul_surj_quasi_liftAttachment31
end KoszulBounded31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
