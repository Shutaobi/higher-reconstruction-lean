import HigherReconstruction.KGTest

/-! Both pointwise identifications and strict indexed quasi-isomorphisms give actual strict edges. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

variable {A} {B : DiagonalDGA.Algebra.{u,u} k} {P Q : COS.AlgebraDG k}

namespace Sheet
variable (s : Sheet A P)

theorem test_of_coords (inj : ∀ i, Function.Injective (s.a i))
    (surj : ∀ i y, y ∈ P.W i → ∃ x, s.a i x = y) : s.Test where
  lift n y hy cy := by
    obtain ⟨x,rfl⟩ := surj _ _ hy
    refine ⟨x,inj _ ?_,0,(P.W n).zero_mem,by rw [map_zero,add_zero]⟩
    rw [s.chain,cy,map_zero]
  detect n x _ := by
    rintro ⟨w,hw,ew⟩
    obtain ⟨z,rfl⟩ := surj _ _ hw
    exact ⟨z,inj _ ((s.chain n z).trans ew)⟩

end Sheet

variable (f : Morphism (RingHom.id k) A B)

def onChain : Chain A.c B.c where
  app i := {
    toFun := f.f.app i
    map_add' := map_add _
    map_smul' c x := map_smul (f.f.app i) c x }
  comm := f.f.comm

def ofIndexed : Sheet A (dg B) where
  a i := (put B i).comp ((onChain f).app i)
  grade _ x := ⟨_,rfl⟩
  one := congrArg (put B 0) f.one
  prod {i j n} e x y := by
    change put B n (f.f.app n (A.m e x y)) =
      put B i (f.f.app i x) * put B j (f.f.app j y)
    rw [put_prod B e,f.mul]
  chain i x := (congrArg (put B (i+1)) ((onChain f).comm i x).symm).trans (d_put B _).symm

theorem indexed_test (h : Quasi f.f) : (ofIndexed f).Test := by
  constructor
  · rintro n _ ⟨y,rfl⟩ hy
    change d B (put B _ y) = 0 at hy
    rw [d_put,← map_zero (put B (n+1+1))] at hy
    obtain ⟨x,hx,w,ew⟩ := h.lift n y (put_inj B _ hy)
    refine ⟨x,hx,put B n w,⟨_,rfl⟩,?_⟩
    change put B _ (f.f.app _ x) + d B (put B _ w) = put B _ y
    rw [d_put,← map_add]
    exact congrArg (put B _) ew
  · rintro n x hx ⟨_,⟨w,rfl⟩,ew⟩
    change d B (put B _ w) = put B _ (f.f.app _ x) at ew
    rw [d_put] at ew
    exact h.detect n x hx ⟨w,put_inj B _ ew⟩

#print axioms Sheet.test_of_coords
#print axioms indexed_test

end HigherReconstruction.PointRecovery.Morita.Assemble
