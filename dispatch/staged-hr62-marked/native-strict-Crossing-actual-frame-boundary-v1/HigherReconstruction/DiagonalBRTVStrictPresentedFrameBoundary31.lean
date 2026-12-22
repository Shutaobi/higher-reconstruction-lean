import HigherReconstruction.DiagonalBRTVStrictPresentedFrameLetters31

/-! Boundary calculations for the actual framed map: the inverse of
the given degreewise frame is used, not a chosen cohomology equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 115000

def strictFrameDecode31 (n : ℤ) (x : Letters k A) (hx : x ∈ Fiber k g (n-1)) :
    D.c.X n :=
  U.frame n ⟨x,hx⟩

theorem strictFrameDecode_code31 (n : ℤ) (x : Letters k A) (hx : x ∈ Fiber k g (n-1)) :
    U.code n (U.strictFrameDecode31 n x hx) = x := by
  change ((U.frame n).symm (U.frame n ⟨x,hx⟩)).val = x
  rw [LinearEquiv.symm_apply_apply]

theorem strictFrameCode_inj31 (n : ℤ) : Function.Injective (U.code n) := by
  intro x y e
  apply (U.frame n).symm.injective
  exact Subtype.ext e

theorem strictFrameLetters_commFiber31 (n : ℤ) (x : Letters k A)
    (hx : x ∈ Fiber k g (n-1)) :
    unary s (U.strictFrameLetters31 V f x) =
      U.strictFrameLetters31 V f (unary r x) := by
  let z := U.strictFrameDecode31 n x hx
  have e : U.code n z = x := U.strictFrameDecode_code31 n x hx
  rw [← e,U.strictFrameLetters_onCode31 V f n z,V.diff_code,U.diff_code,
    U.strictFrameLetters_onCode31 V f (n+1) (D.c.d n z)]
  exact congrArg (V.code (n+1)) (f.f.comm n z)

theorem strictFrameCode_d_zero_iff31 (n : ℤ) (x : D.c.X n) :
    unary r (U.code n x) = 0 ↔ D.c.d n x = 0 := by
  rw [U.diff_code,← (U.code (n+1)).map_zero]
  exact (U.strictFrameCode_inj31 (n+1)).eq_iff

theorem strictFramePost_unary31 {X : Type*} (a : List X → Letters k A) (x : Letters k X) :
    unary (fun z => U.strictFrameLetters31 V f (a z)) x =
      U.strictFrameLetters31 V f (unary a x) := by
  have h : unary (fun z => U.strictFrameLetters31 V f (a z)) =
      (U.strictFrameLetters31 V f).comp (unary a) := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [unary,LinearMap.comp_apply,Finsupp.linearCombination_single,map_smul]
  exact LinearMap.congr_fun h x

#print axioms strictFrameDecode_code31
#print axioms strictFrameCode_inj31
#print axioms strictFrameLetters_commFiber31
#print axioms strictFrameCode_d_zero_iff31
#print axioms strictFramePost_unary31
end HigherReconstruction.Characteristic.Unfold.Presented
