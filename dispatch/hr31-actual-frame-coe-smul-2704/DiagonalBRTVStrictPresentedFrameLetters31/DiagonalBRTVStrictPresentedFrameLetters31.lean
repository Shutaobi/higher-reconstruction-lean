import HigherReconstruction.DiagonalBRTVStrictPresentedFrameDegree31

/-! Extend the actual homogeneous fibre morphisms linearly. The restriction
of the resulting map back to a degree is the original strict dg map
in the original two frames, not a choice of another linear map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 105000

def strictFrameFiberSingle31 (n : ℤ) (i : A) (hi : g i = n-1) (a : k) :
    Fiber k g (n-1) :=
  ⟨Finsupp.single i a, Finsupp.single_mem_supported k _ hi⟩

def strictFrameLetters31 : Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k (fun i =>
    (U.strictFrameDegree31 V f (g i+1)
      (strictFrameFiberSingle31 (g:=g) (g i+1) i (by omega) 1)).val)

theorem strictFrameLetters_single31 (n : ℤ) (i : A) (hi : g i = n-1) (a : k) :
    U.strictFrameLetters31 V f (Finsupp.single i a) =
      (U.strictFrameDegree31 V f n (strictFrameFiberSingle31 (g:=g) n i hi a)).val := by
  obtain rfl : n = g i+1 := by omega
  have q : strictFrameFiberSingle31 (g:=g) (g i+1) i hi a =
      a • strictFrameFiberSingle31 (g:=g) (g i+1) i hi 1 := by
    apply Subtype.ext
    change Finsupp.single i a = a • Finsupp.single i 1
    simp
  simp only [strictFrameLetters31, Finsupp.linearCombination_single, q, map_smul, Submodule.coe_smul]

theorem strictFrameLetters_onFiber31 (n : ℤ) (x : Fiber k g (n-1)) :
    U.strictFrameLetters31 V f x.val = (U.strictFrameDegree31 V f n x).val := by
  let S : Set A := {i | g i = n-1}
  let j : (S →₀ k) ≃ₗ[k] Fiber k g (n-1) :=
    (Finsupp.supportedEquivFinsupp (R:=k) S).symm
  let left : (S →₀ k) →ₗ[k] Letters k B :=
    ((U.strictFrameLetters31 V f).comp (Fiber k g (n-1)).subtype).comp j.toLinearMap
  let right : (S →₀ k) →ₗ[k] Letters k B :=
    ((Fiber k h (n-1)).subtype.comp (U.strictFrameDegree31 V f n)).comp j.toLinearMap
  have eq : left = right := by
    apply Finsupp.lhom_ext
    intro i a
    have jval : j (Finsupp.single i a) =
        strictFrameFiberSingle31 (g:=g) n i.val i.property a := by
      apply Subtype.ext
      change ((Finsupp.supportedEquivFinsupp (R:=k) S).symm (Finsupp.single i a)).val =
        Finsupp.single i.val a
      rw [Finsupp.supportedEquivFinsupp_symm_single]
    change U.strictFrameLetters31 V f (j (Finsupp.single i a)).val =
      (U.strictFrameDegree31 V f n (j (Finsupp.single i a))).val
    rw [jval]
    exact U.strictFrameLetters_single31 V f n i.val i.property a
  obtain ⟨z,rfl⟩ := j.surjective x
  exact LinearMap.congr_fun eq z

theorem strictFrameLetters_onCode31 (n : ℤ) (x : D.c.X n) :
    U.strictFrameLetters31 V f (U.code n x) = V.code n (f.f.app n x) :=
  (U.strictFrameLetters_onFiber31 V f n ((U.frame n).symm x)).trans
    (U.strictFrameDegree_code31 V f n x)

#print axioms strictFrameLetters31
#print axioms strictFrameLetters_single31
#print axioms strictFrameLetters_onFiber31
#print axioms strictFrameLetters_onCode31
end HigherReconstruction.Characteristic.Unfold.Presented
