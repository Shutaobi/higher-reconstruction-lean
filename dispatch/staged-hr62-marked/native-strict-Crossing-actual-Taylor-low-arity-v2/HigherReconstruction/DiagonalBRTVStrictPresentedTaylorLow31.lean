import HigherReconstruction.DiagonalBRTVStrictPresentedFrameLetters31
import HigherReconstruction.DiagonalBRTVStrictPresentedFrameProduct31

/-! Strict postcomposition uses the actual unary and binary operations
of the given two framed dg models. These are the living corestrict
terms, with the binary suspension sign from the actual dg product. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalWeights
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 125000

private theorem framed_taylor_letter31 {X Y : Type*} (r₀ : List X → Letters k Y)
    (v : Letters k X) : taylor r₀ (letter v) = unary r₀ v := by
  have e : (taylor r₀).comp letter = unary r₀ := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply,letter_single,map_smul,taylor_word,
      unary,Finsupp.linearCombination_single]
  exact LinearMap.congr_fun e v

theorem strictFrameTaylor_coreOne31 (i : A) :
    taylor s (diagonal (U.strictFrameLetters31 V f) (word [i])) =
      U.strictFrameLetters31 V f (taylor r (word [i])) := by
  obtain ⟨x,hx⟩ := U.lift_basis i
  have sd : r [i] = U.code (g i+1+1) (D.c.d (g i+1) x) := by
    rw [← unary_single r i, ← hx,U.diff_code]
  have d :
      unary s (U.strictFrameLetters31 V f (U.code (g i+1) x)) =
        U.strictFrameLetters31 V f (U.code (g i+1+1) (D.c.d (g i+1) x)) := by
    rw [U.strictFrameLetters_onCode31 V f (g i+1) x,
      U.strictFrameLetters_onCode31 V f (g i+1+1) (D.c.d (g i+1) x), V.diff_code]
    exact congrArg (V.code (g i+1+1)) (f.f.comm (g i+1) x)
  rw [hx,← sd] at d
  simpa only [diagonal_word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,framed_taylor_letter31,taylor_word] using d

theorem strictFrameTaylor_coreTwo31 (i j : A) :
    taylor s (diagonal (U.strictFrameLetters31 V f) (word [i,j])) =
      U.strictFrameLetters31 V f (taylor r (word [i,j])) := by
  obtain ⟨x,hx⟩ := U.lift_basis i
  obtain ⟨y,hy⟩ := U.lift_basis j
  let p := g i+1
  let q := g j+1
  have ep : r [i,j] = U.code (p+q) (koszulSign k (p-1) • D.m rfl x y) := by
    change r [i,j] =
      ((U.frame (p+q)).symm (koszulSign k (p-1) • D.m rfl x y)).val
    refine (taylor_word r [i,j]).symm.trans ?_
    refine Eq.trans ?_ (U.mul rfl x y).symm
    change taylor r (word [i,j]) = taylor r (letter (U.code p x) * letter (U.code q y))
    rw [show U.code p x = Finsupp.single i 1 from hx,
      show U.code q y = Finsupp.single j 1 from hy,
      letter_single,letter_single,one_smul,one_smul,← word_append]
    rfl
  have e :
      taylor s (letter (U.strictFrameLetters31 V f (U.code p x)) *
        letter (U.strictFrameLetters31 V f (U.code q y))) =
      U.strictFrameLetters31 V f (U.code (p+q) (koszulSign k (p-1) • D.m rfl x y)) := by
    simpa only [U.strictFrameLetters_onCode31 V f, U.strictFrameDegree_code31 V f]
      using U.strictFrameDegree_mul31 V f (show p+q=p+q from rfl) x y
  rw [show U.code p x = Finsupp.single i 1 from hx,
    show U.code q y = Finsupp.single j 1 from hy,← ep] at e
  simpa only [diagonal_word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,taylor_word] using e

#print axioms strictFrameTaylor_coreOne31
#print axioms strictFrameTaylor_coreTwo31
end HigherReconstruction.Characteristic.Unfold.Presented
