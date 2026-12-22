import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorStagePair31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalStageSum31

/-! Exterior Leibniz on the entire original bounded convolution,
not merely an arity cut. The two genuine zero endpoints are
removed only after the two Fin pairings have been made. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move)
open BoundedSingularExterior (exteriorStage)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupStage_exterior_leibniz_apply31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s)
    (i : ℤ) (x : stage k (A.term i) n) :
    exteriorStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) n i x =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalRightDegree31 r s))
      (boundedCupStage31 k r (s+1) t uₒ a (exteriorStage k s uₒ b) n i x) +
    exteriorSign k s •
      move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalLeftDegree31 r s))
        (boundedCupStage31 k (r+1) s t uₒ (exteriorStage k r t a) b n i x) := by
  cases n with
  | zero =>
    have hf : cupCutAtArity31 k r (s+1) t uₒ 0 a (exteriorStage k s uₒ b) i 0 = 0 :=
      cupCutAtArity_exterior_second_last31 k r s t uₒ 0 a b i
    have hg := cupCutAtArity_exterior_first_zero31 k r s t uₒ 0 a b i
    have hfr : boundedCupStage31 k r (s+1) t uₒ a (exteriorStage k s uₒ b) 0 i = 0 := by
      change (∑ j : Fin 1, cupCutAtArity31 k r (s+1) t uₒ 0 a (exteriorStage k s uₒ b) i j) = _
      rw [Fin.sum_univ_one]
      exact hf
    have hgr : boundedCupStage31 k (r+1) s t uₒ (exteriorStage k r t a) b 0 i = 0 := by
      change (∑ j : Fin 1, cupCutAtArity31 k (r+1) s t uₒ 0 (exteriorStage k r t a) b i j) = _
      rw [Fin.sum_univ_one]
      exact hg
    change (0 : stage k (C.term (idx ((r+s)+1) 0 (t+uₒ) i)) (t+uₒ)) = _
    simp only [hfr,hgr,LinearMap.zero_apply,map_zero,smul_zero,add_zero]
  | succ n =>
    let T := t+uₒ
    let er := congrArg (fun q : ℤ => idx q (n+1) T i) (cupInternalRightDegree31 r s)
    let el := congrArg (fun q : ℤ => idx q (n+1) T i) (cupInternalLeftDegree31 r s)
    let f (j : Fin ((n+1)+1)) := move k C T er
      (cupCutAtArity31 k r (s+1) t uₒ (n+1) a (exteriorStage k s uₒ b) i j x)
    let g (j : Fin ((n+1)+1)) := exteriorSign k s • move k C T el
      (cupCutAtArity31 k (r+1) s t uₒ (n+1) (exteriorStage k r t a) b i j x)
    have hf : move k C T er (boundedCupStage31 k r (s+1) t uₒ a (exteriorStage k s uₒ b) (n+1) i x) =
        ∑ j : Fin ((n+1)+1), f j := by
      simp only [boundedCupStage31,LinearMap.sum_apply,map_sum,f]
    have hg : exteriorSign k s • move k C T el
          (boundedCupStage31 k (r+1) s t uₒ (exteriorStage k r t a) b (n+1) i x) =
        ∑ j : Fin ((n+1)+1), g j := by
      simp only [boundedCupStage31,LinearMap.sum_apply,map_sum,Finset.smul_sum,g]
    have h₀ : f (Fin.last (n+1)) = 0 := by
      simp only [f,cupCutAtArity_exterior_second_last31,LinearMap.zero_apply,map_zero]
    have h₁ : g 0 = 0 := by
      simp only [g,cupCutAtArity_exterior_first_zero31,LinearMap.zero_apply,map_zero,smul_zero]
    calc
      _ = ∑ j : Fin (n+1), exteriorCupRowAt31 k (r+s) n T i
          (cupCutAtArity31 k r s t uₒ n a b i j) x := by
        change exteriorCupRowAt31 k (r+s) n T i
          (∑ j : Fin (n+1), cupCutAtArity31 k r s t uₒ n a b i j) x = _
        simp only [exteriorCupRowAt31,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,
          LinearMap.sum_apply,Finset.smul_sum]
      _ = (∑ j : Fin ((n+1)+1), f j) + (∑ j : Fin ((n+1)+1), g j) := by
        rw [Fin.sum_univ_castSucc f,Fin.sum_univ_succ g,h₀,h₁,add_zero,zero_add,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => cupCutAtArity_exterior_pair31 k r s t uₒ n a b i j x)
      _ = _ := (congrArg₂ (· + ·) hf hg).symm

theorem boundedCupStage_exterior_leibniz31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    exteriorStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) =
    cast (congrArg (Carrier k A C (t+uₒ)) (cupInternalRightDegree31 r s))
      (boundedCupStage31 k r (s+1) t uₒ a (exteriorStage k s uₒ b)) +
    exteriorSign k s •
      cast (congrArg (Carrier k A C (t+uₒ)) (cupInternalLeftDegree31 r s))
        (boundedCupStage31 k (r+1) s t uₒ (exteriorStage k r t a) b) := by
  funext n i
  apply LinearMap.ext
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply]
  have hr := carrier_degree_cast_apply31 k (A:=A) (C:=C) (cupInternalRightDegree31 r s)
    (t+uₒ) n (boundedCupStage31 k r (s+1) t uₒ a (exteriorStage k s uₒ b)) i x
  have hl := carrier_degree_cast_apply31 k (A:=A) (C:=C) (cupInternalLeftDegree31 r s)
    (t+uₒ) n (boundedCupStage31 k (r+1) s t uₒ (exteriorStage k r t a) b) i x
  exact (boundedCupStage_exterior_leibniz_apply31 k r s t uₒ n a b i x).trans
    (congrArg₂ (· + ·) hr.symm (congrArg (fun z => exteriorSign k s • z) hl.symm))

#print axioms boundedCupStage_exterior_leibniz_apply31
#print axioms boundedCupStage_exterior_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
