import HigherReconstruction.PaperJoins.Sec053OriginalLHLiteralWindowRows

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- The three even letters of the actual minimal model, read in Q's own first
good quotient. The first term is F₁(m₃ˢ); the next two terms use the same F₂.
There is no hypothesis about an independent Postnikov comparison. -/
theorem originalLHThreeEvenWindowTaylor53 (a b c : F.frame.I)
    (ha : F.frame.wt a = -1) (hb : F.frame.wt b = -1) (hc : F.frame.wt c = -1) :
    originalWindowRows53 W F (letter (F.m [a,b,c])) +
      originalWindowRows53 W F (letter (F.m [a,b]) * word [c]) -
      originalWindowRows53 W F (word [a] * letter (F.m [b,c])) =
    -(originalWindowRows53 W F (word [a]) * originalWindowRows53 W F (word [b,c])) +
      originalWindowRows53 W F (word [a,b]) * originalWindowRows53 W F (word [c]) := by
  classical
  let R := originalWindowRows53 W F
  let M := originalPeifferMinimal51 W F
  have T := originalWindowRows_taylor53 W F
  have nilR : R (word []) = 0 := T.empty
  have h₃ := T.grade [a,b,c]
  change R (word [a,b,c]) ∈ (window W).W (degree F.frame.wt [a,b,c] + 1) at h₃
  have deg₃ : degree F.frame.wt [a,b,c] + 1 = -2 := by
    simp [degree,ha,hb,hc]
  rw [deg₃, show (window W).W (-2) = ⊥ from
    (full W).window_below (-1) (-2) (by decide)] at h₃
  have zero₃ : R (word [a,b,c]) = 0 := h₃
  have s₀ : koszulSign k (degree F.frame.wt ([] : List F.frame.I)) = 1 := by
    norm_num [degree,koszulSign]
  have s₁ : koszulSign k (degree F.frame.wt [a]) = -1 := by
    norm_num [degree,ha,koszulSign]
  have s₂ : koszulSign k (degree F.frame.wt [a,b]) = 1 := by
    norm_num [degree,ha,hb,koszulSign]
  have sites : insertionSites [a,b,c] =
      [([], [a], [b,c]), ([], [a,b], [c]), ([], [a,b,c], []),
       ([a], [b], [c]), ([a], [b,c], []), ([a,b], [c], [])] := rfl
  have left : M.b (word [a,b,c]) =
      letter (F.m [a,b,c]) + letter (F.m [a,b]) * word [c] -
        word [a] * letter (F.m [b,c]) := by
    change insertionBar F.frame.wt F.m (word [a,b,c]) = _
    rw [insertionBar_word,sites]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have word0 : (word ([] : List F.frame.I) : Words k F.frame.I) = 1 := rfl
    simp [insertAt,F.minimal.unary,s₀,s₁,word0]
    abel
  have cuts : splits [a,b,c] =
      [([], [a,b,c]), ([a], [b,c]), ([a,b], [c]), ([a,b,c], [])] := rfl
  have right : DGSide.quadratic F.frame.wt R (word [a,b,c]) =
      -(R (word [a]) * R (word [b,c])) + R (word [a,b]) * R (word [c]) := by
    rw [DGSide.quadratic_word,cuts]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    simp [nilR,s₁,s₂]
  have eq := LinearMap.congr_fun T.chain (word [a,b,c])
  change R (M.b (word [a,b,c])) =
    -((window W).d (R (word [a,b,c]))) + DGSide.quadratic F.frame.wt R (word [a,b,c]) at eq
  rw [left,map_sub,map_add,zero₃,map_zero,neg_zero,zero_add,right] at eq
  exact eq

#print axioms originalLHThreeEvenWindowTaylor53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
