import HigherReconstruction.DiagonalWalkFiniteMatrixEvalPrefix31

/-! On an actual composable sequence of literal matrix entries, the
extension evaluates the original word; incorrect endpoints vanish.
This is a readback of the genuine finite sum, not a postulated map. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z o j : S} {r p n : ℤ}
set_option maxHeartbeats 1450000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 145000
local notation "B" => (Table.single (matrixAlgebra31 L))

omit [Fintype S] [DecidableEq S] in
theorem append_end_nil31 (a : Walk L x y) : a.append (.nil x) = a := by
  induction a with
  | nil => rfl
  | cons b a ih => exact congrArg (Walk.cons b) ih

theorem matrixEval31_glyph {f : TermsAt L r} (hf : Multilinear f) (a : Walk L o y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+(matrixWalk31 a).deg+r=n),
      matrixEval31 (x:=x) f v (matrixWalk31 a) h = if e : x=o then
        e.symm ▸ (show (L.hom o z).X n from
          f (n:=n) (v.append a) (by rw [deg_append,←matrixWalk31_deg a]; exact h))
        else 0 := by
  induction a with
  | nil =>
      intro z v h
      change matrixEval31 (x:=x) f v (.nil ()) h = _
      rw [matrixEval31_nil]
      apply congrArg (fun Z : (L.hom o z).X n => if e : x=o then e.symm ▸ Z else (0 : (L.hom x z).X n))
      exact term_congr f (append_end_nil31 v).symm
  | @cons y t p b a ih =>
      intro z v h
      let w := matrixWalk31 a
      let V (m : S) := v.append (.cons (matrixSlot31 L y t p b m t) (.nil m))
      have h' : v.deg+(p-1+w.deg)+r=n := h
      change matrixEval31 (x:=x) f v (.cons (matrixSlot31 L y t p b) w) h' = _
      rw [matrixEval31_cons,Finset.sum_eq_single y]
      · let vy := v.append (.cons b (.nil y))
        have ey : vy.deg+w.deg+r=n := by
          dsimp [vy]
          rw [deg_append,deg_cons,deg_nil]
          omega
        have hy : V y = vy := congrArg (fun b' => v.append (.cons b' (.nil y)))
          (matrixSlot31_self L y t p b)
        have ee : (vy.append a) = v.append (.cons b a) :=
          append_assoc31 a (.cons b (.nil y)) v
        calc
          _ = matrixEval31 (x:=x) f vy w ey := matrixEval31_prefix_eq f w hy
          _ = _ := (ih vy ey).trans (congrArg
            (fun Z : (L.hom o z).X n => if e : x=o then e.symm ▸ Z else (0 : (L.hom x z).X n)) (term_congr f ee))
      · intro m _ hm
        have he : (v.deg+(p-1+(nil (L:=L) m).deg))+w.deg+r=n := by rw [deg_nil]; omega
        obtain ⟨F,hF⟩ := matrixEval31_vary_prefix (x:=x) hf v w (.nil m) he
        calc
          _ = F (matrixSlot31 L y t p b m t) := hF _
          _ = 0 := by rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hm,map_zero]
      · simp

theorem matrixEval31_glyph_wrong_target {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L j z) (b : (L.hom y o).X p) (a : Walk L x y) (s : S)
    (h : v.deg+(matrixWalk31 (.cons b a)).deg+r=n) (hj : j≠o) :
    matrixEval31 (x:=s) f v (matrixWalk31 (.cons b a)) h = 0 := by
  let w := matrixWalk31 a
  have h' : v.deg+(p-1+w.deg)+r=n := h
  change matrixEval31 (x:=s) f v (.cons (matrixSlot31 L y o p b) w) h' = 0
  rw [matrixEval31_cons]
  apply Finset.sum_eq_zero
  intro m _
  have h₀ : (v.deg+(p-1+(nil (L:=L) m).deg))+w.deg+r=n := by rw [deg_nil]; omega
  obtain ⟨F,hF⟩ := matrixEval31_vary_prefix (x:=s) hf v w (.nil m) h₀
  calc
    _ = F (matrixSlot31 L y o p b m j) := hF _
    _ = 0 := by rw [matrixSlot31_elseRight L _ _ _ _ _ _ hj,map_zero]

theorem matrixExtend31_glyph_cons {f : TermsAt L r} (hf : Multilinear f)
    (b : (L.hom y z).X p) (a : Walk L x y) (h : (matrixWalk31 (.cons b a)).deg+r=n) :
    matrixExtendTerms31 f (matrixWalk31 (.cons b a)) h =
      matrixSlot31 L x z n (f (n:=n) (.cons b a) (by rw [←matrixWalk31_deg]; exact h)) := by
  funext d c
  have h₀ : (nil (L:=L) c).deg+(matrixWalk31 (.cons b a)).deg+r=n := by rw [deg_nil,zero_add]; exact h
  change matrixEval31 (x:=d) f (.nil c) (matrixWalk31 (.cons b a)) h₀ = _
  by_cases hc : c=z
  · subst c
    rw [matrixEval31_glyph hf]
    by_cases hd : d=x
    · subst d
      rw [dif_pos rfl,matrixSlot31_self]
      rfl
    · rw [dif_neg hd,matrixSlot31_elseLeft L _ _ _ _ _ _ hd]
  · rw [matrixEval31_glyph_wrong_target hf (.nil c) b a d h₀ hc,
      matrixSlot31_elseRight L _ _ _ _ _ _ hc]

#print axioms append_end_nil31
#print axioms matrixEval31_glyph
#print axioms matrixEval31_glyph_wrong_target
#print axioms matrixExtend31_glyph_cons
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
