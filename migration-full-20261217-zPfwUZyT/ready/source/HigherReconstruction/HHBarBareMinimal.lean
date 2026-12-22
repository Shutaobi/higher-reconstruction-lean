import HigherReconstruction.HHBarBareCoordinates

/-!
# §4: compare two minimal domains over one arbitrary dg algebra

The signed gauge equation implies the A∞ map equation, via
primitivity of the first nonzero defect and reflection of boundaries.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}


structure Trial (X : AlgebraDG k) (N : Model k I R) (D : Model k J S) where
  f : List I → Letters k J
  H : Words k I →ₗ[k] X.T
  z : f [] = 0
  g : Graded N.g D.g f
  u : Strict N.u D.u f
  zh : H (word []) = 0
  gh : Weight X N.g 0 H
  kh : Kills N.u H


variable {A₀ : Words k I →ₗ[k] X.T} {V : Words k J →ₗ[k] X.T}
  (m : N.d₁ = 0) (ta : Taylor N X.W X.d A₀) (model : Presentation X D V)
  (a : Trial X N D)


namespace Trial

abbrev gap (A₀ : Words k I →ₗ[k] X.T) (V : Words k J →ₗ[k] X.T) :=
  residual N (X.d) A₀ (V.comp (expand a.f)) a.H

abbrev err := defect (expand a.f) N.b D.b

include model in
theorem pull_pure : Weight X N.g 1 (V.comp (expand a.f)) :=
  fun w => weight_vec X D.g V model.t.grade (expand_word_grade a.f N.g D.g a.g w)

include ta model in
theorem gap_grade : Weight X N.g 1 (a.gap A₀ V) :=
  weight_residual X _ _ _ N ta.grade (pull_pure model a) a.gh

include ta model in
theorem gap_norm : Kills N.u (a.gap A₀ V) :=
  residual_kills _ (unital_of_taylor ta) (unital_pull a.u (unital_of_taylor model.t)) a.kh

include ta model in
theorem gap_nil : a.gap A₀ V (word []) = 0 := by
  have u := (unital_pull a.u (unital_of_taylor model.t)).nil
  simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,conv_word,splits,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u,ta.empty,a.zh,
    LinearMap.mul_apply',mul_zero]
  simp [LinearMap.comp_apply,a.zh,b_empty]

include m ta model in
theorem new_cycle (w : List I) (vl : Fil w.length (a.gap A₀ V)) (ve : Fil w.length a.err) :
    a.err (word w) = 0 ∧ X.d (a.gap A₀ V (word w)) = 0 := by
  have vc : Fil w.length (V.comp a.err) := by
    intro v hv
    rw [LinearMap.comp_apply,ve v hv,map_zero]
  have eq := top_bianchi m ta.chain (twist_defect _ a.g V model.t.chain)
    (pull_pure model a) a.gh ta.empty (unital_pull a.u (unital_of_taylor model.t)).nil
    a.zh w vl vc
  change X.d (a.gap A₀ V (word w)) = -(V (a.err (word w))) at eq
  obtain ⟨x,hx⟩ := bad_letter a.g w ve
  change a.err (word w) = letter x at hx
  rw [hx] at eq
  have z := model_reflect model x (-(a.gap A₀ V (word w))) (by rw [map_neg,eq,neg_neg])
  rw [z,map_zero,map_zero,neg_zero] at eq
  exact ⟨by rw [hx,z,map_zero],eq⟩

include m ta model in
theorem through {n : ℕ} (vl : Fil n (a.gap A₀ V)) : Fil (n+1) a.err := by
  have aux : ∀ j : ℕ, j ≤ n + 1 → Fil j a.err := by
    intro j
    induction j with
    | zero => intro _ _ hx; omega
    | succ j ih =>
      intro hj w hw
      exact (new_cycle m ta model a w (vl.mono (by omega))
        ((ih (by omega)).mono (by omega))).1
  exact aux _ le_rfl

include m ta model in
theorem closed (w : List I) (vl : Fil w.length (a.gap A₀ V)) :
    X.d (a.gap A₀ V (word w)) = 0 :=
  (new_cycle m ta model a w vl ((through m ta model a vl).mono (by omega))).2

include m ta model in
theorem chain (gap_zero : a.gap A₀ V = 0) :
    D.b.comp (expand a.f) = (expand a.f).comp N.b := by
  apply sub_eq_zero.mp
  apply ext_word
  intro w
  have vl : Fil w.length (a.gap A₀ V) := by rw [gap_zero]; intro v hv; rfl
  exact through m ta model a vl w (Nat.lt_succ_self _)

#print axioms gap_norm
#print axioms through
#print axioms closed
#print axioms chain
end Trial
end HigherReconstruction.HHPrimitive.COS.Back

