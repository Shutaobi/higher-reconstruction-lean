import HigherReconstruction.HHBarLiftUnit
import HigherReconstruction.HHBarLiftTop

/-!
# §4: the gauge lifting invariant

Candidate carries only grading, normalization and unit laws. The defect
of the would-be A∞ map and the residual of its gauge comparison are
computed from the candidate rather than postulated. A model injective
on cohomology suffices for every obstruction to be closed.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}


structure Twisting (P : DGSide M Q) (c : ℤ) (N : Model k I R)
    (A₀ : Words k I →ₗ[k] P.Trunc c) : Prop where
  un : Unital N.u A₀
  gr : Pure P c N.g 1 A₀
  mc : A₀.comp N.b = -((P.truncD c).comp A₀) + quadratic N.g A₀

structure Candidate (P : DGSide M Q) (c : ℤ) (N : Model k I R) (D : Model k J S) where
  f : List I → Letters k J
  H : Words k I →ₗ[k] P.Trunc c
  z : f [] = 0
  g : Graded N.g D.g f
  u : Strict N.u D.u f
  zh : H (word []) = 0
  gh : Pure P c N.g 0 H
  kh : Kills N.u H


variable {D : Model k J S} {h : c ≤ 0}
  {A₀ : Words k I →ₗ[k] P.Trunc c} {V : Words k J →ₗ[k] P.Trunc c}
  {U : Letters k J →ₗ[k] P.Trunc c}
  (m : N.d₁ = 0) (ta : Twisting P c N A₀) (model : P.IsTruncationModel h D V U)
  (a : Candidate P c N D)


include model in
theorem target_twist : Twisting P c D V := by
  obtain ⟨_,_,z,g,o,s,_,e,_,_⟩ := model
  exact ⟨⟨z,o,s⟩,g,e⟩

namespace Candidate

abbrev gap (A₀ : Words k I →ₗ[k] P.Trunc c) (V : Words k J →ₗ[k] P.Trunc c) :=
  residual N (P.truncD c) A₀ (V.comp (expand a.f)) a.H

abbrev err := defect (expand a.f) N.b D.b

include model in
theorem pull_pure : Pure P c N.g 1 (V.comp (expand a.f)) :=
  fun w => pure_vec P c D.g V (target_twist model).gr (expand_word_grade a.f N.g D.g a.g w)

include ta model in
theorem gap_grade : Pure P c N.g 1 (a.gap A₀ V) :=
  pure_residual P c _ _ _ N ta.gr (pull_pure model a) a.gh

include ta model in
theorem gap_norm : Kills N.u (a.gap A₀ V) :=
  residual_kills _ ta.un (unital_pull a.u (target_twist model).un) a.kh

include ta model in
theorem gap_nil : a.gap A₀ V (word []) = 0 := by
  have u := (unital_pull a.u (target_twist model).un).nil
  simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,conv_word,splits,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u,ta.un.nil,a.zh,
    LinearMap.mul_apply',mul_zero]
  simp [LinearMap.comp_apply,a.zh,b_empty]

include m ta model in
theorem new_cycle (w : List I) (vl : Fil w.length (a.gap A₀ V)) (ve : Fil w.length a.err) :
    a.err (word w) = 0 ∧ P.truncD c (a.gap A₀ V (word w)) = 0 := by
  have vc : Fil w.length (V.comp a.err) := by
    intro v hv
    rw [LinearMap.comp_apply,ve v hv,map_zero]
  have eq := bianchi_top m ta.mc (twist_defect _ a.g V (target_twist model).mc)
    (pull_pure model a) a.gh ta.un.nil (unital_pull a.u (target_twist model).un).nil
    a.zh w vl vc
  change P.truncD c (a.gap A₀ V (word w)) = -(V (a.err (word w))) at eq
  obtain ⟨x,hx⟩ := bad_letter a.g w ve
  change a.err (word w) = letter x at hx
  have q := model_quasi h model
  obtain ⟨_,_,_,_,_,_,_,_,hu,_⟩ := model
  rw [hx,hu] at eq
  have z := ((Unary.minimal_iff rfl).mp q).1 x (-(a.gap A₀ V (word w))) (by
    rw [map_neg,eq,neg_neg])
  rw [z,map_zero,neg_zero] at eq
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
    P.truncD c (a.gap A₀ V (word w)) = 0 :=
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
end Candidate
end HigherReconstruction.HHBarMap.DGSide.Lift

