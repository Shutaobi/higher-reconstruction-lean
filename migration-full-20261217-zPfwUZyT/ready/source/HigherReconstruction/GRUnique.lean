import HigherReconstruction.GRGenerate

/-!
# Unique dg algebra realization on a fixed Ginzburg path product
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
namespace Gamma
variable {q} [Fintype J] {W U : Series k J} (G : Gamma q W) (H : Gamma q U)

theorem single_grade (i : I) (w : List (Letter I J)) :
    monomial (gamma q) k i w ∈ G.gr.C (-(wordDegree (gamma q) w:ℤ)) := by
  apply (G.degree _ _).mpr
  intro p hp
  apply if_neg
  intro h
  exact hp (congrArg (fun s => -(wordDegree (gamma q) s:ℤ)) h.2)

theorem diff_letter (h : Same W U) (x : Letter I J) :
    G.gr.d (monomial (gamma q) k ((gamma q).src x) [x]) =
    H.gr.d (monomial (gamma q) k ((gamma q).src x) [x]) := by
  rcases x with (a|a)|i
  · exact (G.d_original a).trans (H.d_original a).symm
  · exact (G.d_reverse a).trans ((h.gradient q a).trans (H.d_reverse a).symm)
  · exact (G.d_time i).trans (H.d_time i).symm

theorem diff_product (i : I) (x : Letter I J)
    (s : List (Letter I J)) (hc : (gamma q).Composable i (x::s)) :
    G.gr.d (monomial (gamma q) k i (x::s)) =
      convolution (gamma q) (G.gr.d (monomial (gamma q) k i [x]))
        (monomial (gamma q) k ((gamma q).dst x) s) +
      Discrete.parity k (-(wordDegree (gamma q) [x]:ℤ)) •
        convolution (gamma q) (monomial (gamma q) k i [x])
          (G.gr.d (monomial (gamma q) k ((gamma q).dst x) s)) := by
  rw [←monomial_cons _ _ _ _ _ hc,←G.product,G.ambient.deriv (G.single_grade i [x])]
  simp only [G.product]

theorem diff_eq (h : Same W U) : G.gr.d = H.gr.d := by
  apply rows_ext G.continuous H.continuous
  intro p
  rw [←monomial_delta _ _ p]
  obtain ⟨i,s,hc⟩ := p
  change G.gr.d (monomial (gamma q) k i s) = H.gr.d (monomial (gamma q) k i s)
  induction s generalizing i with
  | nil => exact (G.d_vertex i).trans (H.d_vertex i).symm
  | cons x s ih =>
    have hx : G.gr.d (monomial (gamma q) k i [x]) =
        H.gr.d (monomial (gamma q) k i [x]) := hc.1 ▸ G.diff_letter H h x
    rw [G.diff_product _ _ _ hc,H.diff_product _ _ _ hc,hx,ih _ hc.2]

theorem grade_eq (h : Same W U) : G.gr = H.gr := by
  have hc : G.gr.C = H.gr.C := by
    funext n
    apply Submodule.ext
    intro x
    exact (G.degree x n).trans (H.degree x n).symm
  have hd := G.diff_eq H h
  cases G with
  | mk g _ _ _ _ _ _ _ _ _ _ =>
    cases H with
    | mk g' _ _ _ _ _ _ _ _ _ _ =>
      cases g;cases g'
      simp only at hc hd
      subst_vars;rfl

theorem unique (G H : Gamma q W) : G = H := by
  have he := G.grade_eq H (fun _ => rfl)
  have hu : G.ambient.unit = H.ambient.unit :=
    funext fun p => (G.one p).trans (H.one p).symm
  have hm : G.ambient.mul = H.ambient.mul :=
    LinearMap.ext fun x => LinearMap.ext fun y => (G.product x y).trans (H.product x y).symm
  cases G with
  | mk g r _ _ _ _ _ _ _ _ _ =>
    cases H with
    | mk h s _ _ _ _ _ _ _ _ _ =>
      simp only at he hu hm
      subst h
      cases r;cases s
      simp only at hu hm
      subst_vars;rfl

#print axioms diff_eq
#print axioms unique
end Gamma
end HigherReconstruction.PCDual.GZ
