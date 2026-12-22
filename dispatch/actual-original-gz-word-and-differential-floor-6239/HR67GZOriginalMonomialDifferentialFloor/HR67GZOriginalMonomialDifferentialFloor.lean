import HigherReconstruction.HR67GZOriginalWordLengthFloor
import HigherReconstruction.HR67GZOriginalGeneratorLengthFloor

/-! The actual differential raises the length floor on each composable
basis word. The cohomological degree enters only in the Koszul sign;
the length estimates are read from the original literal cuts. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} [Fintype J] {W : Series k J}

private theorem originalMarkedGamma_cons_d (G : Gamma q W)
    (v : I) (a : Letter I J) (w : List (Letter I J)) (hw : (gamma q).Composable v (a::w)) :
    G.gr.d (atom v (a::w)) =
      prod (G.gr.d (atom v [a])) (atom ((gamma q).dst a) w) +
        Discrete.parity k (-(wordDegree (gamma q) [a] : ℤ)) •
          prod (atom v [a]) (G.gr.d (atom ((gamma q).dst a) w)) := by
  have hmul : G.ambient.mul (atom v [a]) (atom ((gamma q).dst a) w) = atom v (a::w) :=
    (G.product _ _).trans (atom_cons v a w hw)
  have hg : atom (k:=k) (q:=gamma q) v [a] ∈ G.gr.C (-(wordDegree (gamma q) [a] : ℤ)) :=
    (G.degree _ _).mpr (atom_grade (k:=k) (q:=gamma q) v [a])
  have hd := G.ambient.deriv hg (atom ((gamma q).dst a) w)
  rw [hmul] at hd
  have hm (x y : (gamma q).Path → k) : G.ambient.mul x y = prod x y := G.product x y
  simpa only [hm] using hd

theorem originalMarkedGamma_atom_d_floor (G : Gamma q W)
    (v : I) (w : List (Letter I J)) (hw : (gamma q).Composable v w) :
    OriginalLengthFloor (w.length + 1) (G.gr.d (atom v w)) := by
  induction w generalizing v with
  | nil =>
    intro p _
    rw [← monomial_atom]
    exact congrFun (G.d_vertex v) p
  | cons a w ih =>
    rw [originalMarkedGamma_cons_d G v a w hw]
    intro p hp
    have hA : OriginalLengthFloor 2 (G.gr.d (atom v [a])) := by
      intro z hz
      rw [← hw.1]
      exact originalMarkedGamma_letter_d_zero_below_two G a z hz
    have hB : OriginalLengthFloor w.length (atom (k:=k) (q:=gamma q) ((gamma q).dst a) w) :=
      originalLengthFloor_atom ((gamma q).dst a) w
    have hC : OriginalLengthFloor 1 (atom (k:=k) (q:=gamma q) v [a]) :=
      originalLengthFloor_atom v [a]
    have hD := ih ((gamma q).dst a) hw.2
    have hpL : p.arrows.length < 2 + w.length := by
      simp only [List.length_cons] at hp
      omega
    have hpR : p.arrows.length < 1 + (w.length + 1) := by
      simp only [List.length_cons] at hp
      omega
    have hL := originalLengthFloor_prod hA hB p hpL
    have hR := originalLengthFloor_prod hC hD p hpR
    simp only [Pi.add_apply, Pi.smul_apply, hL, hR, smul_zero, add_zero]

/-- The same bound on the actual one-coordinate input column used by
the transpose of the original continuous coefficient differential. -/
theorem originalMarkedGamma_path_column_d_floor (G : Gamma q W)
    (w p : (gamma q).Path) (hp : p.arrows.length < w.arrows.length + 1) :
    G.gr.d (Pi.single w (1 : k)) p = 0 := by
  rw [← atom_path w]
  exact originalMarkedGamma_atom_d_floor G w.start w.arrows w.valid p hp

#print axioms originalMarkedGamma_atom_d_floor
#print axioms originalMarkedGamma_path_column_d_floor
end HigherReconstruction.PCDual.GZ.Literal
end
