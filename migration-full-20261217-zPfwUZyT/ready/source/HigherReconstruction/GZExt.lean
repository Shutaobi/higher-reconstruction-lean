import HigherReconstruction.GZAtom
import HigherReconstruction.GZRows

/-!
# A continuous derivation of the projected path product is determined on generators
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

open Path

def Leibniz (d : Module.End k (q.Miss e → k)) : Prop :=
  ∀ (n : ℤ) (x : q.Miss e → k),
    (∀ p, -(q.degMiss e p:ℤ) ≠ n → x p = 0) → ∀ y,
    d (prod q e x y) = prod q e (d x) y +
      Discrete.parity k n • prod q e x (d y)

theorem atom_eq (k : Type u) [Field k] (p : q.Miss e) :
    atom q e k p.val.start p.val.arrows = (fun y => if y = p then 1 else 0) := by
  funext y
  unfold atom
  by_cases h : y=p
  · subst y;simp
  · rw [if_neg _,if_neg h]
    rintro ⟨ha,hb⟩
    apply h
    apply Subtype.ext
    cases y with
    | mk y hy =>
      cases p with
      | mk p hp =>
        cases y;cases p
        simp only at ha hb
        subst_vars;rfl

theorem derivation_ext {d d' : Module.End k (q.Miss e → k)}
    (h : Rows d) (h' : Rows d') (g : Leibniz q e d) (g' : Leibniz q e d')
    (he : ∀ i : I, i ≠ e → d (atom q e k i []) = d' (atom q e k i []))
    (ha : ∀ a : J, survives q e a →
      d (atom q e k (q.src a) [a]) = d' (atom q e k (q.src a) [a])) :
    d = d' := by
  apply rows_ext h h'
  intro p
  rw [←atom_eq q e k p]
  obtain ⟨⟨i,s,hc⟩,hn⟩ := p
  change ¬Hit q e i s at hn
  change d (atom q e k i s) = d' (atom q e k i s)
  induction s generalizing i with
  | nil => exact he i (fun hi => hn (Or.inl hi))
  | cons a s ih =>
    have hs : survives q e a :=
      ⟨fun he => hn (Or.inl (hc.1.symm.trans he)),fun he => hn (Or.inr ⟨a,by simp,he⟩)⟩
    have ht := (miss_cut q e i (a::s) hn [a] s rfl).2
    have ha' : d (atom q e k i [a]) = d' (atom q e k i [a]) := hc.1 ▸ ha a hs
    rw [←atom_cons q e k i a s hc hn,
        g _ _ (atom_grade q e k i [a]),g' _ _ (atom_grade q e k i [a]),
        ha',ih (q.dst a) hc.2 ht]

theorem leibniz {V : Type u} [AddCommGroup V] [Module k V] {A : Discrete k V}
    {D : Pointed A} (M : Path.Model q e D) : Leibniz q e M.differential :=
  fun n x hx => M.leibniz ((M.deleted_grade x n).mpr hx)

#print axioms derivation_ext
#print axioms leibniz
end HigherReconstruction.PCDual.GZ
