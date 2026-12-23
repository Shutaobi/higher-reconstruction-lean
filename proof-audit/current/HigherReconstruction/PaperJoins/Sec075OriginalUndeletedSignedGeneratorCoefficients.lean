import HigherReconstruction.PaperJoins.Sec075OriginalUndeletedGradedPathCuts
import HigherReconstruction.GRRead
import HigherReconstruction.GZValues

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalOneVertex
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.Moser
open Ordinary Jacobi
open scoped Classical

universe u
variable {k I J A : Type u} [Field k] [Fintype J] [Ring A] [Algebra k A] [IsLocalRing A]
    {q : GradedQuiver I J} {W : Series k J}
    (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)

private theorem tagged_read {T : Type u} (i : T → Letter I J)
    (j : T → Letter PUnit.{u+1} J) (hi : Function.Injective i) (hj : Function.Injective j)
    (c : ∀ a, letters G φ (i a) = j a) (w : List (Letter I J)) (F : List T → k) :
    read j F (w.map (letters G φ)) = read i F w :=
  read_naturality j i id (letters G φ) hj hi c
    (fun x y h => ⟨x,(letters G φ).injective ((c x).trans h)⟩)
    w F F (by intro v; simp)

theorem gradient_forward (a : J) (p : (gamma q).Path) :
    gradient q W a p = gradient (bouquet J) W a (paths G φ p) := by
  unfold gradient
  rw [if_pos (Gamma.single G φ p.start (q.dst a)),
    if_pos (show (paths G φ p).start = (bouquet J).dst a from Subsingleton.elim _ _)]
  exact (tagged_read G φ (original : J → Letter I J) (original : J → Letter PUnit.{u+1} J)
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
    (fun _ => rfl) p.arrows (fun w => dCyc (fun _ => 1) a W w.length w)).symm

private theorem moment_forward (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (s : Finset J) (v : I) :
    moment q k v s = moment (bouquet J) k PUnit.unit s := by
  unfold moment
  apply Finset.sum_congr rfl
  intro a _
  have hs : q.src a = v := Gamma.single G φ _ _
  have ht : q.dst a = v := Gamma.single G φ _ _
  have bs : (bouquet J).src a = PUnit.unit := rfl
  have bt : (bouquet J).dst a = PUnit.unit := rfl
  unfold momentTerm
  simp_all

theorem bracket_forward (s : Finset J) (v : I) (p : (gamma q).Path) :
    bracket q k s v p = bracket (bouquet J) k s PUnit.unit (paths G φ p) := by
  unfold bracket
  rw [if_pos (Gamma.single G φ p.start v),
    if_pos (show (paths G φ p).start = PUnit.unit from Subsingleton.elim _ _), moment_forward G φ s v]
  refine (tagged_read G φ (double : (J ⊕ J) → Letter I J)
    (double : (J ⊕ J) → Letter PUnit.{u+1} J) (fun _ _ h => Sum.inl.inj h)
    (fun _ _ h => Sum.inl.inj h) (fun _ => rfl) p.arrows (moment (bouquet J) k PUnit.unit s)).symm.trans ?_
  exact congrArg
    (fun D : DecidableEq PUnit.{u+1} =>
      read (double : (J ⊕ J) → Letter PUnit.{u+1} J)
        (@moment J PUnit.{u+1} (bouquet J) D k _ PUnit.unit s)
        (p.arrows.map (letters G φ)))
    (show (instDecidableEqPUnit : DecidableEq PUnit.{u+1}) =
      (fun a b => Classical.propDecidable (a = b)) from Subsingleton.elim _ _)

theorem reverse_d_at (a : J) (p : (gamma q).Path) :
    G.gr.d (monomial (gamma q) k (q.dst a) [reverse a]) p =
      gradient (bouquet J) W a (paths G φ p) :=
  (congrFun (G.d_reverse a) p).trans (gradient_forward G φ a p)

theorem time_d_at (v : I) (p : (gamma q).Path) :
    G.gr.d (monomial (gamma q) k v [time v]) p =
      bracket (bouquet J) k Finset.univ PUnit.unit (paths G φ p) :=
  (congrFun (G.d_time v) p).trans (bracket_forward G φ Finset.univ v p)

#print axioms gradient_forward
#print axioms bracket_forward
#print axioms reverse_d_at
#print axioms time_d_at
end HigherReconstruction.PCDual.GZ.OriginalOneVertex
end