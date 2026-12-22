import HigherReconstruction.DiagonalEnrichedExternal

/-! # The actual sequence underlying a strict diagram of dg modules -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Diagram
variable (D : Diagram M)


def advance (X : Q.Obj) (i j : ℕ) (h : i ≤ j) :
    Chain ((D.stage i).c X) ((D.stage j).c X) :=
  Nat.leRec (motive:=fun j _ => Chain ((D.stage i).c X) ((D.stage j).c X))
    (Chain.id _) (fun {k} _ f => ((D.up k).atObj X).comp f) h

theorem advance_self (X : Q.Obj) (i : ℕ) :
    D.advance X i i le_rfl = Chain.id _ := by
  unfold advance
  rw [Nat.leRec_self]

theorem advance_succ (X : Q.Obj) (i j : ℕ) (h : i ≤ j) :
    D.advance X i (j+1) (Nat.le_succ_of_le h) =
      ((D.up j).atObj X).comp (D.advance X i j h) := by
  unfold advance
  rw [Nat.leRec_succ _ _ h]

def seq (X : Q.Obj) : Seq.{u,v} Λ where
  stage i := (D.stage i).c X
  move := D.advance X
  refl i n x := by rw [advance_self];rfl
  trans i j k h g n x := by
    induction g using Nat.leRec with
    | refl => rw [advance_self]; rfl
    | @le_succ_of_le k g ih =>
      rw [advance_succ D X _ _ g,advance_succ D X _ _ (h.trans g)]
      exact congrArg (((D.up k).atObj X).app n) ih

theorem seq_step (X : Q.Obj) (i : ℕ) (n : ℤ) (x : ((D.stage i).c X).X n) :
    ((D.seq X).move i (i+1) (Nat.le_succ i)).app n x = ((D.up i).atObj X).app n x := by
  change (D.advance X i (i+1) _).app n x = _
  rw [advance_succ D X i i le_rfl,advance_self]
  rfl

def proj (X : Q.Obj) : Projection (D.seq X) (M.c X) where
  leg i := (D.leg i).atObj X
  compatible i j h n x := by
    change ((D.leg j).atObj X).app n ((D.advance X i j h).app n x) = _
    induction h using Nat.leRec with
    | refl => rw [advance_self]; rfl
    | @le_succ_of_le j h ih =>
      rw [advance_succ D X i j h]
      exact (D.compatible X j n _).trans ih

#print axioms seq
#print axioms proj
end Diagram
end
end HigherReconstruction.DiagonalEnriched
