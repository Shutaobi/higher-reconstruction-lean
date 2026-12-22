import HigherReconstruction.DiagonalDiagramSum

/-!
# The enriched Hom out of a countable coproduct is the unrestricted product

The inverse uses direct-sum elimination in each degree. Right linearity
is checked for arbitrary homogeneous arrows with no closure assumption.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Diagram
variable (D : Diagram M)

variable (J : ModuleR Q)

def sections : Chain (maps D.coproduct J) (D.inverse J).sections where
  app n := LinearMap.pi (fun i => (before (D.inject i) J).app n)
  comm n x := funext fun i => (before (D.inject i) J).comm n x

theorem sections_apply (z : (maps D.coproduct J).X n) (i : ℕ) (X : Q.Obj)
    (e : n+q=t) (x : (D.seq X).part q i) :
    ((D.sections J).app n z i).val X q t ⟨e⟩ x =
      z.val X q t ⟨e⟩ ((D.seq X).ins q i x) := rfl

def onSum (z : (D.inverse J).sections.X n) (X : Q.Obj) (q t : ℤ) (e : n+q=t) :
    (D.seq X).DS q →ₗ[Λ] (J.c X).X t :=
  DirectSum.toModule _ _ _ (fun i => (z i).val X q t ⟨e⟩)

theorem onSum_ins (z : (D.inverse J).sections.X n) (X : Q.Obj) (e : n+q=t) (i : ℕ)
    (x : (D.seq X).part q i) :
    D.onSum J z X q t e ((D.seq X).ins q i x) = (z i).val X q t ⟨e⟩ x := by
  rw [onSum,Seq.ins,DirectSum.toModule_lof]
  rfl

def gather (z : (D.inverse J).sections.X n) : (maps D.coproduct J).X n :=
  ⟨fun X q t e => D.onSum J z X q t e.down,by
    intro X Y q r s t m ha hb hc hd g x
    change D.onSum J z X s m hc (D.sumAct q r s ha g x) =
      J.act t r m hd g (D.onSum J z Y q t hb x)
    induction x using (D.seq Y).ds_induction with
    | h0 => simp
    | hi i y =>
      rw [sumAct_ins,onSum_ins,onSum_ins]
      exact (z i).property ha hb hc hd g y
    | hadd x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]⟩

theorem sections_bij (n : ℤ) : Function.Bijective ((D.sections J).app n) := by
  constructor
  · intro z w h
    apply graded_ext
    intro X q t e x
    induction x using (D.seq X).ds_induction with
    | h0 => simp
    | hi i y => rw [← sections_apply D J z i X e,h,sections_apply]
    | hadd x y hx hy => rw [map_add,map_add,hx,hy]
  · intro z
    refine ⟨D.gather J z,?_⟩
    funext i
    apply graded_ext
    intro X q t e x
    exact D.onSum_ins J z X e i x

#print axioms gather
#print axioms sections_bij
end Diagram
end
end HigherReconstruction.DiagonalEnriched
