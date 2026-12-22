import HigherReconstruction.DiagonalWalkActualFullMap31
import HigherReconstruction.DiagonalWalkActualBracketOfLowen31
import HigherReconstruction.DiagonalWalkTheory

/-! Keller §§4.5–4.6 on the literal native triangular category.  The
external input is precisely the quasi-isomorphism of the actual
cochain restrictions, expressed on their actual cohomology.  It carries
no choice of cochains, classes, bracket, or comparison map. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk Table.Graph
universe u v w s
variable {k : Type u} [Field k]
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 145000

/-- Embedding supplies quasi-full-faithfulness through arrow.quasi.
For the left leg the same-size graph comes from an actual
quasi-equivalence, not from an arbitrary embedding. -/
structure LiteralKellerSameSize31 (k : Type u) [Field k] : Prop where
  right : ∀ {C D : Category.{u,max u v,w} k} (F : C.dg.Embedding D.dg) (r : ℤ),
    Function.Bijective (actualWalkPullH31 (A:=Table.Graph.right F) (right_total F) r)
  left : ∀ {C D : Category.{u,max u v,w} k} (F : QuasiEquivalence C D) (r : ℤ),
    Function.Bijective (actualWalkPullH31 (A:=Table.Graph.left F.toEmbedding) (left_total F.toEmbedding) r)

def actualWalkTheory31 (B : ∀ C : Category.{u,max u v,w} k, ActualWalkBracket31 C.dg)
    (K : LiteralKellerSameSize31.{u,v,w} k) : Theory.{u,max u v,w,s} k where
  atCat C := actualWalkModel31.{u,v,w,s} (B C)
  restrict {C D} _F q := actualWalkFullMap31.{u,v,w,w,s,s} (B C) (B D) q
  qR {_C D} F := actualWalkFullMap31_bij.{u,v,w,w,s,s}
    (B D) (B (gluing F)) (right_total F.toEmbedding) (K.right F.toEmbedding)
  qL {C _D} F := actualWalkFullMap31_bij.{u,v,w,w,s,s}
    (B C) (B (gluing F)) (left_total F.toEmbedding) (K.left F)

def actualLowenWalkTheory31
    (Lw : ∀ C : Category.{u,max u v,w} k, LiteralLowenMuLaw31 C.dg)
    (K : LiteralKellerSameSize31.{u,v,w} k) : Theory.{u,max u v,w,s} k :=
  actualWalkTheory31 (fun C => actualWalkBracketOfLowen31 (Lw C)) K

#print axioms actualWalkTheory31
#print axioms actualLowenWalkTheory31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
