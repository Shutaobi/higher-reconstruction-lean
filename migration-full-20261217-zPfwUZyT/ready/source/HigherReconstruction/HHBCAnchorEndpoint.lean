import HigherReconstruction.HHBCAnchorLiteral
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation HHBarMap COS
universe u
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X}
  {I J : Type u} {uI : I} {uJ : J}
  {dI : Module.End k (Words k I)} {dJ : Module.End k (Words k J)}

def through_dg_edge (e : Edge X.val Y.val)
    (a : Letters k I ≃ₗ[k] X.val.T) (b : Letters k J ≃ₗ[k] Y.val.T)
    (ha : a (Finsupp.single uI 1) = 1) (hb : b (Finsupp.single uJ 1) = 1)
    (up : List (F X).I → Letters k I)
    (down : List J → Letters k (F Y).I)
    (su : Strict (F X).unit uI up)
    (sd : Strict uJ (F Y).unit down)
    (gI : I → ℤ) (gJ : J → ℤ)
    (gu : Graded (F X).wt gI up) (ge : Graded gI gJ (strictEdge e a b))
    (gd : Graded gJ (F Y).wt down)
    (bu : (expand up).comp (F X).d = dI.comp (expand up))
    (be : (expand (strictEdge (X:=X.val) (Y:=Y.val) e a b)).comp dI = dJ.comp (expand (strictEdge e a b)))
    (bd : (expand down).comp dJ = (F Y).d.comp (expand down))
    (C : Type u) [AddCommGroup C] [Module k C]
    (ι : C →ₗ[k] Letters k J) (cls : C →ₗ[k] (Π₀ i : ℤ, H Y.val i))
    (s : Letters k (F X).I →ₗ[k] C)
    (lift : ι.comp s = (unary (strictEdge e a b)).comp (unary up))
    (read : cls.comp s =
      (DFinsupp.mapRange.linearEquiv e.equiv).toLinearMap.comp (F X).mark.toLinearMap)
    (back : (unary down).comp ι = (F Y).mark.symm.toLinearMap.comp cls) :
    Move F (transport F (X:=X) (Y:=Y) ((Zigzag.nil X.val).fwd e)) :=
  forward (X:=X) (Y:=Y) e up (strictEdge e a b) down su (strictEdge_strict e a b ha hb) sd
    gI gJ gu ge gd bu be bd C ι cls s lift read back
#print axioms through_dg_edge
end HigherReconstruction.HHPrimitive.Anchor
end
