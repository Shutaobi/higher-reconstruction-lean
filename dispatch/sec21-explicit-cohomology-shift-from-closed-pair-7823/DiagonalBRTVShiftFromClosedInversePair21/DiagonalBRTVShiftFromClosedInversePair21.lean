import HigherReconstruction.DiagonalBRTVAdmitShift

/-! Project an already-checked closed inverse pair to cohomology
without elaborating the projections inside a concrete literal model.
The cochain compositions and the two endpoint identities are exact. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls)
universe u v w
variable {k : Type u} [Field k] {O : Type w}

theorem comp_cls_eq_ident_of_closedComp21 (L : Table.{u,v,w} k O)
    {X Y : O} {i j : ℤ} (e : i+j=0)
    (b : L.ZMap Y X i) (a : L.ZMap X Y j)
    (h : L.zcomp e b a = (⟨L.id X,L.closed X⟩ : L.ZMap X X 0)) :
    L.comp e (cls (L.hom Y X) i b) (cls (L.hom X Y) j a) = L.ident X :=
  (L.comp_cls e b a).trans
    (congrArg (fun z : L.ZMap X X 0 => cls (L.hom X X) 0 z) h)

theorem shift_of_closedInversePair21 (L : Table.{u,v,w} k O) {X Y : O} (n : ℤ)
    (a : L.ZMap Y X n) (b : L.ZMap X Y (-n))
    (hY : L.zcomp (neg_add_cancel n) b a = (⟨L.id Y,L.closed Y⟩ : L.ZMap Y Y 0))
    (hX : L.zcomp (add_neg_cancel n) a b = (⟨L.id X,L.closed X⟩ : L.ZMap X X 0)) :
    L.Shift Y X n :=
  ⟨cls (L.hom Y X) n a,cls (L.hom X Y) (-n) b,
    L.comp_cls_eq_ident_of_closedComp21 (neg_add_cancel n) b a hY,
    L.comp_cls_eq_ident_of_closedComp21 (add_neg_cancel n) a b hX⟩

#print axioms comp_cls_eq_ident_of_closedComp21
#print axioms shift_of_closedInversePair21
end HigherReconstruction.PointRecovery.Morita.Table
end
