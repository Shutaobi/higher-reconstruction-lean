import HigherReconstruction.KLClass

/-! Keep one and the same zigzag for the entire list of specified H⁰ arrows. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

open DiagonalClasses (cycles onCycles onH onH_cls cls cls_eq pick cls_pick)
variable {A} {B C : DiagonalDGA.Algebra.{u,u} k} {J : Type u}
  {S : Type v} {L N : Table.{u,u,v} k S} {x y : S}

theorem reverse_at {P Q : COS.AlgebraDG k} (p : COS.Zigzag P Q) (x : COS.H P 0) :
    (reverse p).equiv 0 (p.equiv 0 x) = x := by
  induction p with
  | nil => rw [reverse,COS.Zigzag.equiv_nil];rfl
  | fwd p f ih =>
    rw [reverse,COS.Zigzag.concat_equiv,COS.Zigzag.equiv_bwd,COS.Zigzag.equiv_nil,
      COS.Zigzag.equiv_fwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,LinearEquiv.refl_apply,LinearEquiv.symm_apply_apply,ih]
  | bwd p f ih =>
    rw [reverse,COS.Zigzag.concat_equiv,COS.Zigzag.equiv_fwd,COS.Zigzag.equiv_nil,
      COS.Zigzag.equiv_bwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply,ih]

def Tracks (A B : DiagonalDGA.Algebra.{u,u} k)
    (a : J → DiagonalClasses.H A.c 0) (b : J → DiagonalClasses.H B.c 0) : Prop :=
  ∃ z : COS.Zigzag (dg A) (dg B), ∀ j : J, z.equiv 0 (toClass A 0 (a j)) = toClass B 0 (b j)

variable {a : J → DiagonalClasses.H A.c 0} {b : J → DiagonalClasses.H B.c 0}
  {c : J → DiagonalClasses.H C.c 0}

theorem Tracks.symm (h : Tracks A B a b) : Tracks B A b a := by
  obtain ⟨p,hp⟩ := h
  exact ⟨reverse p,fun j => by rw [←hp j,reverse_at]⟩

theorem Tracks.trans (h : Tracks A B a b) (g : Tracks B C b c) : Tracks A C a c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.concat q,fun j => by rw [COS.Zigzag.concat_equiv,LinearEquiv.trans_apply,hp j,hq j]⟩

theorem tracks_arrow (F : L.Arrow N) (x : S) (l : J → L.Hom x x 0) :
    Tracks (L.atLabel x) (N.atLabel x) l (fun j => onH (F.f x x) 0 (l j)) := by
  let u := (ofIndexed (F.algebra x)).edge (indexed_test _ (F.checked x))
  refine ⟨(COS.Zigzag.nil _).fwd u, fun j => ?_⟩
  rw [COS.Zigzag.equiv_fwd,COS.Zigzag.equiv_nil,LinearEquiv.trans_apply,LinearEquiv.refl_apply]
  exact arrow_class (F.algebra x) (F.checked x) (l j)

#print axioms reverse_at
#print axioms Tracks.trans
#print axioms tracks_arrow

end HigherReconstruction.PointRecovery.Morita.Assemble
