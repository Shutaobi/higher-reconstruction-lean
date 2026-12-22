import HigherReconstruction.DiagonalBRTVSelectedPairStitchMatchCoherence21

/-! Keep the actual forward entry arrow and the same two Stitch legs.
The finite signed idempotent rows are transported at their original
degrees; the reverse Stitch traversal is only on cohomology. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalClasses (cls cls_eq onH)
open scoped BigOperators
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y : Bool → S} (m : ∀ a, L.Match (X a) (Y a))
variable {A : Table.{u,v,0} k Bool}

theorem matchTransferH_comp21 {a b c : Bool} {p q n : ℤ}
    (e : p+q=n) (x : (L.full X).Hom b c p) (y : (L.full X).Hom a b q) :
    matchTransferH21 m a c n ((L.full X).comp e x y) =
      (L.full Y).comp e (matchTransferH21 m b c p x) (matchTransferH21 m a b q y) :=
  (congrArg (onH ((right m).f a c) n) (leftBackwardH_comp21 m e x y)).trans
    ((right m).composition e (leftBackwardH21 m b c p x) (leftBackwardH21 m a b q y))

theorem matchTransferH_ident21 (a : Bool) :
    matchTransferH21 m a a 0 ((L.full X).ident a) = (L.full Y).ident a :=
  (congrArg (onH ((right m).f a a) 0) (leftBackwardH_ident21 m a)).trans
    ((right m).identity a)

def entryMatchH21 (F : A.Arrow (L.full X)) (a b : Bool) (n : ℤ) :
    A.Hom a b n →ₗ[k] (L.full Y).Hom a b n :=
  (matchTransferH21 m a b n).comp (onH (F.f a b) n)

theorem entryMatchH_comp21 (F : A.Arrow (L.full X)) {a b c : Bool} {p q n : ℤ}
    (e : p+q=n) (x : A.Hom b c p) (y : A.Hom a b q) :
    entryMatchH21 m F a c n (A.comp e x y) =
      (L.full Y).comp e (entryMatchH21 m F b c p x) (entryMatchH21 m F a b q y) :=
  (congrArg (matchTransferH21 m a c n) (F.composition e x y)).trans
    (matchTransferH_comp21 m e (onH (F.f b c) p x) (onH (F.f a b) q y))

theorem entryMatchH_ident21 (F : A.Arrow (L.full X)) (a : Bool) :
    entryMatchH21 m F a a 0 (A.ident a) = (L.full Y).ident a :=
  (congrArg (matchTransferH21 m a a 0) (F.identity a)).trans (matchTransferH_ident21 m a)

theorem entryMatchH_closedSignedRows21 (F : A.Arrow (L.full X))
    {D : Type t} [Fintype D] (d : D → ℤ)
    (i : ∀ j, A.ZMap true false (d j)) (p : ∀ j, A.ZMap false true (-(d j)))
    (h : (A.hom true true).X (-1))
    (hs : (∑ j, A.m (neg_add_cancel (d j)) (p j).val (i j).val) - A.id true =
      (A.hom true true).d (-1) h) :
    let i' := fun j => entryMatchH21 m F true false (d j)
      (cls (A.hom true false) (d j) (i j))
    let p' := fun j => entryMatchH21 m F false true (-(d j))
      (cls (A.hom false true) (-(d j)) (p j))
    ((∑ j, (L.full Y).comp (neg_add_cancel (d j)) (p' j) (i' j)) = (L.full Y).ident true) ∧
    (∀ a b : D,
      entryMatchH21 m F false false (d a + -(d b))
        (cls (A.hom false false) (d a + -(d b)) (A.zcomp rfl (i a) (p b))) =
        (L.full Y).comp rfl (i' a) (p' b)) := by
  intro i' p'
  let i₀ := fun j => cls (A.hom true false) (d j) (i j)
  let p₀ := fun j => cls (A.hom false true) (-(d j)) (p j)
  have hs₀ : (∑ j, A.comp (neg_add_cancel (d j)) (p₀ j) (i₀ j)) = A.ident true := by
    simp only [p₀,i₀,comp_cls]
    rw [← map_sum,ident,cls_eq,Submodule.coe_sum]
    have ht := DiagonalEnriched.boundary_at (D:=A.hom true true) (n:=-1)
    norm_num at ht
    exact (ht _).mpr ⟨h,hs.symm⟩
  have hm : entryMatchH21 m F true true 0
      (∑ j, A.comp (neg_add_cancel (d j)) (p₀ j) (i₀ j)) =
      ∑ j, (L.full Y).comp (neg_add_cancel (d j)) (p' j) (i' j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact entryMatchH_comp21 m F (neg_add_cancel (d j)) (p₀ j) (i₀ j)
  constructor
  · exact hm.symm.trans
      ((congrArg (entryMatchH21 m F true true 0) hs₀).trans (entryMatchH_ident21 m F true))
  · intro a b
    exact (congrArg (entryMatchH21 m F false false (d a + -(d b)))
      (A.comp_cls rfl (i a) (p b))).symm.trans (entryMatchH_comp21 m F rfl (i₀ a) (p₀ b))

#print axioms matchTransferH_comp21
#print axioms matchTransferH_ident21
#print axioms entryMatchH21
#print axioms entryMatchH_comp21
#print axioms entryMatchH_ident21
#print axioms entryMatchH_closedSignedRows21
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
