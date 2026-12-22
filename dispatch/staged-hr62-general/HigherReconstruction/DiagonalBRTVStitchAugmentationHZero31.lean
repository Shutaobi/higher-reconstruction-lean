import HigherReconstruction.DiagonalBRTVCanonicalAugmentationHZero31
import HigherReconstruction.DiagonalEnhancementCone

/-! On the actual Stitch zigzag, degree-zero transport is precisely
conjugation by the specified matching classes. The extra component of
a closed Stitch morphism supplies the actual boundary of the square. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalRight DiagonalTower DiagonalEnriched
open DiagonalClasses (cls_eq exacts onCycles onH)
universe u v w j
variable {k : Type u} [Field k] {S : Type w} {J : Type j}
variable {L : Table.{u,v,w} k S} {X Y : J → S}
variable (m : ∀ a, L.Match (X a) (Y a)) {a b : J}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

theorem closedStitch_hzeroSquare31 (z : (bridge m).ZMap a b 0) :
    L.comp (zero_add (0:ℤ)) (degreeZero (m b).f)
      (onH ((left m).f a b) 0 (degreeZero z)) =
      L.comp (zero_add (0:ℤ)) (onH ((right m).f a b) 0 (degreeZero z))
        (degreeZero (m a).f) := by
  let l : L.ZMap (X a) (X b) 0 := onCycles ((left m).f a b) 0 z
  let r : L.ZMap (Y a) (Y b) 0 := onCycles ((right m).f a b) 0 z
  change L.comp (zero_add (0:ℤ)) (degreeZero (m b).f) (degreeZero l) =
    L.comp (zero_add (0:ℤ)) (degreeZero r) (degreeZero (m a).f)
  rw [L.comp_cls,L.comp_cls]
  apply (cls_eq _ _).mpr
  let D := L.hom (X a) (Y b)
  have hz : (hom m a b).d 0 z.val = 0 := z.property
  rw [differential] at hz
  have hz' : move D (show (0:ℤ)=0+1-1 by decide) (core m z.val) = 0 :=
    congrArg (fun w : Box L X Y a b ((0:ℤ)+1) => w.2.2) hz
  have hcore : core m z.val = 0 :=
    (move D (show (0:ℤ)=0+1-1 by decide)).injective (hz'.trans (map_zero _).symm)
  change L.m (zero_add (0:ℤ)) (m b).f.val z.val.1 -
    L.m (add_zero (0:ℤ)) z.val.2.1 (m a).f.val -
      (show D.X 0 from D.d (-1) z.val.2.2) = 0 at hcore
  change L.m (zero_add (0:ℤ)) (m b).f.val z.val.1 -
    L.m (zero_add (0:ℤ)) z.val.2.1 (m a).f.val ∈ boundaries D 0
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) _).mpr
    ⟨z.val.2.2,(sub_eq_zero.mp hcore).symm⟩

theorem hzero_projections_read31 (z : (bridge m).Hom a b 0) :
    Match.hzeroTransport31 (m a) (m b) (onH ((left m).f a b) 0 z) =
      onH ((right m).f a b) 0 z := by
  obtain ⟨x,rfl⟩ := (exacts ((bridge m).hom a b) 0).mkQ_surjective z
  exact Match.hzeroTransport_square31 (m a) (m b) _ _
    (closedStitch_hzeroSquare31 m x)

/-- The two actual chain quasi-isomorphisms of this zigzag determine
one, not an arbitrarily chosen, H⁰ transport on these endpoints. -/
def hzeroEdge31 (a b : J) :
    L.Hom (X a) (X b) 0 ≃ₗ[k] L.Hom (Y a) (Y b) 0 :=
  (DiagonalClasses.iso ((left m).f a b) ((left m).quasi a b) 0).symm.trans
    (DiagonalClasses.iso ((right m).f a b) ((right m).quasi a b) 0)

theorem hzeroEdge_read31 (x : L.Hom (X a) (X b) 0) :
    hzeroEdge31 m a b x = Match.hzeroTransport31 (m a) (m b) x := by
  let f := DiagonalClasses.iso ((left m).f a b) ((left m).quasi a b) 0
  obtain ⟨z,rfl⟩ := f.surjective x
  change onH ((right m).f a b) 0 (f.symm (f z)) =
    Match.hzeroTransport31 (m a) (m b) (f z)
  rw [f.symm_apply_apply]
  exact (hzero_projections_read31 m z).symm

#print axioms closedStitch_hzeroSquare31
#print axioms hzero_projections_read31
#print axioms hzeroEdge31
#print axioms hzeroEdge_read31
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
