import HigherReconstruction.DiagonalEnhancementCone
import HigherReconstruction.DiagonalEnhancementCore

/-! The two projections of the same closed Stitch arrow are
intertwined in H⁰ by the original match maps. The homotopy is the
existing third component of that arrow, not a replacement match. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalClasses (cls cls_eq exacts onCycles onH onH_cls)
open DiagonalEnriched (atD boundaries)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {J : Type t}
variable {L : Table.{u,v,w} k S} {X Y : J → S} (m : ∀ i, L.Match (X i) (Y i))

theorem projected_cycles_intertwine21 {a b : J} (c : (bridge m).ZMap a b 0) :
    L.comp (zero_add 0) (degreeZero (m b).f) (onH ((left m).f a b) 0 (degreeZero c)) =
      L.comp (add_zero 0) (onH ((right m).f a b) 0 (degreeZero c)) (degreeZero (m a).f) := by
  let v : Box L X Y a b 0 := c.val
  have hd : (hom m a b).d 0 v = 0 := c.property
  rw [differential] at hd
  let e : (0 : ℤ) = 0+1-1 := by omega
  have hd3 : move (L.hom (X a) (Y b)) e (core m v) = 0 :=
    congrArg (fun w : Box L X Y a b (0+1) => w.2.2) hd
  have hcore : core m v = 0 := by
    apply (move (L.hom (X a) (Y b)) e).injective
    simpa only [map_zero] using hd3
  rw [core,sub_eq_zero] at hcore
  let l : L.ZMap (X a) (X b) 0 := onCycles ((left m).f a b) 0 c
  let r : L.ZMap (Y a) (Y b) 0 := onCycles ((right m).f a b) 0 c
  have hl : onH ((left m).f a b) 0 (degreeZero c) = degreeZero l := by
    change onH ((left m).f a b) 0 (cls ((bridge m).hom a b) 0 c) =
      cls (L.hom (X a) (X b)) 0 (onCycles ((left m).f a b) 0 c)
    rw [onH_cls]
    rfl
  have hr : onH ((right m).f a b) 0 (degreeZero c) = degreeZero r := by
    change onH ((right m).f a b) 0 (cls ((bridge m).hom a b) 0 c) =
      cls (L.hom (Y a) (Y b)) 0 (onCycles ((right m).f a b) 0 c)
    rw [onH_cls]
    rfl
  rw [hl,hr]
  calc
    _ = degreeZero (L.zcomp (zero_add (0:ℤ)) (m b).f l) :=
      L.comp_cls (zero_add 0) (m b).f l
    _ = degreeZero (L.zcomp (add_zero (0:ℤ)) r (m a).f) := by
      change cls (L.hom (X a) (Y b)) 0 (L.zcomp (zero_add (0:ℤ)) (m b).f l) =
        cls (L.hom (X a) (Y b)) 0 (L.zcomp (add_zero (0:ℤ)) r (m a).f)
      apply (cls_eq _ _).mpr
      change L.m (zero_add (0:ℤ)) (m b).f.val v.1 -
        L.m (add_zero (0:ℤ)) v.2.1 (m a).f.val ∈
          LinearMap.range (atD (L.hom (X a) (Y b)) ((0:ℤ)-1) 0 (by omega))
      exact ⟨v.2.2,hcore.symm⟩
    _ = _ := (L.comp_cls (add_zero 0) r (m a).f).symm

theorem projected_classes_intertwine21 {a b : J} (x : (bridge m).Hom a b 0) :
    L.comp (zero_add 0) (degreeZero (m b).f) (onH ((left m).f a b) 0 x) =
      L.comp (add_zero 0) (onH ((right m).f a b) 0 x) (degreeZero (m a).f) := by
  obtain ⟨c,rfl⟩ := (exacts ((bridge m).hom a b) 0).mkQ_surjective x
  exact projected_cycles_intertwine21 m c

#print axioms projected_cycles_intertwine21
#print axioms projected_classes_intertwine21
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
