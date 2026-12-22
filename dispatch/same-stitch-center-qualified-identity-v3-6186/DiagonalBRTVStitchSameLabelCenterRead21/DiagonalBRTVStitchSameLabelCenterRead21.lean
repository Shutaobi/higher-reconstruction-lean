import HigherReconstruction.DiagonalBRTVStitchProjectedClassIntertwine21
import HigherReconstruction.DiagonalEnhancementPull

/-! The actual two projections in the matched-label Stitch bridge
read the same restricted ambient center. The proof uses their
third-column boundary, not an objectwise identification of centers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Center
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {J : Type t} {L : Table.{u,v,w} k S}

def fullPull21 (z : L.Center) (f : J → S) : (L.full f).Center where
  val x := z.val (f x)
  natural g := z.natural g

#print axioms fullPull21
end HigherReconstruction.PointRecovery.Morita.Table.Center

namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalClasses (onH onH_bij)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {J : Type t}
variable {L : Table.{u,v,w} k S} {X Y : J → S} (m : ∀ i, L.Match (X i) (Y i))

private def centerLeftQE21 :
    QuasiEquivalence (Category.mk J (bridge m)) (Category.mk J (L.full X)) :=
  ⟨⟨_root_.id,left m⟩,fun i => ⟨i,⟨Table.Match.refl _ _⟩⟩⟩

private def centerRightQE21 :
    QuasiEquivalence (Category.mk J (bridge m)) (Category.mk J (L.full Y)) :=
  ⟨⟨_root_.id,right m⟩,fun i => ⟨i,⟨Table.Match.refl _ _⟩⟩⟩

theorem sameAmbientCenter_onProjections21 (z : L.Center) :
    (centerLeftQE21 m).center (z.fullPull21 X) =
      (centerRightQE21 m).center (z.fullPull21 Y) := by
  let l := centerLeftQE21 m
  let r := centerRightQE21 m
  let c := l.restrictCenter (z.fullPull21 X)
  change c = r.restrictCenter (z.fullPull21 Y)
  apply Table.Center.ext
  intro i
  apply (r.mapH i i).injective
  rw [r.on_image]
  let b : L.Hom (Y i) (Y i) 0 := r.mapH i i (c.val i)
  change b = z.val (Y i)
  have hL : l.mapH i i (c.val i) = z.val (X i) := l.on_image (z.fullPull21 X) i
  have hrel : L.comp (zero_add 0) (degreeZero (m i).f) (l.mapH i i (c.val i)) =
      L.comp (add_zero 0) b (degreeZero (m i).f) :=
    projected_classes_intertwine21 m (c.val i)
  have hpre : L.comp (add_zero 0) b (degreeZero (m i).f) =
      L.comp (add_zero 0) (z.val (Y i)) (degreeZero (m i).f) := by
    rw [← hrel,hL]
    exact (z.natural (degreeZero (m i).f)).symm
  apply ((onH_bij (pre (Y i) (m i).f) ((m i).pre_quasi (Y i)) 0).injective)
  rw [preH,preH]
  exact hpre

def sameLabelCenterRoute21 : Route (Category.mk J (L.full X)) (Category.mk J (L.full Y)) :=
  (Route.forward (centerLeftQE21 m)).symm.trans (.forward (centerRightQE21 m))

theorem sameLabelCenterRoute_carries21 (i : J) : (sameLabelCenterRoute21 m).carries i i :=
  ⟨i,⟨Table.Match.refl _ i⟩,⟨Table.Match.refl _ i⟩⟩

theorem sameLabelCenterRoute_read21 (z : L.Center) :
    (sameLabelCenterRoute21 m).center (z.fullPull21 Y) = z.fullPull21 X := by
  change (centerLeftQE21 m).center.symm ((centerRightQE21 m).center (z.fullPull21 Y)) = _
  rw [← sameAmbientCenter_onProjections21 m z,Equiv.symm_apply_apply]

#print axioms sameAmbientCenter_onProjections21
#print axioms sameLabelCenterRoute_carries21
#print axioms sameLabelCenterRoute_read21
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
