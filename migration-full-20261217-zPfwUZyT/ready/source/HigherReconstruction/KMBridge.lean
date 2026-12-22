import HigherReconstruction.KMTrace

/-! The literal upper triangular cone lifts an intertwining pair of H⁰ classes, not just one object. -/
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

open Characteristic.Upper Table

def Along (m : L.Match x y) (a : L.Hom x x 0) (b : L.Hom y y 0) : Prop :=
  onH (post x m.f) 0 a = onH (pre y m.f) 0 b

theorem along_iff (m : L.Match x y) (a : L.Hom x x 0) (b : L.Hom y y 0) :
    Along m a b ↔ L.comp (zero_add 0) (degreeZero m.f) a =
      L.comp (add_zero 0) b (degreeZero m.f) := by
  rw [Along,postH,preH]

abbrev single (m : L.Match x y) :
    ∀ t : Unit, L.Match ((fun _ : Unit => x) t) ((fun _ : Unit => y) t) := fun _ => m

theorem lift_pair (m : L.Match x y) (a : L.Hom x x 0) (b : L.Hom y y 0)
    (h : Along m a b) :
    ∃ z : (Stitch.bridge (single m)).Hom () () 0,
      onH ((Stitch.left (single m)).f () ()) 0 z = a ∧
      onH ((Stitch.right (single m)).f () ()) 0 z = b := by
  let u := pick (L.hom x x) 0 a
  let v := pick (L.hom y y) 0 b
  have he : cls (L.hom x y) 0 (onCycles (post x m.f) 0 u) =
      cls (L.hom x y) 0 (onCycles (pre y m.f) 0 v) := by
    rw [←onH_cls,←onH_cls]
    dsimp only [u,v]
    rw [cls_pick,cls_pick]
    exact h
  obtain ⟨w,hw⟩ := (cls_eq _ _).mp he
  let z : (Stitch.bridge (single m)).ZMap () () 0 :=
    ⟨(u.val,v.val,w),(Bridge.d_zero (post x m.f) (pre y m.f)
      (n:=0) (x:=(u.val,v.val,w))).mpr ⟨u.property,v.property,hw.symm⟩⟩
  exact ⟨degreeZero z,cls_pick a,cls_pick b⟩

theorem tracks_match (m : L.Match x y) (a : J → L.Hom x x 0) (b : J → L.Hom y y 0)
    (h : ∀ j, Along m (a j) (b j)) :
    Tracks (L.atLabel x) (L.atLabel y) a b := by
  choose z left right using fun j => lift_pair m (a j) (b j) (h j)
  have hl := tracks_arrow (Stitch.left (single m)) () z
  have hr := tracks_arrow (Stitch.right (single m)) () z
  rw [funext left] at hl
  rw [funext right] at hr
  exact hl.symm.trans hr

#print axioms along_iff
#print axioms lift_pair
#print axioms tracks_match

end HigherReconstruction.PointRecovery.Morita.Assemble
