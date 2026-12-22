import HigherReconstruction.DiagonalEnhancementCenter
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Embedding
variable (F : L.Embedding M) (z : L.Center)

theorem across {x y : S} (f : M.Hom (F.obj x) (F.obj y) 0) :
    M.comp (zero_add 0) (F.mapH y y (z.val y)) f =
      M.comp (zero_add 0) f (F.mapH x x (z.val x)) := by
  obtain ⟨g,rfl⟩ := (F.mapH x y).surjective f
  rw [← F.mapH_mul,← F.mapH_mul,z.natural]

variable {x y : S} {v w : T}
def imageAt (m : M.Match (F.obj x) v) : M.Hom v v 0 :=
  M.comp (zero_add 0)
    (M.comp (zero_add 0) (degreeZero m.f) (F.mapH x x (z.val x))) (degreeZero m.g)

theorem image_eq {y : S} (m : M.Match (F.obj x) (F.obj y)) :
    F.imageAt z m = F.mapH y y (z.val y) := by
  rw [imageAt,← F.across z,
    M.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    m.fg,(unitH _).2]

theorem image_natural (m : M.Match (F.obj x) v) (n : M.Match (F.obj y) w)
    (f : M.Hom v w 0) :
    M.comp (zero_add 0) (F.imageAt z n) f =
      M.comp (zero_add 0) f (F.imageAt z m) := by
  have h := F.across z (x:=x) (y:=y) (M.comp (zero_add 0)
    (degreeZero n.g) (M.comp (zero_add 0) f (degreeZero m.f)))
  have h' := congrArg (fun p => M.comp (zero_add 0)
    (degreeZero n.f) (M.comp (zero_add 0) p (degreeZero m.g))) h
  dsimp only at h'
  simp only [M.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    m.fg,(unitH _).2] at h'
  rw [← M.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)
    (degreeZero n.f) (degreeZero n.g),n.fg,(unitH _).1] at h'
  simpa only [imageAt,M.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)] using h'

#print axioms image_natural
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
