import HigherReconstruction.DiagonalBRTVSelectedPairStitchLeftBackwardH21

/-! The two actual Stitch projections agree after composing with the
supplied matching arrows in cohomology. The third component of the very
same closed bridge cycle is the signed boundary witnessing the square. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open Characteristic.Upper
open DiagonalClasses (cls cls_eq exacts onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y : Bool → S} (m : ∀ a, L.Match (X a) (Y a))

theorem bridgeHMatchSquare21 (a b : Bool) (n : ℤ) (x : (bridge m).Hom a b n) :
    onH (post (X a) (m b).f) n (onH ((left m).f a b) n x) =
      onH (pre (Y b) (m a).f) n (onH ((right m).f a b) n x) := by
  obtain ⟨z,rfl⟩ := (exacts ((bridge m).hom a b) n).mkQ_surjective x
  have hz : Bridge.delta (post (X a) (m b).f) (pre (Y b) (m a).f) n z.val = 0 :=
    z.property
  have hs := ((Bridge.d_zero (post (X a) (m b).f) (pre (Y b) (m a).f)
    (n:=n) (x:=z.val)).mp hz).2.2
  simp only [onH_cls]
  exact (cls_eq _ _).mpr ⟨z.val.2.2,hs.symm⟩

def matchTransferH21 (a b : Bool) (n : ℤ) :
    (L.full X).Hom a b n →ₗ[k] (L.full Y).Hom a b n :=
  (onH ((right m).f a b) n).comp (leftBackwardH21 m a b n).toLinearMap

theorem matchTransferH_square21 (a b : Bool) (n : ℤ) (x : (L.full X).Hom a b n) :
    L.comp (zero_add n) (degreeZero (m b).f) x =
      L.comp (add_zero n) (matchTransferH21 m a b n x) (degreeZero (m a).f) := by
  have h := bridgeHMatchSquare21 m a b n (leftBackwardH21 m a b n x)
  rw [leftBackwardH_read21 m a b n x,postH,preH] at h
  exact h

theorem matchTransferH_conj21 (a b : Bool) (n : ℤ) (x : (L.full X).Hom a b n) :
    matchTransferH21 m a b n x =
      L.comp (add_zero n) (L.comp (zero_add n) (degreeZero (m b).f) x) (degreeZero (m a).g) := by
  rw [matchTransferH_square21 m a b n x,
    L.reassocH (add_zero n) (add_zero n) (zero_add 0) (add_zero n),
    (m a).fg,(unitH _).2]

#print axioms bridgeHMatchSquare21
#print axioms matchTransferH21
#print axioms matchTransferH_square21
#print axioms matchTransferH_conj21
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
