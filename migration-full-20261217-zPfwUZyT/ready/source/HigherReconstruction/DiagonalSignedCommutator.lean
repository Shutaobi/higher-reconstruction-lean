import HigherReconstruction.DiagonalSignedBrace
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


variable {N} {X : D.bar.cycles p} {Y : D.bar.cycles q}
    {f : TermsAt (Table.single U) (p+1)}
    {g' : TermsAt (Table.single U) (q+1)}
    (j : Reads N f (symbol X)) (l : Reads N g' (symbol Y))
include j l in
theorem Reads.commutator : Reads N (Walk.commutator f g') (symbol (D.bar.chainBracket p q X Y)) := by
  intro x y n w h
  unfold Walk.commutator
  rw [map_sub,twist_as_sign (k:=k),map_smul,j.brace l _ _,l.brace j _ _]
  change symbol X (Y.val _) - koszulSign k (p*q) • symbol Y (X.val _) =
    corestrict (X.val (Y.val _) - koszulSign k (p*q) • Y.val (X.val _))
  rw [map_sub,map_smul];rfl

variable (N)
theorem explicit_commutator (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1))
    (w : Walk B x y) (h : w.deg+(p+q+1)=n) :
    (toWalk N (D.bar.chainBracket p q (toBar N c) (toBar N d))).terms w h =
      Walk.commutator c.terms d.terms w h := by
  apply N.injective
  rw [toWalk_reads N _ w h,(Reads.commutator (toBar_reads N c) (toBar_reads N d)) w h]

include N in
theorem honest_bracket (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    Walk.Multilinear (Walk.commutator c.terms d.terms) ∧
    Walk.Closed (Walk.commutator c.terms d.terms) := by
  exact ⟨Reads.linear (Reads.commutator (toBar_reads N c) (toBar_reads N d)),
    (Reads.closed_iff (Reads.commutator (toBar_reads N c) (toBar_reads N d))).mpr (symbol_closed _)⟩

#print axioms Reads.commutator
#print axioms explicit_commutator
#print axioms honest_bracket

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
