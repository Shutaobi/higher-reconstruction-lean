import HigherReconstruction.DiagonalSignedScan
import HigherReconstruction.DiagonalSignedTotal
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


variable {N} {F : Co k A} {f : TermsAt (Table.single U) (p+1)}
    (j : Reads N f F)
include j

/-- In these suspension conventions the symbol of [b,z] is
the encoded RHS *minus* the differential of the output. -/
theorem Reads.defect (u : Walk B x y) (h : u.deg+(p+1)=n) :
    N.encode (n+1) (Walk.rhs f u (congrArg (·+1) h) - ((B).hom x y).d n (f u h)) =
    Ordered.defect D p F (spell N u) := by
  have g₀ : N.encode (n+1) (((B).hom x y).d n (f u h)) = D.d (N.encode n (f u h)) := N.d _
  rw [map_sub,Walk.rhs,map_add,j.front,j.scan,g₀,j _ _,Ordered.defect_val]
  abel

theorem Reads.closed_iff : Walk.Closed f ↔ Ordered.defect D p F = 0 := by
  constructor
  · intro h
    apply ext_word
    intro w
    rw [← spell_glyphs N w,← j.defect _ rfl]
    exact (congrArg (N.encode _) (sub_eq_zero.mpr (h _ rfl).symm)).trans (map_zero _)
  · intro h x y n u e
    symm
    apply sub_eq_zero.mp
    apply N.injective (n+1)
    rw [j.defect,h,map_zero]
    rfl

#print axioms Reads.defect
#print axioms Reads.closed_iff

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
