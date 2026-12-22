import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21
import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21

/-! Coefficients of the same closed first arrow of a literal standard
cone. The cone below is its actual signed block, not a chosen Test. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
private abbrev literalTreeConeScalar21 (k : Type u) [Field k] (I : Type v) :=
  algebraMap k (MvPowerSeries I k)
private abbrev literalTreeCoeffConeTable21 (k : Type u) [Field k] (F : MvPowerSeries I k) :=
  (literal (literalTreeConeScalar21 k I) F).dg
local notation "φ₀" => literalTreeConeScalar21 k I
local notation "L₀" => literalTreeCoeffConeTable21 k F
variable {Q T : Label F} (x : (L₀).ZMap Q T 0)
variable (L : Subfield k) (f : LiteralTreeLiftedPotential21 F L)

structure LiteralTreeCoefficientCone21 where
  source : LiteralTreeCoefficientFactor21 Q.down L f
  target : LiteralTreeCoefficientFactor21 T.down L f
  arrow : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L)
  arrowRead : arrow.map (MvPowerSeries.map L.subtype) = literalClosedMatrix21 (φ₀) x
  arrowGrade : arrow ∈ Q.down.size.entries T.down.size (MvPowerSeries I L) 0
  commutes : target.D * arrow = arrow * source.D

namespace LiteralTreeCoefficientCone21
variable {x L f}

def factor21 (c : LiteralTreeCoefficientCone21 x L f) : Factor (MvPowerSeries I L) f.val :=
  Factor.literalConeFactor31 c.source.factor21 c.target.factor21 c.arrow c.arrowGrade c.commutes

theorem block_read21 (c : LiteralTreeCoefficientCone21 x L f) :
    c.factor21.D.map (MvPowerSeries.map L.subtype) =
      (literalStandardConeOfClosed21 (φ₀) x).down.D := by
  change (Matrix.fromBlocks c.target.D c.arrow
      (0 : Matrix Q.down.size.idx T.down.size.idx (MvPowerSeries I L)) (-c.source.D)).map
        (MvPowerSeries.map L.subtype) =
      Matrix.fromBlocks T.down.D (literalClosedMatrix21 (φ₀) x) 0 (-Q.down.D)
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact congrArg (fun M : Matrix T.down.size.idx T.down.size.idx (MvPowerSeries I k) => M i j)
      c.target.read
  · exact congrArg (fun M : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I k) => M i j)
      c.arrowRead
  · exact map_zero _
  · change MvPowerSeries.map L.subtype (-c.source.D i j) = -Q.down.D i j
    have e : MvPowerSeries.map L.subtype (c.source.D i j) = Q.down.D i j :=
      congrArg (fun M : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k) => M i j)
        c.source.read
    rw [map_neg,e]

theorem cover_cone21 [Finite I] (x : (L₀).ZMap Q T 0) :
    Cover (fun L : Subfield k => ∀ f : LiteralTreeLiftedPotential21 F L,
      Nonempty (LiteralTreeCoefficientCone21 x L f)) := by
  refine ((LiteralTreeCoefficientFactor21.cover_factor21 Q.down).both
    ((LiteralTreeCoefficientFactor21.cover_factor21 T.down).both
      (Cover.rectangularMatrix21 (literalClosedMatrix21 (φ₀) x)))).imp ?_
  intro L
  rintro ⟨hQ,hT,⟨u,hu⟩⟩ f
  obtain ⟨q⟩ := hQ f
  obtain ⟨t⟩ := hT f
  refine ⟨⟨q,t,u,hu,LiteralTreeCoefficientFactor21.matrixGrade_of_read21
    Q.down.size T.down.size 0 hu (literalClosedMatrix_mem21 (φ₀) x),?_⟩⟩
  apply LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
  exact (LiteralTreeCoefficientFactor21.mapProduct_read21 t.read hu).trans
    ((literalClosedMatrix_comm21 (φ₀) x).trans
      (LiteralTreeCoefficientFactor21.mapProduct_read21 hu q.read).symm)

#print axioms LiteralTreeCoefficientCone21
#print axioms factor21
#print axioms block_read21
#print axioms cover_cone21
end LiteralTreeCoefficientCone21
end HigherReconstruction.PointRecovery.Morita.Z2
end
