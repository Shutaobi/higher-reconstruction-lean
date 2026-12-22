import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21

/-! Use the actual matrix read at an already fixed coefficient field.
No new field is selected and the extracted differential is the supplied
matrix, with the same original index type and weights. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.LiteralTreeCoefficientFactor21
universe u v
variable {k : Type u} {I : Type v} [Field k] {F : MvPowerSeries I k}
  {Q : Factor (MvPowerSeries I k) F} {L : Subfield k}
  {f : LiteralTreeLiftedPotential21 F L}

def of_matrixRead21 (d : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L))
    (hd : d.map (MvPowerSeries.map L.subtype) = Q.D) :
    LiteralTreeCoefficientFactor21 Q L f := by
  classical
  refine ⟨d,hd,matrixGrade_of_read21 Q.size Q.size 1 hd Q.odd,?_⟩
  apply matrixCoefficient_injective21 (L:=L)
  have rhs :
      (f.val • (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L))).map
        (MvPowerSeries.map L.subtype) =
      F • (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I k)) := by
    ext i j : 1
    change MvPowerSeries.map L.subtype
        (f.val * (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L)) i j) =
      F * (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I k)) i j
    rw [map_mul,f.property]
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  exact (mapProduct_read21 hd hd).trans (Q.square.trans rhs.symm)

theorem of_matrixRead21_D (d : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L))
    (hd : d.map (MvPowerSeries.map L.subtype) = Q.D) :
    (of_matrixRead21 (f:=f) d hd).D = d := rfl

#print axioms of_matrixRead21
#print axioms of_matrixRead21_D
end HigherReconstruction.PointRecovery.Morita.Z2.LiteralTreeCoefficientFactor21
end
