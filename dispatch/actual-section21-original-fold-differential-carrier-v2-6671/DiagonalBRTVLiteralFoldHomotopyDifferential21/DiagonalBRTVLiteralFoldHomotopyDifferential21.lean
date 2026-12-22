import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! The literal -1 differential commutes with the chosen coefficient
read of this actual Fold homotopy. This checks the differential alone,
without using either the return defect or a replacement primitive. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype

theorem literalFoldHomotopyDifferential_of_read21
    (C : Fold (literal ψ F).dg G Q n) (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (z : ((literal φ f.val).dg.hom (literalTreeChosenFactorLabel21 dQ)
      (literalTreeChosenFactorLabel21 dQ)).X (-1))
    (hz : (raw (k:=L) (f:=f.val) φ z).map g = raw (k:=k) (f:=F) ψ C.h) :
    (raw (k:=L) (f:=f.val) φ
      (((literal φ f.val).dg.hom (literalTreeChosenFactorLabel21 dQ)
        (literalTreeChosenFactorLabel21 dQ)).d (-1) z)).map g =
      raw (k:=k) (f:=F) ψ (((literal ψ F).dg.hom Q Q).d (-1) C.h) := by
  rw [entry_d φ z,entry_d ψ C.h]
  let r : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) →+
      Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k) :=
    { toFun := fun x => x.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun x y => Matrix.ext fun a b => map_add g (x a b) (y a b) }
  let Z : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) := raw (k:=L) (f:=f.val) φ z
  have hZ : Z.map g = raw (k:=k) (f:=F) ψ C.h := hz
  change r (dQ.D * Z - twist (-1) (Z * dQ.D)) =
    Q.down.D * raw ψ C.h - twist (-1) (raw ψ C.h * Q.down.D)
  have ha : r (dQ.D * Z) = Q.down.D * raw ψ C.h :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 dQ.read hZ
  have hb : r (Z * dQ.D) = raw ψ C.h * Q.down.D :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 hZ dQ.read
  have ht : r (twist (-1) (Z * dQ.D)) = twist (-1) (r (Z * dQ.D)) := by
    unfold twist
    split
    · rfl
    · exact map_neg r _
  rw [map_sub,ha,ht,hb]

#print axioms literalFoldHomotopyDifferential_of_read21
end HigherReconstruction.PointRecovery.Morita.Z2
end
