import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Lift precisely the supplied raw matrix of the already chosen
degree-minus-one homotopy of an original Fold. The marked endpoint
factor and field are fixed beforehand. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}
  {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype
variable (C : Fold (literal ψ F).dg G Q n) (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
local notation "Q₀" => literalTreeChosenFactorLabel21 dQ

def literalFoldHomotopySlot21
    (h : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hh : h.map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) C.h) :
    ((literal φ f.val).dg.hom Q₀ Q₀).X (-1) :=
  literalMatrixFromSlot31 φ Q₀ Q₀ (-1)
    ⟨h,LiteralTreeCoefficientFactor21.matrixGrade_of_read21
      (L:=L) Q.down.size Q.down.size (-1) hh
      (literalMatrixToSlot31 ψ Q Q (-1) C.h).property⟩

theorem literalFoldHomotopySlot_read21
    (h : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hh : h.map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) C.h) :
    let z := literalFoldHomotopySlot21 C dQ h hh
    raw φ (q:=Q₀) (r:=Q₀) (n:=(-1)) z = h ∧
      (raw φ (q:=Q₀) (r:=Q₀) (n:=(-1)) z).map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) C.h :=
  ⟨rfl,hh⟩

#print axioms literalFoldHomotopySlot21
#print axioms literalFoldHomotopySlot_read21
end HigherReconstruction.PointRecovery.Morita.Z2
end
