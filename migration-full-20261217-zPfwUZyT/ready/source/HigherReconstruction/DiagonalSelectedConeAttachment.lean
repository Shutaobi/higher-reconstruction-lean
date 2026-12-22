import HigherReconstruction.DiagonalSelectedTwRealization
import HigherReconstruction.KUChain
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalTower
universe u v w
variable {k : Type u} [Field k] {A : Type w} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- The literal off-diagonal row, restricted to the remaining active slots. -/
def offRow (δ : Mat k A N) (i : Fin N) (slots : List (Fin N)) :
    Fin N → Letters k A :=
  fun j => if j ∈ slots ∧ i < j then δ i j else 0

theorem offRow_at (δ : Mat k A N) (i j : Fin N) (slots : List (Fin N))
    (hj : j ∈ slots) (hij : i < j) : offRow δ i slots j = δ i j := by
  simp [offRow,hj,hij]

section
variable {B C : Type u} (Z : Rectifier k B C) (M : Category.{u,u,v} k)
  (X Y W : M.Obj)

/-- Local low Taylor coordinates at Tail[-1], Head, and their extension.
The boundary equality for F₂ is proved, not part of the hypotheses. -/
structure ConeColumns where
  f : (M.dg.hom X Y).X 0
  i : (M.dg.hom Y W).X 0
  alpha : Letters k B
  inc : Letters k B
  beta : Letters k B
  aClosed : unary Z.source alpha = 0
  iClosed : unary Z.source inc = 0
  bD : unary Z.source beta = Rectifier.pair Z.source inc alpha
  readH : Letters k C →ₗ[k] (M.dg.hom X W).X (-1)
  read0 : Letters k C →ₗ[k] (M.dg.hom X W).X 0
  readF₀ : Letters k C →ₗ[k] (M.dg.hom X Y).X 0
  readI₀ : Letters k C →ₗ[k] (M.dg.hom Y W).X 0
  f_read : readF₀ (unary Z.F alpha) = f
  i_read : readI₀ (unary Z.F inc) = i
  readF : Letters k C →ₗ[k] (M.dg.hom X Y).X 1
  readI : Letters k C →ₗ[k] (M.dg.hom Y W).X 1
  fD : readF (unary Z.target (unary Z.F alpha)) = -(M.dg.hom X Y).d 0 f
  iD : readI (unary Z.target (unary Z.F inc)) = -(M.dg.hom Y W).d 0 i
  hD : ∀ y, read0 (unary Z.target y) = -(M.dg.hom X W).d (-1) (readH y)
  imul : read0 (Rectifier.pair Z.target (unary Z.F inc) (unary Z.F alpha)) =
    -(M.dg.m (zero_add 0) i f)

namespace ConeColumns
variable {Z M X Y W} (L : ConeColumns Z M X Y W)

theorem fc : (M.dg.hom X Y).d 0 L.f = 0 := by
  have h := Z.one L.alpha
  rw [L.aClosed,map_zero,eq_comm] at h
  exact neg_eq_zero.mp (L.fD.symm.trans (by rw [h,map_zero]))

theorem ic : (M.dg.hom Y W).d 0 L.i = 0 := by
  have h := Z.one L.inc
  rw [L.iClosed,map_zero,eq_comm] at h
  exact neg_eq_zero.mp (L.iD.symm.trans (by rw [h,map_zero]))

def hom : (M.dg.hom X W).X (-1) :=
  L.readH (unary Z.F L.beta) - L.readH (Rectifier.pair Z.F L.inc L.alpha)

theorem hom_d : (M.dg.hom X W).d (-1) L.hom = M.dg.m (zero_add 0) L.i L.f := by
  have h := congrArg L.read0 (Z.one L.beta)
  rw [L.bD,Z.two L.iClosed L.aClosed,map_add,L.imul,L.hD,L.hD] at h
  unfold hom
  rw [map_sub]
  have e := congrArg Neg.neg h
  rw [neg_neg] at e
  rw [← e,neg_add,neg_neg,neg_neg,add_sub_cancel_right]

/-- The attaching arrow is a first Taylor image. The nullhomotopy
is F₁(beta)−F₂(i,alpha), not F₁(beta) alone. -/
def test : M.dg.Test X Y W :=
  ⟨⟨L.f,L.fc⟩,⟨L.i,L.ic⟩,L.hom,L.hom_d⟩

end ConeColumns

/-- The source attachment is minus the signed binary read of the actual
off-diagonal row against the chosen shift. The filtered Yoneda claim
about all ambient test objects is a separate explicit field. -/
structure AttachedRow (δ : Mat k A N) (j : Fin N) (slots : List (Fin N)) where
  columns : ConeColumns Z M X Y W
  read : (Fin N → Letters k A) →ₗ[k] Letters k B
  there : Letters k B
  attach : columns.alpha = -Rectifier.pair Z.source (read (offRow δ j slots)) there
  represents : columns.test.represents

theorem AttachedRow.first_row {δ : Mat k A N} {j : Fin N} {slots : List (Fin N)}
    (R : AttachedRow Z M X Y W δ j slots) :
    R.columns.test.f.val = R.columns.readF₀ (unary Z.F
      (-Rectifier.pair Z.source (R.read (offRow δ j slots)) R.there)) := by
  rw [← R.attach,R.columns.f_read]
  rfl

theorem AttachedRow.cone {δ : Mat k A N} {j : Fin N} {slots : List (Fin N)}
    (R : AttachedRow Z M X Y W δ j slots) : M.dg.IsCone X Y W :=
  ⟨R.columns.test,R.represents⟩

end
#print axioms offRow_at
#print axioms ConeColumns.hom_d
#print axioms AttachedRow.first_row
#print axioms AttachedRow.cone
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
