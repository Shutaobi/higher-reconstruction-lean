import HigherReconstruction.LKProduct
import HigherReconstruction.LKEvaluate

/-! Binary compatibility and both marked shift identities are outputs
of the very same mixed projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable {S} {M : Ops k S.labels.Label}
namespace Projection
variable (F : Projection S M) (m : ContactDescent.Small.Minimal S.labels.degree M)

def transfer : Rectifier k (Letter S) S.labels.Label :=
  ⟨g S,S.labels.degree,raw S,M,F.f,F.chain⟩

include F m in
theorem chain_two (i j l : Slot.{u}) (p q : ℤ) (x : cycles (Ch S i j) p)
    (y : cycles (Ch S j l) q) :
    unary F.f (Rectifier.pair (raw S) (encode S i j p x.val) (encode S j l q y.val)) =
      Rectifier.pair M (S.row i j p (DiagonalClasses.cls (Ch S i j) p x))
        (S.row j l q (DiagonalClasses.cls (Ch S j l) q y)) := by
  have e := F.transfer.two (x:=encode S i j p x.val) (y:=encode S j l q y.val)
    (closed_letter S i j p x) (closed_letter S j l q y)
  have z (a : Letters k S.labels.Label) : unary M a = 0 := S.unary_zero M m a
  simp only [transfer,F.read,z,add_zero] at e
  exact e

include F m in
theorem binary : S.Binary M := by
  intro i j l p q n he a b
  subst n
  obtain ⟨x,rfl⟩ := (exacts (Ch S i j) p).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (exacts (Ch S j l) q).mkQ_surjective b
  change evaluate M [] [S.row i j p (DiagonalClasses.cls (Ch S i j) p x),
    S.row j l q (DiagonalClasses.cls (Ch S j l) q y)] =
    koszulSign k (p-1) • S.row i l (p+q)
      (D.dg.comp rfl (DiagonalClasses.cls (Ch S i j) p x) (DiagonalClasses.cls (Ch S j l) q y))
  rw [Rectifier.eval_pair,← F.chain_two m i j l p q x y,product,map_smul,
    Table.comp_cls]
  exact congrArg (fun v => koszulSign k (p-1) • v)
    (F.read i l (p+q) (D.dg.zcomp rfl x y))

include F m in
theorem shift (i : Slot.{u}) :
    (S.shiftRow i).Valid S.matrixIncidence S.labels.degree (orig i) i i.2.down
      (negBit (i.2.down-1)) (negBit (-i.2.down-1)) M := S.valid m (F.binary m) i

#print axioms transfer
#print axioms chain_two
#print axioms binary
#print axioms shift
end Projection
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
