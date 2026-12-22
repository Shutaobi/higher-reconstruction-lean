import HigherReconstruction.LJWhole
import HigherReconstruction.KUChain

/-! The actual differential and the signed product of arbitrary mixed
Hom blocks, not just the endomorphism corners. -/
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


def linear (i j : Slot.{u}) (n : ℤ) :
    (Ch S i j).X n →ₗ[k] Letters k (Letter S) :=
  (Finsupp.lmapDomain k k (pos S i j n)).comp (B S i j n).repr.toLinearMap

theorem linear_apply (i j : Slot.{u}) (n : ℤ) (x : (Ch S i j).X n) :
    linear S i j n x = encode S i j n x :=
  (Finsupp.embDomain_eq_mapDomain _ _).symm

theorem differential (i j : Slot.{u}) (n : ℤ) (x : (Ch S i j).X n) :
    unary (raw S) (encode S i j n x) = encode S i j (n+1) ((Ch S i j).d n x) := by
  have e : (unary (raw S)).comp (linear S i j n) =
      (linear S i j (n+1)).comp ((Ch S i j).d n) := by
    apply (B S i j n).ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,linear_apply,linear_apply,
      encode_atom,unary_single]
    rfl
  rw [← linear_apply,← linear_apply]
  exact LinearMap.congr_fun e x

theorem closed_letter (i j : Slot.{u}) (n : ℤ) (z : cycles (Ch S i j) n) :
    unary (raw S) (encode S i j n z.val) = 0 := by
  rw [differential,← linear_apply,show (Ch S i j).d n z.val = 0 from z.property,map_zero]

theorem product (i j l : Slot.{u}) (p q : ℤ) (x : (Ch S i j).X p) (y : (Ch S j l).X q) :
    Rectifier.pair (raw S) (encode S i j p x) (encode S j l q y) =
      koszulSign k (p-1) • encode S i l (p+q) (D.dg.m rfl x y) := by
  have e : (Rectifier.pair (raw S)).compl₁₂ (linear S i j p) (linear S j l q) =
      koszulSign k (p-1) • (D.dg.m (a:=S.labels.obj l) (b:=S.labels.obj j) (c:=S.labels.obj i)
        (show p+q=p+q from rfl)).compr₂ (linear S i l (p+q)) := by
    apply (B S i j p).ext
    intro a
    apply (B S j l q).ext
    intro b
    rw [LinearMap.compl₁₂_apply,linear_apply,linear_apply,encode_atom,
      encode_atom,Rectifier.pair_single]
    simp only [raw,mult,pos,dif_pos True.intro,LinearMap.smul_apply,
      LinearMap.compr₂_apply,linear_apply]
  rw [← linear_apply,← linear_apply,← linear_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

#print axioms linear
#print axioms linear_apply
#print axioms differential
#print axioms closed_letter
#print axioms product
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
