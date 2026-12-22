import HigherReconstruction.DiagonalSection31DROriginalFixedStrictTrunc31
import HigherReconstruction.DiagonalSection31DROriginalHochSideOps31
import HigherReconstruction.DiagonalSection31DROriginalFixedStrictForms31

/-! The two genuine all-simplex maps of the fixed Hochschild roof.
On forms both maps are the original degreewise cut map tensored by
the identity. In particular the even endpoint is the SAME already
installed hochMC model. No inverse is supplied or manufactured here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {W : ℕ} {j : Side} {R : Module.End k (Arrays P)}

def originalHochSideMC31 (P : Palette k I) (j : Side) (W : ℕ) : SetData :=
  locus (originalHochSideOps31 P j W)

theorem originalHochSideMC_even31 (P : Palette k I) (W : ℕ) :
    originalHochSideMC31 P .even W = hochMC P W := rfl

private def originalFixedStrictForms31 (H : DRData P .fixed j (W:ℤ) R) :
    Ops.FixedRoofStrict31 (originalHochSideOps31 P .fixed W) (originalHochSideOps31 P j W) where
  cut p m := IntervalQuotient.mapFixedTrunc31 H p m
  down := by
    intro p i j h x
    exact IntervalQuotient.mapFixedTrunc_down31 H p (i:=i) (j:=j) h x
  commuteD p m x := (IntervalQuotient.mapFixedTrunc_d31 H (p+1) m x).symm
  commuteB p q m x y := (IntervalQuotient.mapFixedTrunc_signedB31 H p q m x y).symm

private def originalFixedStrictMCMap31 (H : DRData P .fixed j (W:ℤ) R) :
    Map (originalHochSideMC31 P .fixed W) (originalHochSideMC31 P j W) where
  app _ z := ⟨(originalFixedStrictForms31 H).onZero31 z.val,
    (originalFixedStrictForms31 H).onZero_mc31 z.property⟩
  natural u z := Subtype.ext ((originalFixedStrictForms31 H).onZero_pull31 u z.val).symm

def originalFixedToOddMCMap31 (P : Palette k I) (W : ℕ) :
    Map (originalHochSideMC31 P .fixed W) (originalHochSideMC31 P .odd W) :=
  originalFixedStrictMCMap31 (inclusion_DR P (W:ℤ))

def originalFixedToEvenMCMap31 (P : Palette k I) (W : ℕ) :
    Map (originalHochSideMC31 P .fixed W) (hochMC P W) :=
  originalFixedStrictMCMap31 (literal_DR P (W:ℤ))

theorem originalFixedToOddMCMap_at31 (P : Palette k I) (W n a m : ℕ)
    (z : (originalHochSideMC31 P .fixed W).obj n) :
    ((((originalFixedToOddMCMap31 P W).app n z).val a).val m) =
      (IntervalQuotient.fixedToOddTrunc31 P (W:ℤ) (-(a:ℤ)+1) m).rTensor
        ↥(piece k n a) ((z.val a).val m) :=
  (originalFixedStrictForms31 (inclusion_DR P (W:ℤ))).onZero_at31 (n:=n) z.val a m

theorem originalFixedToEvenMCMap_at31 (P : Palette k I) (W n a m : ℕ)
    (z : (originalHochSideMC31 P .fixed W).obj n) :
    ((((originalFixedToEvenMCMap31 P W).app n z).val a).val m) =
      (IntervalQuotient.fixedToEvenTrunc31 P (W:ℤ) (-(a:ℤ)+1) m).rTensor
        ↥(piece k n a) ((z.val a).val m) :=
  (originalFixedStrictForms31 (literal_DR P (W:ℤ))).onZero_at31 (n:=n) z.val a m

#print axioms originalHochSideMC_even31
#print axioms originalFixedToOddMCMap31
#print axioms originalFixedToEvenMCMap31
#print axioms originalFixedToOddMCMap_at31
#print axioms originalFixedToEvenMCMap_at31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
