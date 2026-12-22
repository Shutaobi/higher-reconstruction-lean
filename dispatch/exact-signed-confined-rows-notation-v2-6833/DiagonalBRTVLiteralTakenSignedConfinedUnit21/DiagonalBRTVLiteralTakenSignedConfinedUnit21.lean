import HigherReconstruction.DiagonalSelectedTwSmallYoneda

/-! Read a supplied signed, strictly unital COS row family on one given
Taken. Its ordered unary quasi-isomorphisms are inputs. Only the already
proved simultaneous sign transport and confinement are used here; this
does not construct the COS unit or assert COSmany. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation HHBarMap

variable {k h : Type} [Field k] [Field h] {I I' : Type}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {R R' : Type} [CommRing R] [CommRing R']
  [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {b : I → FormalDiagonalHessian.P k I} {b' : I' → FormalDiagonalHessian.P k I'}
  {r : Route W.supported Z.supported} {T : Z.supported.Obj}
  {a : AtRegular (S:=Z) (S':=W) r b b' T}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]
  {A : SplitRecord b J₀} {B : SplitRecord b' J₁} {pre : Subfield k}
  (q : a.Taken A B pre h)
  (C : Category.{0,0,1} h) (X : ShiftRows.Slot.{0} → C.Obj)

local notation "Hq" => a.rows.some.matrixIncidence
local notation "gq" => a.rows.some.labels.degree
local notation "uq" => a.rows.some.unitLabel
local notation "Dₓ" => FiniteTw.choose C X

theorem confined_unit_of_signed_taken_rows21
    (f : Composable.HomRows Hq gq C X)
    (identity : ∀ i, Composable.encode Dₓ f [uq i] =
      Grid.put Dₓ i i 0 (C.dg.id (X i)))
    (higher : ∀ w i j (p : Incidence.Path Hq i j w) (ne : w ≠ []),
      (∃ x, uq x ∈ w) → w.length ≠ 1 → f w i j p ne = 0)
    (signed : Composable.Rows Hq gq (-((q.p.Q.change q.p.ι).base))
      (-(Grid.raw Dₓ)) (Composable.encode Dₓ f))
    (first : ∀ i j, _root_.HigherReconstruction.DiagonalTower.Quasi
      (Composable.firstChain Dₓ f q.p.all_rows
      (Composable.rows_neg_iff.mp signed) i j)) :
    ∃ L : Table.{0,0,0} h ShiftRows.Slot.{0},
      Nonempty (Composable.UnitData (Confine.grid L) q.p.all_rows) := by
  let u : Composable.UnitData Dₓ q.p.all_rows :=
    ⟨f,identity,higher,Composable.rows_neg_iff.mp signed,first⟩
  exact ⟨C.dg.full X,⟨Confine.data u⟩⟩

#print axioms confined_unit_of_signed_taken_rows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end
