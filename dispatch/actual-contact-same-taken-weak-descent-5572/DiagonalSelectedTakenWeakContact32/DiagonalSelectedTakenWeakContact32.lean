import HigherReconstruction.DiagonalSelectedTakenAmalgam32
import HigherReconstruction.PeifferJetTransferFiniteAffine32

/-! Read the exact captured residual equation (not a new analytic model)
through the one shared amalgam, with the weak finite-affine field input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV Singularity
open ContactDescent.Small.SelectedCells ContactDescent.Small.SelectedCells.FiniteTw
variable {k h : Type} [Field k] [Field h] [CharZero k]
variable {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Fintype J']
variable (D : Split k I J) (E : Split k I' J')
variable {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
    (A : SplitRecord D.normalized.cols F₀) (B : SplitRecord E.normalized.cols F₁)
variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}
variable {r : Route Z'.supported Z.supported} {T₀ : Z.supported.Obj}
    {a : AtRegular (S:=Z) (S':=Z') r D.normalized.cols E.normalized.cols T₀}
    {pre : Subfield k} (d : a.Taken A B pre h)
set_option maxRecDepth 6500

theorem taken_contact_finiteAffine32
    (ch : ChevalleyOpen k) (weak : ContactDescent.FiniteAffineRationalPoints32 k)
    (card : Fintype.card D.residual = Fintype.card E.residual)
    (odd : D.o.isSome = E.o.isSome)
    (hc : Contact (leftOver D E A B d).h (rightOver D E A B d).h) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  letI : _root_.Algebra d.p.base k := d.p.base.subtype.toAlgebra
  letI : _root_.Algebra d.p.base h := d.p.ι.toAlgebra
  obtain ⟨m,_,_,h₀,h₁⟩ := taken_same_amalgam32 D E A B d
  letI : _root_.Algebra k m.L := m.left.toAlgebra
  letI : _root_.Algebra h m.L := m.right.toAlgebra
  have hh : Contact (MvPowerSeries.map m.right (leftOver D E A B d).h)
      (MvPowerSeries.map m.right (rightOver D E A B d).h) :=
    ContactDescent.Disk.ascend m.L hc
  have hk : Contact (MvPowerSeries.map m.left D.regularSplit.h)
      (MvPowerSeries.map m.left E.regularSplit.h) := by
    rw [h₀,h₁]
    exact hh
  have hg : Contact D.regularSplit.h E.regularSplit.h :=
    ContactDescent.Disk.descend_labels_finiteAffine32 m.L ch weak card _ _ hk
  exact ⟨card,odd,D.residual_contact.trans (hg.trans E.residual_contact.symm)⟩

#print axioms taken_contact_finiteAffine32
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
