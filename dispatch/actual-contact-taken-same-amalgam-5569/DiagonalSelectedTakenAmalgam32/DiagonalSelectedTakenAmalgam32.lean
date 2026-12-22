import HigherReconstruction.DiagonalSelectedTwMixed
import HigherReconstruction.PeifferJetTransfer

/-! The particular countable-field packet of frozen §3.2 retains the
same two embeddings, and one common field simultaneously reads both
restored full equations and both residual restrictions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open MvPowerSeries
universe u v w z
variable {L : Type u} {k : Type v} {K : Type w}
    [Field L] [Field k] [Field K] [Algebra L k] [Algebra L K] {I : Type z}

theorem Amalgam.series_images32 (m : Amalgam L k K) (q : MvPowerSeries I L)
    (F : MvPowerSeries I k) (G : MvPowerSeries I K)
    (f : MvPowerSeries.map (algebraMap L k) q = F)
    (g : MvPowerSeries.map (algebraMap L K) q = G) :
    MvPowerSeries.map m.left F = MvPowerSeries.map m.right G :=
  (congrArg (MvPowerSeries.map m.left) f).symm.trans
    ((m.series L k K q).trans (congrArg (MvPowerSeries.map m.right) g))

#print axioms Amalgam.series_images32
end HigherReconstruction.ContactDescent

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

theorem taken_same_amalgam32 :
    letI : _root_.Algebra d.p.base k := d.p.base.subtype.toAlgebra
    letI : _root_.Algebra d.p.base h := d.p.ι.toAlgebra
    ∃ m : ContactDescent.Amalgam d.p.base k h,
      MvPowerSeries.map m.left D.regularSplit.potential =
        MvPowerSeries.map m.right (leftOver D E A B d).potential ∧
      MvPowerSeries.map m.left E.regularSplit.potential =
        MvPowerSeries.map m.right (rightOver D E A B d).potential ∧
      MvPowerSeries.map m.left D.regularSplit.h =
        MvPowerSeries.map m.right (leftOver D E A B d).h ∧
      MvPowerSeries.map m.left E.regularSplit.h =
        MvPowerSeries.map m.right (rightOver D E A B d).h := by
  letI : _root_.Algebra d.p.base k := d.p.base.subtype.toAlgebra
  letI : _root_.Algebra d.p.base h := d.p.ι.toAlgebra
  obtain ⟨m⟩ := ContactDescent.amalgamation d.p.base k h
  let q₀ := shrinkP d.p.base (axes D.y D.w D.o) d.p.U.f
  let q₁ := shrinkP d.p.base (axes E.y E.w E.o) d.p.V.f
  have h₀ : MvPowerSeries.map d.p.base.subtype q₀ = D.regularSplit.h := by
    dsimp only [q₀]
    rw [shrink_change,first_return D E A B d]
    exact splitF_read _ _ _ _
  have h₁ : MvPowerSeries.map d.p.base.subtype q₁ = E.regularSplit.h := by
    dsimp only [q₁]
    rw [shrink_change,second_return D E A B d]
    exact splitF_read _ _ _ _
  exact ⟨m,
    m.series_images32 d.p.U.f _ _ (first_return D E A B d) (first_recovered D E A B d).symm,
    m.series_images32 d.p.V.f _ _ (second_return D E A B d) (second_recovered D E A B d).symm,
    m.series_images32 q₀ _ _ h₀ rfl,
    m.series_images32 q₁ _ _ h₁ rfl⟩

#print axioms taken_same_amalgam32
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
