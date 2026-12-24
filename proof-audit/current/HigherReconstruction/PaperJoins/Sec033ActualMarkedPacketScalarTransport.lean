import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.PeifferCountPacket

/-! Coefficient change reflects and preserves the exact period-translation
equations on ANY input slot; no path or completed module is changed here.
Both physical flat rows receive the same u-power. This is the algebraic
part of the common marked countable packet, not its original-field producer. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular Characteristic.Unfold
open scoped Classical
variable {k K A B I : Type*} [Field k] [Field K]
set_option maxHeartbeats 750000

theorem rowChange_lmapDomain33 (ι : k →+* K) (f : A → B) (x : Letters k A) :
    rowChange ι B (Finsupp.lmapDomain k k f x) =
      Finsupp.lmapDomain K K f (rowChange ι A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i a =>
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,row_single]

theorem rowChange_relativeShift33 (ι : k →+* K) (n : ℤ)
    (x : Letters k (B×ℤ)) :
    rowChange ι (B×ℤ) (Characteristic.Unfold.shift n x) =
      Characteristic.Unfold.shift n (rowChange ι (B×ℤ) x) := by
  exact rowChange_lmapDomain33 ι (fun b : B×ℤ => (b.1,b.2+n)) x

theorem relativePeriodArray_change_iff33 (ι : k →+* K) (s : ℤ)
    (f : List (A×ℤ) → Letters k (B×ℤ)) :
    RelativePeriodArray33 s (fun w => rowChange ι (B×ℤ) (f w)) ↔
      RelativePeriodArray33 s f := by
  constructor
  · intro h l r a i n
    apply row_inj ι
    rw [rowChange_relativeShift33]
    exact h l r a i n
  · intro h l r a i n
    rw [←rowChange_relativeShift33]
    exact congrArg (rowChange ι (B×ℤ)) (h l r a i n)

variable [Fintype I]
theorem endom_uPow_smul33 (ι : k →+* K) (n : ℤ) (x : ordinary k I) :
    endom ι I (uPow k I n • x) = uPow K I n • endom ι I x := by
  change changeRing I (periods ι I) (uPow k I n • x) = _
  rw [change_smul]
  have h : periods ι I (uPow k I n) = uPow K I n := by
    rw [uPow,uPow,single,map_one]
  rw [h]
  rfl

def flatPeriodPow33 (n : ℤ) (x : Square.Flat k I) : Square.Flat k I :=
  (uPow k I n • x.1,uPow k I n • x.2)

theorem flatPeriodPow_change33 (ι : k →+* K) (n : ℤ) (x : Square.Flat k I) :
    flat ι I (flatPeriodPow33 n x) = flatPeriodPow33 n (flat ι I x) :=
  Prod.ext (endom_uPow_smul33 ι n x.1) (endom_uPow_smul33 ι n x.2)

/-- sigma is a field-independent labelled period action. At the actual
source it comes from the two-step shift on degree-basis labels. -/
def MarkedSourceRows33 (sigma : ℤ → A → A) (m : Ops k A) : Prop :=
  ∀ (n : ℤ) (l r : List A) (a : A),
    m (l++sigma n a::r) = Finsupp.lmapDomain k k (sigma n) (m (l++a::r))

def MarkedActualOutRows33 (sigma : ℤ → A → A) (F : Rows k I A) : Prop :=
  ∀ (n : ℤ) (l r : List A) (a : A),
    F (l++sigma n a::r) = flatPeriodPow33 n (F (l++a::r))

theorem markedSourceRows_change_iff33 (ι : k →+* K) (sigma : ℤ → A → A)
    (m : Ops k A) :
    MarkedSourceRows33 sigma (ops ι m) ↔ MarkedSourceRows33 sigma m := by
  constructor
  · intro h n l r a
    apply row_inj ι
    rw [rowChange_lmapDomain33]
    exact h n l r a
  · intro h n l r a
    change rowChange ι A (m (l++sigma n a::r)) =
      Finsupp.lmapDomain K K (sigma n) (rowChange ι A (m (l++a::r)))
    rw [←rowChange_lmapDomain33]
    exact congrArg (rowChange ι A) (h n l r a)

theorem markedActualOutRows_change_iff33 (ι : k →+* K) (sigma : ℤ → A → A)
    (F : Rows k I A) :
    MarkedActualOutRows33 sigma (changeRows ι F) ↔ MarkedActualOutRows33 sigma F := by
  constructor
  · intro h n l r a
    apply flat_inj ι
    rw [flatPeriodPow_change33]
    exact h n l r a
  · intro h n l r a
    change flat ι I (F (l++sigma n a::r)) = flatPeriodPow33 n (flat ι I (F (l++a::r)))
    rw [←flatPeriodPow_change33]
    exact congrArg (flat ι I) (h n l r a)

def ActualOutStrict33 (u : A) (F : Rows k I A) : Prop :=
  F [u]=(1,0) ∧ ∀ w,u∈w → 2≤w.length → F w=0

theorem actualOutStrict_change_iff33 (ι : k →+* K) (u : A) (F : Rows k I A) :
    ActualOutStrict33 u (changeRows ι F) ↔ ActualOutStrict33 u F := by
  constructor
  · intro h
    constructor
    · apply flat_inj ι
      rw [flat_unit]
      exact h.1
    · intro w hu hw
      apply flat_inj ι
      rw [map_zero]
      exact h.2 w hu hw
  · intro h
    constructor
    · change flat ι I (F [u]) = _
      rw [h.1,flat_unit]
    · intro w hu hw
      change flat ι I (F w)=0
      rw [h.2 w hu hw,map_zero]

variable {e : Bool} {J : ℤ → Type} [∀ n,Fintype (J n)] {C : Type*} [Fintype C]
namespace Packet

/-- Additional equations on the SAME validated coefficient packet. Its
degree-basis period action sigma is unchanged over every field. -/
structure PeriodMarked33 (D : Packet k I C e J) (sigma : ℤ → Sigma J → Sigma J)
    (u : Sigma J) : Prop where
  source : MarkedSourceRows33 sigma D.m
  left : MarkedActualOutRows33 sigma D.left.out
  right : MarkedActualOutRows33 sigma D.right.out
  leftUnit : ActualOutStrict33 u D.left.out
  rightUnit : ActualOutStrict33 u D.right.out

omit [(n : ℤ) → Fintype (J n)] in
theorem periodMarked_change_iff33 (D : Packet k I C e J)
    (sigma : ℤ → Sigma J → Sigma J) (u : Sigma J) (ι : k →+* K) :
    (D.change ι).PeriodMarked33 sigma u ↔ D.PeriodMarked33 sigma u := by
  constructor
  · intro h
    exact ⟨(markedSourceRows_change_iff33 ι sigma D.m).mp h.source,
      (markedActualOutRows_change_iff33 ι sigma D.left.out).mp h.left,
      (markedActualOutRows_change_iff33 ι sigma D.right.out).mp h.right,
      (actualOutStrict_change_iff33 ι u D.left.out).mp h.leftUnit,
      (actualOutStrict_change_iff33 ι u D.right.out).mp h.rightUnit⟩
  · intro h
    exact ⟨(markedSourceRows_change_iff33 ι sigma D.m).mpr h.source,
      (markedActualOutRows_change_iff33 ι sigma D.left.out).mpr h.left,
      (markedActualOutRows_change_iff33 ι sigma D.right.out).mpr h.right,
      (actualOutStrict_change_iff33 ι u D.left.out).mpr h.leftUnit,
      (actualOutStrict_change_iff33 ι u D.right.out).mpr h.rightUnit⟩

theorem transport_periodMarked33 (D : Packet k I C e J)
    (h : D.Valid) (u : Sigma J) (sigma : ℤ → Sigma J → Sigma J)
    (hm : D.PeriodMarked33 sigma u) (ext : Universal k K) :
    ∃ L : Subfield k, Countable L ∧
      ∃ (D₀ : Packet L I C e J) (ι : L →+* K),
        D₀.change L.subtype = D ∧ D₀.Valid ∧ (D₀.change ι).Valid ∧
          D₀.PeriodMarked33 sigma u ∧ (D₀.change ι).PeriodMarked33 sigma u := by
  obtain ⟨L,hL,D₀,ι,ha,hv,hv'⟩ := D.transport h ext
  have h₀ : D₀.PeriodMarked33 sigma u :=
    (periodMarked_change_iff33 D₀ sigma u L.subtype).mp (ha.symm ▸ hm)
  exact ⟨L,hL,D₀,ι,ha,hv,hv',h₀,(periodMarked_change_iff33 D₀ sigma u ι).mpr h₀⟩

end Packet
#print axioms relativePeriodArray_change_iff33
#print axioms flatPeriodPow_change33
#print axioms markedSourceRows_change_iff33
#print axioms markedActualOutRows_change_iff33
#print axioms actualOutStrict_change_iff33
#print axioms Packet.transport_periodMarked33
end HigherReconstruction.ContactDescent.Small
