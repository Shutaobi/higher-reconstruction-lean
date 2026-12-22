import HigherReconstruction.LFAssemble

/-! The actual full, split, contracted Koszul model provides the entire
source Up. No second choice of source Taylor rows or inclusion of cycles. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SplitRecord
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide Native
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 32000
set_option maxRecDepth 2300
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} (A : SplitRecord b J)
local notation "Kdg" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)
variable (live : Nontrivial (COS.H (Assemble.dg (HExt.model b false)) 0))
local notation "V" => (SplitRecord.origin (k:=k) (I:=I) (b:=b) live)

def signedRows : Words k (Sigma J) →ₗ[k] (Kdg).T :=
  changePhase (susp J) (real A.t)

theorem recover (l : List (Sigma J)) :
    flatMap b (A.signedRows (word l)) = koszulSign k (degree (susp J) l + 1) • A.out l := by
  rw [signedRows,changed_word (D:=Kdg),map_smul,flat_row]

theorem signed_grade : COS.Back.Weight Kdg (susp J) 1 A.signedRows :=
  changed_grade (D:=Kdg) _ (real_grade A.t)

theorem signed_nil : A.signedRows (word []) = 0 := by
  rw [signedRows,changed_word (D:=Kdg),real_nil,smul_zero]

theorem signed_unit : A.signedRows (word [⟨0,A.u⟩]) = 1 := by
  have hg := A.signed_grade [⟨0,A.u⟩]
  have e : degree (susp J) [⟨0,A.u⟩] + 1 = 0 := by simp [degree,susp]
  rw [e] at hg
  apply detect hg (Kdg).valid.unit
  rw [A.recover,e,sign_zero,one_smul,A.unital.1,Native.read_unit]

theorem signed_higher (l : List (Sigma J)) (hu : (⟨0,A.u⟩ : Sigma J) ∈ l)
    (hl : 2 ≤ l.length) : A.signedRows (word l) = 0 := by
  apply detect (A.signed_grade l) (Submodule.zero_mem _)
  rw [A.recover,A.unital.2 l hu hl,smul_zero,map_zero]

theorem signed_read (a : Sigma J) :
    ∃ (n : ℤ) (x : COS.H Kdg n),
      (A.frame live).mark (Finsupp.single a 1) = DFinsupp.single n x ∧
      A.signedRows (word [a]) = koszulSign k n • (A.chosen n x).val := by
  obtain ⟨n,j⟩ := a
  refine ⟨n,A.value n j,A.read live n j,?_⟩
  rw [signedRows,changed_word (D:=Kdg),
    show degree (susp J) [⟨n,j⟩] + 1 = n by simp [degree,susp],A.chosen_letter]

variable (P₀ : Coordinates (k:=k) (SplitRecord.origin (b:=b) live))

def actualUp : Up (X:=V) P₀ (A.frame live).conjugate :=
  Up.from_rows (X:=V) P₀ (A.frame live) A.chosen A.chosen_mark A.signedRows
    A.signed_nil A.signed_grade A.signed_unit A.signed_higher (m:=A.m) rfl
    (changed_eqn (D:=Kdg) _ A.minimal (plus A.t A.minimal)) (A.signed_read live)

theorem all_columns (l : List (Sigma J)) :
    flatMap b (P₀.r ((A.actualUp live P₀).f l)) =
      koszulSign k (degree (susp J) l + 1) • A.out l := by
  change flatMap b (P₀.r (P₀.r.symm (A.signedRows (word l)))) = _
  rw [LinearEquiv.apply_symm_apply,A.recover]

#print axioms signedRows
#print axioms recover
#print axioms signed_grade
#print axioms signed_nil
#print axioms signed_unit
#print axioms signed_higher
#print axioms signed_read
#print axioms actualUp
#print axioms all_columns
end HigherReconstruction.ContactDescent.Small.SplitRecord
end
