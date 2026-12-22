import HigherReconstruction.HHBarCharBiLengthSlice

/-! The exact quotient of consecutive two-ended length steps is the
fixed-length slice of the existing algebraic word carrier, via the
original coefficient filter and actual inclusion. No completion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

def actualBarLengthStep (k A : Type*) [Field k] (n : ℕ) : Submodule k (V k A) :=
  AtLeast k A 2 ⊓ upperWords k A (n+2)

def actualBarPrevious (k A : Type*) [Field k] (n : ℕ) :
    Submodule k ↥(actualBarLengthStep k A n) :=
  (upperWords k A (n+1)).comap (actualBarLengthStep k A n).subtype

theorem exactLengthWords_toStep {n : ℕ} {x : V k A}
    (hx : x ∈ exactLengthWords k A (n+2)) : x ∈ actualBarLengthStep k A n := by
  refine ⟨?_,?_⟩
  · exact supported_imp (P := fun w => w.length = n+2) hx (by intro w hw; omega)
  · exact supported_imp (P := fun w => w.length = n+2) hx (by intro w hw; omega)

def actualTopInclude (n : ℕ) :
    ↥(exactLengthWords k A (n+2)) →ₗ[k] ↥(actualBarLengthStep k A n) :=
  LinearMap.codRestrict (actualBarLengthStep k A n) (exactLengthWords k A (n+2)).subtype
    (fun z => exactLengthWords_toStep z.property)

def actualTopMap (n : ℕ) :
    ↥(actualBarLengthStep k A n) →ₗ[k] ↥(exactLengthWords k A (n+2)) :=
  (lengthRead (n+2)).comp (actualBarLengthStep k A n).subtype

theorem actualTopMap_section (n : ℕ) (z : exactLengthWords k A (n+2)) :
    actualTopMap n (actualTopInclude n z) = z :=
  Subtype.ext (lengthPick_fixed z.property)

theorem actualTopMap_ker (n : ℕ) :
    LinearMap.ker (actualTopMap (k:=k) (A:=A) n) = actualBarPrevious k A n := by
  ext x
  constructor
  · intro hx
    have hre : lengthPick (n+2) x.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hu : x.val ∈ upperWords k A (n+2) := (Submodule.mem_inf.mp x.property).2
    have h := lengthPick_remainder hu
    rw [hre,sub_zero] at h
    exact h
  · intro hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact lengthPick_lower_zero hx

def actualTopFromQuotient (n : ℕ) :
    (↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) →ₗ[k]
      ↥(exactLengthWords k A (n+2)) :=
  (actualBarPrevious k A n).liftQ (actualTopMap n) (actualTopMap_ker n).symm.le

def actualTopIntoQuotient (n : ℕ) :
    ↥(exactLengthWords k A (n+2)) →ₗ[k]
      (↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) :=
  (actualBarPrevious k A n).mkQ.comp (actualTopInclude n)

theorem actualTopFromQuotient_mk (n : ℕ) (z : actualBarLengthStep k A n) :
    actualTopFromQuotient n (Submodule.Quotient.mk z) = actualTopMap n z :=
  Submodule.liftQ_apply _ _ _

def actualBarLengthQuotient (n : ℕ) :
    (↥(actualBarLengthStep k A n) ⧸ actualBarPrevious k A n) ≃ₗ[k]
      ↥(exactLengthWords k A (n+2)) where
  toFun := actualTopFromQuotient n
  invFun := actualTopIntoQuotient n
  left_inv := by
    intro z
    refine Submodule.Quotient.induction_on _ z (fun x => ?_)
    have hu : x.val ∈ upperWords k A (n+2) := (Submodule.mem_inf.mp x.property).2
    have hneg : lengthPick (n+2) x.val - x.val ∈ upperWords k A (n+1) := by
      rw [← neg_sub]
      exact (upperWords k A (n+1)).neg_mem (lengthPick_remainder hu)
    have hx : actualTopInclude n (actualTopMap n x) - x ∈ actualBarPrevious k A n := hneg
    calc
      _ = Submodule.Quotient.mk (actualTopInclude n (actualTopMap n x)) :=
        congrArg (actualTopIntoQuotient n) (actualTopFromQuotient_mk n x)
      _ = _ := (Submodule.Quotient.eq _).mpr hx
  right_inv z :=
    (actualTopFromQuotient_mk n (actualTopInclude n z)).trans (actualTopMap_section n z)
  map_add' _ _ := map_add (actualTopFromQuotient n) _ _
  map_smul' _ _ := map_smul (actualTopFromQuotient n) _ _

#print axioms exactLengthWords_toStep
#print axioms actualTopMap_ker
#print axioms actualTopFromQuotient_mk
#print axioms actualBarLengthQuotient
end HigherReconstruction.Characteristic.DiagonalBar
