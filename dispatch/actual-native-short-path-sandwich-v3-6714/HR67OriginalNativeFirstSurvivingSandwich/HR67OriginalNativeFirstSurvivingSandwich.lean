import HigherReconstruction.HR67OriginalNativeFirstVertexComplement
import HigherReconstruction.HR67OriginalNativeFirstVertexJetProduct
import HigherReconstruction.HR67OriginalNativeShortMissEndpoints

/-! In the actual first-length path ring, the corner complementary
to the original free vertex is zero exactly when all the literal
short native paths avoiding that vertex have zero coefficients.
No claim about any external quotient kernel is used here. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical

private theorem nativeFirstJet_ite_decidable_irrel {α : Type*} {P : Prop}
    (d d' : Decidable P) (u v : α) :
    @ite α P d u v = @ite α P d' u v :=
  congrArg (fun h : Decidable P => @ite α P h u v) (Subsingleton.elim d d')

variable (k : Type) [Field k] {J : Type} (q : GradedQuiver (Option Unit) J)

local notation "B₁" => (OriginalNativeFirstJetRing k q)
local notation "L" => (pathLength (q:=q))
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "δ₁" => (originalNativeFirstVertexJet k q)
local notation "p₁" => (@Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁) (δ₁ none))

theorem originalNativeFirstJet_survivingSandwich_coeff (x : B₁) (p : JetQuotient.Short L 1) :
    (p₁ * x * p₁) p = if ¬ q.Visits none p.val.val then x p else 0 := by
  let d : B₁ := δ₁ (some ())
  have hv : p₁ = d := originalNativeFirstVertexJet_complement_free k q
  have he := originalNativeFirstShort_missNone_iff q p
  calc
    _ = (d * x * d) p := congrArg (fun a : B₁ => (a * x * a) p) hv
    _ = if p.val.val.start = some () ∧ finish q p.val.val.start p.val.val.arrows = some ()
        then x p else 0 := by
      have hc := originalNativeFirstVertexJet_sandwich_coeff (k:=k) (q:=q) (some ()) x p
      change (d * x * d) p = _ at hc
      exact hc.trans (nativeFirstJet_ite_decidable_irrel _ _ _ _)
    _ = _ := by
      by_cases h : ¬ q.Visits none p.val.val
      · rw [if_pos (he.mp h), if_pos h]
      · rw [if_neg (fun hp => h (he.mpr hp)), if_neg h]

theorem originalNativeFirstJet_survivingSandwich_zero_iff (x : B₁) :
    p₁ * x * p₁ = 0 ↔
      ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → x p = 0 := by
  constructor
  · intro h p hp
    have hz : (p₁ * x * p₁) p = 0 := congrFun h p
    have hc := originalNativeFirstJet_survivingSandwich_coeff k q x p
    exact (if_pos hp).symm.trans (hc.symm.trans hz)
  · intro h
    change ((p₁ * x * p₁ : B₁) : Jet₁) = (0 : Jet₁)
    funext p
    change (p₁ * x * p₁) p = 0
    refine (originalNativeFirstJet_survivingSandwich_coeff k q x p).trans ?_
    by_cases hp : ¬ q.Visits none p.val.val
    · exact (if_pos hp).trans (h p hp)
    · exact if_neg hp

#print axioms originalNativeFirstJet_survivingSandwich_coeff
#print axioms originalNativeFirstJet_survivingSandwich_zero_iff
end HigherReconstruction.FiniteQuotient.Recognition
