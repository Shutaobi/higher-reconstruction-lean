import HigherReconstruction.GZJetHZero
import HigherReconstruction.HR67GZOriginalDifferentialRowLengthSupport

/-! The original literal degree-zero quotient admits its unmodified
length ≤ 1 jet: no boundary from degree −1 changes either coefficient.
This uses the actual same differential and no h-count estimate. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} [Fintype J]
  (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "len₀" => (pathLength (q:=PCDual.GZ.gamma q))

theorem originalNativeHZero_firstLengthCut_boundary
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    boundariesZero E ≤ LinearMap.ker (JetQuotient.cut (k:=k) len₀ 1) := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  let len : (Γq).Path → ℕ := fun z => z.arrows.length
  have hclose : CompletedQuotient.Agree len 1 (extendLinear (-1) x) 0 := by
    intro z hz
    change z.arrows.length < 1 at hz
    have hn : z.arrows.length = 0 := by omega
    have hnil : z.arrows = [] := List.length_eq_zero_iff.mp hn
    have hd : degree I (Letter I J) Γq z = 0 := by
      change -(wordDegree Γq z.arrows : ℤ) = 0
      exact (congrArg (fun w : List (Letter I J) => -(wordDegree Γq w : ℤ)) hnil).trans
        (rfl : -(wordDegree Γq ([] : List (Letter I J)) : ℤ) = 0)
    change (if h : degree I (Letter I J) Γq z = -1 then x ⟨z,h⟩ else 0) = 0
    exact dif_neg (by omega)
  have hp : len p.val.val < 1 + 1 := Nat.lt_succ_of_le p.property
  have e := (originalNativeDifferential_raises_length E W normal rev timeRows)
    1 (extendLinear (-1) x) 0 hclose p.val.val hp
  change E.d (extendLinear (-1) x) p.val.val = 0
  exact e.trans (congrFun (map_zero E.d) p.val.val)

/-- The cut on actual quotient classes; the jet is not divided by a
second, putative degree-one subspace. -/
def originalNativeHZero_firstLengthCut
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) : HZero E →ₗ[k] JetQuotient.Jet len₀ k 1 :=
  (boundariesZero E).liftQ (JetQuotient.cut len₀ 1)
    (originalNativeHZero_firstLengthCut_boundary E W normal rev timeRows)

theorem originalNativeHZero_firstLengthCut_mk
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (x : PathDegree Γq 0 → k) :
    originalNativeHZero_firstLengthCut E W normal rev timeRows ((boundariesZero E).mkQ x) =
      JetQuotient.cut len₀ 1 x := rfl

theorem originalNativeHZero_firstLengthCut_surjective
    (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    Function.Surjective (originalNativeHZero_firstLengthCut E W normal rev timeRows) := by
  intro y
  refine ⟨(boundariesZero E).mkQ (JetQuotient.extend len₀ 1 y), ?_⟩
  exact (originalNativeHZero_firstLengthCut_mk E W normal rev timeRows _).trans
    (JetQuotient.cut_extend len₀ 1 y)

#print axioms originalNativeHZero_firstLengthCut_boundary
#print axioms originalNativeHZero_firstLengthCut_mk
#print axioms originalNativeHZero_firstLengthCut_surjective
end HigherReconstruction.PCDual.GZ.Literal
end
