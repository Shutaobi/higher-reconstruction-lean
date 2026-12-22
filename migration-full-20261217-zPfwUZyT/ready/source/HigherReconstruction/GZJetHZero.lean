
import HigherReconstruction.GZJetQuotientTopology
import HigherReconstruction.GZSandwichGammaImage
import HigherReconstruction.GZLiteralFiniteCut
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def extendLinear (n : ℤ) : (PathDegree q n → k) →ₗ[k] (q.Path → k) where
  toFun := extendDegree (degree I J q) n
  map_add' x y := by funext p; by_cases h : degree I J q p = n <;> simp [extendDegree,h]
  map_smul' c x := by funext p; by_cases h : degree I J q p = n <;> simp [extendDegree,h]

def degreeProjection (n : ℤ) : (q.Path → k) →ₗ[k] (PathDegree q n → k) :=
  LinearMap.pi fun p => LinearMap.proj p.val

def restrictedDifferential (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    (PathDegree q n → k) →ₗ[k] (PathDegree q (n+1) → k) :=
  (degreeProjection (n+1)).comp (E.d.comp (extendLinear n))

theorem negative_grade_zero (p : q.Path) : degree I J q p ≠ 1 := by
  unfold degree
  omega

theorem degreeZero_closed (E : CoefficientDifferential (k:=k) q) (x : PathDegree q 0 → k) :
    E.d (extendLinear 0 x) = 0 := by
  apply funext
  intro p
  have h : homogeneous 0 (extendLinear 0 x) := fun p hp => dif_neg hp
  exact E.grade 0 _ h p (negative_grade_zero p)

def boundariesZero (E : CoefficientDifferential (k:=k) q) : Submodule k (PathDegree q 0 → k) :=
  LinearMap.range ((degreeProjection 0).comp (E.d.comp (extendLinear (-1))))

abbrev HZero (E : CoefficientDifferential (k:=k) q) := (PathDegree q 0 → k) ⧸ boundariesZero E

def pathLength (p : PathDegree q 0) : ℕ := p.val.arrows.length

theorem boundaryZero_closed (E : CoefficientDifferential (k:=k) q) :
    @IsClosed _ (JetQuotient.sourceTopology k (PathDegree q 0)) (boundariesZero E : Set _) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  rw [JetQuotient.source_is_pi]
  exact diff_degree_closed_actual E (-1)

variable [Fintype I] [Fintype J]

theorem finite_zero_short (n : ℕ) : Finite (JetQuotient.Short (pathLength (q:=q)) n) := by
  letI := finite_short q n
  exact Finite.of_injective (fun p : JetQuotient.Short (pathLength (q:=q)) n =>
    (⟨p.val.val,p.property⟩ : Short q n))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Short q n => z.val) h)))

def h0JetComparison (E : CoefficientDifferential (k:=k) q) :
    HZero E ≃ₗ[k] JetQuotient.Limit (pathLength (q:=q)) (boundariesZero E) :=
  JetQuotient.compareEquiv _ _ (boundaryZero_closed E)

def h0JetHomeomorph (E : CoefficientDifferential (k:=k) q) :
    @Homeomorph _ _ (JetQuotient.quotientTopology (boundariesZero E))
      (JetQuotient.limitTopology pathLength (boundariesZero E)) :=
  JetQuotient.compareHomeomorph _ _ (finite_zero_short (q:=q)) (boundaryZero_closed E)

omit [Fintype I] [Fintype J] in
@[simp] theorem h0JetClass (E : CoefficientDifferential (k:=k) q) (x : PathDegree q 0 → k) (n : ℕ) :
    (h0JetComparison E ((boundariesZero E).mkQ x)).val n =
      ((boundariesZero E).map (JetQuotient.cut pathLength n)).mkQ
        (JetQuotient.cut pathLength n x) := rfl

#print axioms degreeZero_closed
#print axioms boundaryZero_closed
#print axioms h0JetHomeomorph
#print axioms h0JetClass
end HigherReconstruction.PCDual.GZ.Literal

