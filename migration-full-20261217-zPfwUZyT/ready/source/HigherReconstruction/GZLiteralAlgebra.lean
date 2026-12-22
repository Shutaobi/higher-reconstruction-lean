import HigherReconstruction.GZLiteralRing
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

/-- Differential on literal finitely supported tests. Its transpose is
continuous in the path coefficient product topology. The coderivation
equation concerns the explicit path cuts, not a chosen algebra model. -/
structure Differential (q : GradedQuiver I J) where
  d : Module.End k (Test k I J q)
  sq : ∀ x, d (d x) = 0
  shift : ∀ {n x}, x ∈ inDegree k I J q n → d x ∈ inDegree k I J q (n-1)
  coderivation : ∀ x, delta (d x) =
    ((discrete k I J q d sq shift).tensor (discrete k I J q d sq shift)).d (delta x)

namespace Differential
variable (D : Differential (k:=k) q)

abbrev tests := discrete k I J q D.d D.sq D.shift

def coproduct : Arrow D.tests (D.tests.tensor D.tests) :=
  ⟨delta,delta_grade rfl,D.coderivation⟩

theorem degree_zero {x : Dual k (Test k I J q)}
    (h : ∀ p : q.Path, p.arrows ≠ [] → chart.values x p = 0) :
    x ∈ D.tests.pc.C 0 := by
  apply (D.tests.pc_mem).mpr
  suffices e : x = x.comp (pick k I J q 0) from LinearMap.congr_fun e
  apply Finsupp.lhom_ext
  intro p a
  have ha : Finsupp.single p a = a • test k I J q p := by simp [test,Finsupp.smul_single]
  change x (Finsupp.single p a) = x (pick k I J q 0 (Finsupp.single p a))
  rw [ha,map_smul,map_smul,pick_test]
  split
  · rw [map_smul]
  · rw [smul_zero,map_zero]
    have he : p.arrows ≠ [] := fun h' => ‹degree I J q p ≠ 0› (by simp [degree,CompletedPathProduct.wordDegree,h'])
    rw [← chart_test,h p he,smul_zero]

theorem vertex_graded (e : I) : vertex (k:=k) (q:=q) e ∈ D.tests.pc.C 0 :=
  D.degree_zero (by intro p h; simp [vertex,h])

theorem unit_graded : unit (k:=k) (q:=q) ∈ D.tests.pc.C 0 :=
  D.degree_zero (by intro p h; simp [unit,h])

def algebra (e : I) : AlgebraData D.tests where
  μ := D.coproduct.pc
  continuous := D.coproduct.pc_continuous
  assoc := assoc
  e := vertex e
  grade := D.vertex_graded e
  closed := D.tests.pc_nonpos (by decide : (0:ℤ) < 0+1)
    (D.tests.pc.shift (D.vertex_graded e))
  idem := vertex_idem e

def pc (e : I) : Ordinary.PC k where
  space := Cell.of D.tests
  data := D.algebra e
  unit := {
    one := unit
    grade := D.unit_graded
    left := by intro x; rw [AlgebraData.mul_eq]; exact unit_left x
    right := by intro x; rw [AlgebraData.mul_eq]; exact unit_right x }

def pathChart (e : I) : PathChart q e (D.pc e).data where
  toChart := chart
  degree := chart_grade rfl
  vertex := by intro p; exact LinearEquiv.apply_symm_apply chart.values _
    |> fun h => congrFun h p
  product := product_eq

#print axioms pathChart
#print axioms pc
end Differential
end HigherReconstruction.PCDual.GZ.Literal

