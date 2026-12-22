
import HigherReconstruction.GZJetJacobiFinal
import HigherReconstruction.GJEquiv
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def homogeneousModule (n : ℤ) : Submodule k (q.Path → k) where
  carrier := {x | homogeneous n x}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy p hp := by change x p + y p = 0; rw [hx p hp,hy p hp,zero_add]
  smul_mem' a _ hx p hp := by change a * _ = 0; rw [hx p hp,mul_zero]

def coefficientGrading (E : CoefficientDifferential (k:=k) q) : Grading k (q.Path → k) :=
  ⟨homogeneousModule,E.d,E.sq,fun hx => E.grade _ _ hx⟩

theorem signed_homogeneous {i : ℤ} {x : q.Path → k} (hx : homogeneous i x) :
    signed x = Discrete.parity k i • x := by
  funext p
  by_cases h : degree I J q p = i
  · simp [signed,Pi.smul_apply,smul_eq_mul,h]
  · simp [signed,hx p h]

def coefficientAmbient (E : CoefficientDifferential (k:=k) q) : Ambient (coefficientGrading E) where
  direct := PCDual.GZ.internal q _ (fun _ _ => Iff.rfl)
  negative := by
    intro i x hi hx
    funext p
    apply (show homogeneous i x from hx) p
    unfold degree
    omega
  unit := chart.values unit
  one_mem := unit_zero
  mul := coeffMultiply
  left := coeff_unit_left
  right := coeff_unit_right
  assoc := prod_assoc
  weight := fun hx hy => prod_homogeneous hx hy
  deriv := by
    intro i x hx y
    change E.d (prod x y) = prod (E.d x) y + Discrete.parity k i • prod x (E.d y)
    rw [E.leibniz,signed_homogeneous hx]
    change prod (E.d x) y + coeffMultiply ((Discrete.parity k i) • x) (E.d y) =
      prod (E.d x) y + Discrete.parity k i • prod x (E.d y)
    rw [map_smul]
    rfl

theorem coefficient_rows (E : CoefficientDifferential (k:=k) q) : Rows E.d := by
  intro p
  let r := differentialRows E p
  refine ⟨r.support,?_⟩
  intro f g h
  rw [← differential_apply E f,← differential_apply E g]
  unfold RowFinite.act RowFinite.pair
  rw [Finsupp.lsum_apply,Finsupp.lsum_apply,Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := h i hi
  simp [he]

#print axioms coefficientAmbient
#print axioms coefficient_rows
end HigherReconstruction.PCDual.GZ.Literal

