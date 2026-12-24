import HigherReconstruction.PaperJoins.Sec033ActualRelativeTensorSignedRange
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneFacesSameOmegaZero

/-! At Ω₀ and Ω₁ the exact relative tensor-image conditions are the
original scalar and polynomial coefficient conditions, including the
negative old dt coordinate. This establishes the relative edge
recognition rather than assuming that restricting only vertices gives
the right connected components. -/
noncomputable section
namespace HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct Classical
variable {k : Type} [Field k] {V U U' : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
set_option maxHeartbeats 1000000

private theorem tensorRange_lTensor33 (R : Submodule k V) (f : U →ₗ[k] U')
    (x : V ⊗[k] U) (h : x∈relativeTensorRange33 (U:=U) R) :
    f.lTensor V x∈relativeTensorRange33 (U:=U') R := by
  obtain ⟨y,rfl⟩ := h
  refine ⟨f.lTensor R y,?_⟩
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rfl

theorem tensorRange_lTensorEquiv33 (R : Submodule k V) (e : U ≃ₗ[k] U')
    (x : V ⊗[k] U) :
    e.toLinearMap.lTensor V x∈relativeTensorRange33 (U:=U') R ↔
      x∈relativeTensorRange33 (U:=U) R := by
  constructor
  · intro h
    have he : e.symm.toLinearMap.lTensor V (e.toLinearMap.lTensor V x)=x := by
      clear h
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add,ha,hb]
      | tmul a b => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearEquiv.coe_coe,
          LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    simpa only [he] using tensorRange_lTensor33 R e.symm.toLinearMap _ h
  · exact tensorRange_lTensor33 R e.toLinearMap x

theorem tensorRange_coefficients33 (R : Submodule k V) (x : V ⊗[k] Polynomial k) :
    x∈relativeTensorRange33 (U:=Polynomial k) R ↔
      ∀ i,expand k V x i∈R := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [natural]
    exact (expand k R y i).property
  · intro h
    let X := expand k V x
    let y : ℕ→₀ R := Finsupp.onFinset X.support (fun i=>⟨X i,h i⟩)
      (fun i hi=>Finsupp.mem_support_iff.mpr (fun e=>hi (Subtype.ext e)))
    refine ⟨(expand k R).symm y,?_⟩
    apply (expand k V).injective
    ext i
    rw [natural,LinearEquiv.apply_symm_apply]
    change (y i).val=X i
    rw [Finsupp.onFinset_apply]

variable [CharZero k]

omit [CharZero k] in
theorem tensorRange_nativePoint33 (R : Submodule k V) (x : V ⊗[k] ↥(piece k 0 0)) :
    x∈relativeTensorRange33 (U:=↥(piece k 0 0)) R ↔ nativePointCutEquiv31 k V x∈R := by
  have h := tensorRange_lTensorEquiv33 (U:=↥(piece k 0 0)) (U':=k) R (asScalar k) x
  rw [←h]
  change (asScalar k).toLinearMap.lTensor V x∈relativeTensorRange33 (U:=k) R ↔
    TensorProduct.rid k V ((asScalar k).toLinearMap.lTensor V x)∈R
  generalize (asScalar k).toLinearMap.lTensor V x=z
  constructor
  · rintro ⟨y,rfl⟩
    rw [right_natural]
    exact (TensorProduct.rid k R y).property
  · intro hz
    refine ⟨(TensorProduct.rid k R).symm ⟨_,hz⟩,?_⟩
    apply (TensorProduct.rid k V).injective
    rw [right_natural,LinearEquiv.apply_symm_apply]
    rfl

theorem tensorRange_nativeIntervalZero33 (R : Submodule k V) (x : V ⊗[k] ↥(piece k 1 0)) :
    x∈relativeTensorRange33 (U:=↥(piece k 1 0)) R ↔
      ∀ i,expand k V ((intervalZeroEquiv31 k).toLinearMap.lTensor V x) i∈R := by
  exact (tensorRange_lTensorEquiv33 (U:=↥(piece k 1 0)) (U':=Polynomial k)
    R (intervalZeroEquiv31 k) x).symm.trans (tensorRange_coefficients33 R _)

omit [CharZero k] in
private theorem tensorRange_negPolynomialCoefficients33 (R : Submodule k V)
    (z : V ⊗[k] Polynomial k) :
    z∈relativeTensorRange33 (U:=Polynomial k) R ↔
      ∀ i,expand k V (-z) i∈R := by
  rw [←tensorRange_coefficients33 R (-z)]
  constructor
  · exact (relativeTensorRange33 (U:=Polynomial k) R).neg_mem
  · intro h
    simpa only [neg_neg] using (relativeTensorRange33 (U:=Polynomial k) R).neg_mem h

theorem tensorRange_nativeIntervalOne33 (R : Submodule k V) (x : V ⊗[k] ↥(piece k 1 1)) :
    x∈relativeTensorRange33 (U:=↥(piece k 1 1)) R ↔
      ∀ i,expand k V (-((intervalOneEquiv31 k).toLinearMap.lTensor V x)) i∈R :=
  (tensorRange_lTensorEquiv33 (U:=↥(piece k 1 1)) (U':=Polynomial k)
    R (intervalOneEquiv31 k) x).symm.trans (tensorRange_negPolynomialCoefficients33 R _)

#print axioms tensorRange_lTensorEquiv33
#print axioms tensorRange_coefficients33
#print axioms tensorRange_nativePoint33
#print axioms tensorRange_nativeIntervalZero33
#print axioms tensorRange_nativeIntervalOne33
end HigherReconstruction.HRForms
