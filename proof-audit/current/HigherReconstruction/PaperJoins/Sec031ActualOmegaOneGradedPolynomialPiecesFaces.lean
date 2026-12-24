import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneDualPolynomialPresentation
import HigherReconstruction.HRFormsVertex

/-! Recognize the two actual homogeneous Ω¹ pieces as the two existing
Polynomial k coefficient spaces. The degree is checked on the original
Hom derivation, and the two vertex pulls evaluate exactly t₀=0 or 1. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HRForms
open scoped RightActions
variable (k : Type) [Field k] [CharZero k]

omit [CharZero k] in
theorem intervalRead_hom31 {e : ℤ} {z : Forms k 1} (h : Hom e z) :
    (e ≠ 0 → (intervalRead31 k z).fst = 0) ∧
    (e ≠ 1 → (intervalRead31 k z).snd = 0) := by
  induction h with
  | zero e => simp
  | scalar c =>
    constructor
    · intro h; contradiction
    · intro _
      rw [(intervalRead31 k).commutes,TrivSqZeroExt.algebraMap_eq_inl',TrivSqZeroExt.snd_inl]
  | time i =>
    constructor
    · intro h; contradiction
    · intro _
      rw [intervalRead_x31]
      simp [intervalValues31]
  | form i =>
    constructor
    · intro _
      rw [intervalRead_x31]
      simp [intervalValues31]
    · intro h; contradiction
  | plus ha hb ia ib =>
    constructor
    · intro h
      rw [map_add,TrivSqZeroExt.fst_add,ia.1 h,ib.1 h,add_zero]
    · intro h
      rw [map_add,TrivSqZeroExt.snd_add,ia.2 h,ib.2 h,add_zero]
  | @times p q a b ha hb ia ib =>
    constructor
    · intro h
      rw [map_mul,TrivSqZeroExt.fst_mul]
      by_cases hp : p=0
      · rw [ib.1 (by omega),mul_zero]
      · rw [ia.1 hp,zero_mul]
    · intro h
      rw [map_mul,TrivSqZeroExt.snd_mul]
      have h₁ : (intervalRead31 k a).fst • (intervalRead31 k b).snd = 0 := by
        by_cases hp : p=0
        · rw [ib.2 (by omega),smul_zero]
        · rw [ia.1 hp,zero_smul]
      have h₂ : (intervalRead31 k a).snd <• (intervalRead31 k b).fst = 0 := by
        by_cases hq : q=0
        · rw [ia.2 (by omega),smul_zero]
        · rw [ib.1 hq,MulOpposite.op_zero,zero_smul]
      rw [h₁,h₂,zero_add]

def intervalZero_read31 : piece k 1 0 →ₗ[k] Polynomial k :=
  ((TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).toLinearMap.comp
    (intervalRead31 k).toLinearMap).comp (piece k 1 0).subtype

def intervalOne_read31 : piece k 1 1 →ₗ[k] Polynomial k :=
  (((TrivSqZeroExt.sndHom (Polynomial k) (Polynomial k)).restrictScalars k).comp
    (intervalRead31 k).toLinearMap).comp (piece k 1 1).subtype

omit [CharZero k] in
theorem intervalZero_read_at31 (z : piece k 1 0) :
    intervalZero_read31 k z = (intervalRead31 k z.val).fst := rfl
omit [CharZero k] in
theorem intervalOne_read_at31 (z : piece k 1 1) :
    intervalOne_read31 k z = (intervalRead31 k z.val).snd := rfl

def intervalZeroEquiv31 : piece k 1 0 ≃ₗ[k] Polynomial k :=
  LinearEquiv.ofBijective (intervalZero_read31 k) (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply (intervalRead_bijective31 k).injective
      apply TrivSqZeroExt.ext
      · exact h
      · rw [(intervalRead_hom31 k a.property).2 (by decide),
          (intervalRead_hom31 k b.property).2 (by decide)]
    · intro p
      refine ⟨⟨intervalPoly31 k p,intervalPoly_hom31 k p⟩,?_⟩
      rw [intervalZero_read_at31,intervalRead_poly31,TrivSqZeroExt.fst_inl])

def intervalOneEquiv31 : piece k 1 1 ≃ₗ[k] Polynomial k :=
  LinearEquiv.ofBijective (intervalOne_read31 k) (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply (intervalRead_bijective31 k).injective
      apply TrivSqZeroExt.ext
      · rw [(intervalRead_hom31 k a.property).1 (by decide),
          (intervalRead_hom31 k b.property).1 (by decide)]
      · exact h
    · intro p
      have hp : Hom 1 (intervalPoly31 k p * intervalDt31 k) :=
        Hom.times (intervalPoly_hom31 k p) (Hom.form (0:Fin 2))
      refine ⟨⟨intervalPoly31 k p * intervalDt31 k,hp⟩,?_⟩
      rw [intervalOne_read_at31,intervalRead_odd31,TrivSqZeroExt.snd_inr])

theorem intervalZero_write31 (p : Polynomial k) :
    ((intervalZeroEquiv31 k).symm p).val = intervalPoly31 k p := by
  let z : piece k 1 0 := ⟨intervalPoly31 k p,intervalPoly_hom31 k p⟩
  have h : intervalZeroEquiv31 k z = p := by
    change (intervalRead31 k (intervalPoly31 k p)).fst = p
    rw [intervalRead_poly31,TrivSqZeroExt.fst_inl]
  exact congrArg Subtype.val ((intervalZeroEquiv31 k).injective
    (((intervalZeroEquiv31 k).apply_symm_apply p).trans h.symm))

theorem intervalOne_write31 (p : Polynomial k) :
    ((intervalOneEquiv31 k).symm p).val = intervalPoly31 k p * intervalDt31 k := by
  let z : piece k 1 1 := ⟨intervalPoly31 k p * intervalDt31 k,
    Hom.times (intervalPoly_hom31 k p) (Hom.form (0:Fin 2))⟩
  have h : intervalOneEquiv31 k z = p := by
    change (intervalRead31 k (intervalPoly31 k p * intervalDt31 k)).snd = p
    rw [intervalRead_odd31,TrivSqZeroExt.snd_inr]
  exact congrArg Subtype.val ((intervalOneEquiv31 k).injective
    (((intervalOneEquiv31 k).apply_symm_apply p).trans h.symm))

omit [CharZero k] in
/-- The endpoints use the SAME t₀ convention in the old Ω₁ model:
vertex 1 evaluates t₀ at zero, vertex 0 at one. -/
theorem intervalFacePoly31 (u : Fin 2) (p : Polynomial k) :
    atVertex k u (intervalPoly31 k p) = Polynomial.aeval (if u=0 then (1:k) else 0) p := by
  have h : (atVertex k u).comp (intervalPoly31 k) =
    Polynomial.aeval (if u=0 then (1:k) else 0) := by
    apply Polynomial.algHom_ext
    simp [intervalPoly31,intervalT31,vertexValues]
  exact DFunLike.congr_fun h p

omit [CharZero k] in
theorem intervalFaceOdd31 (u : Fin 2) (p : Polynomial k) :
    atVertex k u (intervalPoly31 k p * intervalDt31 k) = 0 := by
  rw [map_mul,intervalDt31,vertex_x]
  simp [vertexValues]

theorem intervalFaceZeroRead31 (u : Fin 2) (z : piece k 1 0) :
    atVertex k u z.val = Polynomial.aeval (if u=0 then (1:k) else 0) (intervalZeroEquiv31 k z) := by
  have hz : z.val = intervalPoly31 k (intervalZeroEquiv31 k z) := by
    rw [← intervalZero_write31,LinearEquiv.symm_apply_apply]
  rw [hz,intervalFacePoly31]

omit [CharZero k] in
theorem intervalFaceOneRead31 (u : Fin 2) (z : piece k 1 1) :
    atVertex k u z.val = 0 := Hom.vertex z.property (by decide) u

#print axioms intervalRead_hom31
#print axioms intervalZeroEquiv31
#print axioms intervalOneEquiv31
#print axioms intervalFaceZeroRead31
#print axioms intervalFaceOneRead31
end HigherReconstruction.HRForms
end
