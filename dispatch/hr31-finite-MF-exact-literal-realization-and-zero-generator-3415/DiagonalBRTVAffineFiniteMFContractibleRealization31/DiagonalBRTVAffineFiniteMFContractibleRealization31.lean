import HigherReconstruction.DiagonalBRTVAffineLiteralOddBoundary31
import HigherReconstruction.DiagonalBRTVMatrixReal
import HigherReconstruction.DiagonalBRTVFormalProj

/-! The finite affine BRTV representative carries the same odd
contracting homotopy along the two strict arrow identifications.
This is an actual identity boundary in the frozen literal MF dg
table, not a contracting homotopy of a differently chosen object. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
open FormalDiagonalHessian
universe u v
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {f : R}

structure epLiteralFiniteContract31 (φ : k →+* R) (T : FiniteMF R f) where
  matrix : Factor R f
  realization : T.Match matrix.realize
  oddHomotopy : ((literal φ f).dg.hom (ULift.up matrix) (ULift.up matrix)).X (-1)
  identity :
    (show ((literal φ f).dg.hom (ULift.up matrix) (ULift.up matrix)).X 0 from
      ((literal φ f).dg.hom (ULift.up matrix) (ULift.up matrix)).d (-1) oddHomotopy) =
        (literal φ f).dg.id (ULift.up matrix)

variable {I : Type u} [Fintype I] {F : P k I}
set_option maxRecDepth 4300

theorem epFiniteMFContractible_realized31 (T : FiniteMF (P k I) F)
    (h : ∃ h₀ : T.E →ₗ[P k I] T.O, ∃ h₁ : T.O →ₗ[P k I] T.E,
      T.d₁.comp h₀ + h₁.comp T.d₀ = LinearMap.id ∧
      T.d₀.comp h₁ + h₀.comp T.d₁ = LinearMap.id) :
    Nonempty (epLiteralFiniteContract31 (algebraMap k (P k I)) T) := by
  obtain ⟨m,⟨γ⟩⟩ := FiniteMF.represented (k:=k) (I:=I) T
  obtain ⟨β⟩ := realMatch m
  obtain ⟨h₀,h₁,he,ho⟩ := h
  let e : m.size.part (P k I) 0 ≃ₗ[P k I] T.E := β.even.symm.trans γ.even
  let o : m.size.part (P k I) (-1) ≃ₗ[P k I] T.O := β.odd.symm.trans γ.odd
  have c₀ (x : m.size.part (P k I) 0) : o (m.d₀ x) = T.d₀ (e x) := by
    have h₀' : Fold.d₀ m.realize (β.even.symm x) = β.odd.symm (m.d₀ x) := by
      apply β.odd.injective
      rw [β.right,β.even.apply_symm_apply,β.odd.apply_symm_apply]
      rfl
    exact (congrArg γ.odd h₀'.symm).trans (γ.right (β.even.symm x))
  have c₁ (x : m.size.part (P k I) (-1)) : e (m.d₁ x) = T.d₁ (o x) := by
    have h₁' : Fold.d₁ m.realize (β.odd.symm x) = β.even.symm (m.d₁ x) := by
      apply β.even.injective
      rw [β.left,β.odd.apply_symm_apply,β.even.apply_symm_apply]
      rfl
    exact (congrArg γ.even h₁'.symm).trans (γ.left (β.odd.symm x))
  let H₀ := o.symm.toLinearMap.comp (h₀.comp e.toLinearMap)
  let H₁ := e.symm.toLinearMap.comp (h₁.comp o.toLinearMap)
  have he' : m.d₁.comp H₀ + H₁.comp m.d₀ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (m.d₁ (o.symm (h₀ (e x))) + e.symm (h₁ (o (m.d₀ x)))) = e x
    rw [map_add,c₁,o.apply_symm_apply,e.apply_symm_apply,c₀]
    exact LinearMap.congr_fun he (e x)
  have ho' : m.d₀.comp H₁ + H₀.comp m.d₁ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply o.injective
    change o (m.d₀ (e.symm (h₁ (o x))) + o.symm (h₀ (e (m.d₁ x)))) = o x
    rw [map_add,c₀,e.apply_symm_apply,o.apply_symm_apply,c₁]
    exact LinearMap.congr_fun ho (o x)
  exact ⟨⟨m,γ,
    epLiteralParityOddHom31 (algebraMap k (P k I)) (Q:=ULift.up m) H₀ H₁,
    epLiteralOddIdentity_boundary31 (algebraMap k (P k I)) (Q:=ULift.up m) H₀ H₁ he' ho'⟩⟩

#print axioms epFiniteMFContractible_realized31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
