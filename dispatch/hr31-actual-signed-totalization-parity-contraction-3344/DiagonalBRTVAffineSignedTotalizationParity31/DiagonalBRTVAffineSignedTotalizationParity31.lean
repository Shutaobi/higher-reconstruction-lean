import HigherReconstruction.DiagonalBRTVAffineSignedTotalization31
import HigherReconstruction.DiagonalBRTVAffineOddTotalizationHomotopy31

/-! The actual signed three-column totalization has parity
(A⁰,B¹,C⁰) and (A¹,B⁰,C¹), not (A⁰,B⁰,C⁰) and (A¹,B¹,C¹).
Read both differentials and transport the verified identity homotopy
through this exact coordinate permutation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {A₀ A₁ B₀ B₁ C₀ C₁ : Type v}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup B₀] [AddCommGroup B₁]
  [AddCommGroup C₀] [AddCommGroup C₁]
  [Module R A₀] [Module R A₁] [Module R B₀] [Module R B₁] [Module R C₀] [Module R C₁]

def epParityPreservingMap31 (g₀ : A₀ →ₗ[R] B₀) (g₁ : A₁ →ₗ[R] B₁) :
    (A₀ × A₁) →ₗ[R] (B₀ × B₁) where
  toFun x := (g₀ x.1,g₁ x.2)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def epThreeColumnParityOrder31 :
    ((A₀ × A₁) × (B₀ × B₁) × (C₀ × C₁)) ≃ₗ[R]
      ((A₀ × B₁ × C₀) × (A₁ × B₀ × C₁)) where
  toFun x := ((x.1.1,x.2.1.2,x.2.2.1),(x.1.2,x.2.1.1,x.2.2.2))
  invFun y := ((y.1.1,y.2.1),(y.2.2.1,y.1.2.1),(y.1.2.2,y.2.2.2))
  left_inv x := by rcases x with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def epSignedParityChannel31 (dA : A₀ →ₗ[R] A₁) (dB : B₀ →ₗ[R] B₁) (dC : C₀ →ₗ[R] C₁)
    (i : A₀ →ₗ[R] B₁) (p : B₀ →ₗ[R] C₁) : (A₀ × B₀ × C₀) →ₗ[R] (A₁ × B₁ × C₁) where
  toFun x := (dA x.1, i x.1 - dB x.2.1, p x.2.1 + dC x.2.2)
  map_add' x y := by
    apply Prod.ext
    · exact map_add dA x.1 y.1
    apply Prod.ext
    · simp; abel
    · simp; abel
  map_smul' r x := by ext <;> simp [smul_sub,smul_add]

variable (a₀ : A₀ →ₗ[R] A₁) (a₁ : A₁ →ₗ[R] A₀)
  (b₀ : B₀ →ₗ[R] B₁) (b₁ : B₁ →ₗ[R] B₀)
  (c₀ : C₀ →ₗ[R] C₁) (c₁ : C₁ →ₗ[R] C₀)
  (i₀ : A₀ →ₗ[R] B₀) (i₁ : A₁ →ₗ[R] B₁)
  (p₀ : B₀ →ₗ[R] C₀) (p₁ : B₁ →ₗ[R] C₁)

def epUnreorderedSignedThree31 : Module.End R ((A₀ × A₁) × (B₀ × B₁) × (C₀ × C₁)) :=
  epRaiseColumns31 (epParityPreservingMap31 i₀ i₁) (epParityPreservingMap31 p₀ p₁) +
    epDiagonalColumns31 (epParityDifferential31 a₀ a₁) (-epParityDifferential31 b₀ b₁)
      (epParityDifferential31 c₀ c₁)

theorem epThreeColumnSigned_readsParity31 (x : (A₀ × A₁) × (B₀ × B₁) × (C₀ × C₁)) :
    (epThreeColumnParityOrder31 (R:=R)) (epUnreorderedSignedThree31 a₀ a₁ b₀ b₁ c₀ c₁ i₀ i₁ p₀ p₁ x) =
      epParityDifferential31 (epSignedParityChannel31 a₀ b₁ c₀ i₀ p₁)
        (epSignedParityChannel31 a₁ b₀ c₁ i₁ p₀) ((epThreeColumnParityOrder31 (R:=R)) x) := by
  change
    ((0 + a₁ x.1.2, i₁ x.1.2 + -b₀ x.2.1.1, p₀ x.2.1.1 + c₁ x.2.2.2),
     (0 + a₀ x.1.1, i₀ x.1.1 + -b₁ x.2.1.2, p₁ x.2.1.2 + c₀ x.2.2.1)) =
    ((a₁ x.1.2, i₁ x.1.2 - b₀ x.2.1.1, p₀ x.2.1.1 + c₁ x.2.2.2),
     (a₀ x.1.1, i₀ x.1.1 - b₁ x.2.1.2, p₁ x.2.1.2 + c₀ x.2.2.1))
  simp [sub_eq_add_neg]

section Transport
variable {U V : Type v} [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]

def epConjugateEnd31 (e : U ≃ₗ[R] V) (H : Module.End R U) : Module.End R V :=
  e.toLinearMap.comp (H.comp e.symm.toLinearMap)

theorem epConjugateIdentityContraction31 (e : U ≃ₗ[R] V)
    (D H : Module.End R U) (d : Module.End R V)
    (hD : ∀ x, e (D x) = d (e x)) (h : D*H+H*D=1) :
    d * epConjugateEnd31 e H + epConjugateEnd31 e H * d = 1 := by
  apply LinearMap.ext
  intro x
  have eD : e.symm (d x) = D (e.symm x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,hD,LinearEquiv.apply_symm_apply]
  have hx := congrArg e (LinearMap.congr_fun h (e.symm x))
  change e (D (H (e.symm x)) + H (D (e.symm x))) = e (e.symm x) at hx
  change d (e (H (e.symm x))) + e (H (e.symm (d x))) = x
  rw [← hD, eD, ← map_add, hx, LinearEquiv.apply_symm_apply]

end Transport

theorem epThreeColumnSigned_oddContraction31
    (h : ∃ H : Module.End R ((A₀ × A₁) × (B₀ × B₁) × (C₀ × C₁)),
      let D := epUnreorderedSignedThree31 a₀ a₁ b₀ b₁ c₀ c₁ i₀ i₁ p₀ p₁
      D*H+H*D=1) :
    let d₀ := epSignedParityChannel31 a₀ b₁ c₀ i₀ p₁
    let d₁ := epSignedParityChannel31 a₁ b₀ c₁ i₁ p₀
    ∃ h₀ : (A₀ × B₁ × C₀) →ₗ[R] (A₁ × B₀ × C₁),
      ∃ h₁ : (A₁ × B₀ × C₁) →ₗ[R] (A₀ × B₁ × C₀),
        d₁.comp h₀ + h₁.comp d₀ = LinearMap.id ∧
        d₀.comp h₁ + h₀.comp d₁ = LinearMap.id := by
  let e := epThreeColumnParityOrder31 (R:=R) (A₀:=A₀) (A₁:=A₁) (B₀:=B₀) (B₁:=B₁)
    (C₀:=C₀) (C₁:=C₁)
  let D := epUnreorderedSignedThree31 a₀ a₁ b₀ b₁ c₀ c₁ i₀ i₁ p₀ p₁
  let d₀ := epSignedParityChannel31 a₀ b₁ c₀ i₀ p₁
  let d₁ := epSignedParityChannel31 a₁ b₀ c₁ i₁ p₀
  obtain ⟨H,hH⟩ := h
  exact epParityContractible_of_contraction31 d₀ d₁
    ⟨epConjugateEnd31 e H,
      epConjugateIdentityContraction31 e D H (epParityDifferential31 d₀ d₁)
        (epThreeColumnSigned_readsParity31 a₀ a₁ b₀ b₁ c₀ c₁ i₀ i₁ p₀ p₁) hH⟩

#print axioms epThreeColumnSigned_readsParity31
#print axioms epConjugateIdentityContraction31
#print axioms epThreeColumnSigned_oddContraction31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
