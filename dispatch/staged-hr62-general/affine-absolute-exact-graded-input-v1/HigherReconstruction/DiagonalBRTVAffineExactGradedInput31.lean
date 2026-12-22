import HigherReconstruction.DiagonalBRTVAffineSignedTotalizationParity31

/-! Supply, from actual degreewise data on one exact triple of finite
projective curved objects, the ungraded exactness, the two closed
squares and each scalar-square equation used by the signed proof.
The resulting decomposed homotopy is odd in the *total* parity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {A₀ A₁ B₀ B₁ C₀ C₁ : Type v}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup B₀] [AddCommGroup B₁]
  [AddCommGroup C₀] [AddCommGroup C₁]
  [Module R A₀] [Module R A₁] [Module R B₀] [Module R B₁] [Module R C₀] [Module R C₁]

theorem epProductRows_exact31
    (i₀ : A₀ →ₗ[R] B₀) (i₁ : A₁ →ₗ[R] B₁)
    (p₀ : B₀ →ₗ[R] C₀) (p₁ : B₁ →ₗ[R] C₁)
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁)
    (hp₀ : Function.Surjective p₀) (hp₁ : Function.Surjective p₁)
    (he₀ : LinearMap.range i₀ = LinearMap.ker p₀) (he₁ : LinearMap.range i₁ = LinearMap.ker p₁) :
    Function.Injective (epParityPreservingMap31 i₀ i₁) ∧
      Function.Surjective (epParityPreservingMap31 p₀ p₁) ∧
      LinearMap.range (epParityPreservingMap31 i₀ i₁) =
        LinearMap.ker (epParityPreservingMap31 p₀ p₁) := by
  refine ⟨?_,?_,?_⟩
  · intro x y e
    exact Prod.ext (hi₀ (congrArg Prod.fst e)) (hi₁ (congrArg Prod.snd e))
  · intro y
    obtain ⟨x₀,h₀⟩ := hp₀ y.1
    obtain ⟨x₁,h₁⟩ := hp₁ y.2
    exact ⟨(x₀,x₁),Prod.ext h₀ h₁⟩
  · apply SetLike.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      have h₀ : i₀ x.1 ∈ LinearMap.ker p₀ := he₀ ▸ (show i₀ x.1 ∈ LinearMap.range i₀ from ⟨x.1,rfl⟩)
      have h₁ : i₁ x.2 ∈ LinearMap.ker p₁ := he₁ ▸ (show i₁ x.2 ∈ LinearMap.range i₁ from ⟨x.2,rfl⟩)
      change (p₀ (i₀ x.1),p₁ (i₁ x.2)) = (0,0)
      exact Prod.ext (LinearMap.mem_ker.mp h₀) (LinearMap.mem_ker.mp h₁)
    · intro h
      have e : (p₀ y.1,p₁ y.2) = (0,0) := LinearMap.mem_ker.mp h
      have h₀ : y.1 ∈ LinearMap.ker p₀ := LinearMap.mem_ker.mpr (congrArg Prod.fst e)
      have h₁ : y.2 ∈ LinearMap.ker p₁ := LinearMap.mem_ker.mpr (congrArg Prod.snd e)
      obtain ⟨x₀,ex₀⟩ := (he₀.symm ▸ h₀ : y.1 ∈ LinearMap.range i₀)
      obtain ⟨x₁,ex₁⟩ := (he₁.symm ▸ h₁ : y.2 ∈ LinearMap.range i₁)
      exact ⟨(x₀,x₁),Prod.ext ex₀ ex₁⟩

theorem epParityPreserving_closed31
    (a₀ : A₀ →ₗ[R] A₁) (a₁ : A₁ →ₗ[R] A₀) (b₀ : B₀ →ₗ[R] B₁) (b₁ : B₁ →ₗ[R] B₀)
    (i₀ : A₀ →ₗ[R] B₀) (i₁ : A₁ →ₗ[R] B₁)
    (h₀ : b₀.comp i₀ = i₁.comp a₀) (h₁ : b₁.comp i₁ = i₀.comp a₁) :
    (epParityDifferential31 b₀ b₁).comp (epParityPreservingMap31 i₀ i₁) =
      (epParityPreservingMap31 i₀ i₁).comp (epParityDifferential31 a₀ a₁) := by
  apply LinearMap.ext
  intro x
  exact Prod.ext (LinearMap.congr_fun h₁ x.2) (LinearMap.congr_fun h₀ x.1)

theorem epParitySquare_curvature31 (f : R)
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₀)
    (h₀ : d₁.comp d₀ = f • LinearMap.id) (h₁ : d₀.comp d₁ = f • LinearMap.id) :
    epParityDifferential31 d₀ d₁ * epParityDifferential31 d₀ d₁ = f • 1 := by
  apply LinearMap.ext
  intro x
  exact Prod.ext (LinearMap.congr_fun h₀ x.1) (LinearMap.congr_fun h₁ x.2)

theorem epActualParityAffineExact_contraction31 [Module.Projective R (C₀ × C₁)]
    (f : R) (a₀ : A₀ →ₗ[R] A₁) (a₁ : A₁ →ₗ[R] A₀)
    (b₀ : B₀ →ₗ[R] B₁) (b₁ : B₁ →ₗ[R] B₀) (c₀ : C₀ →ₗ[R] C₁) (c₁ : C₁ →ₗ[R] C₀)
    (i₀ : A₀ →ₗ[R] B₀) (i₁ : A₁ →ₗ[R] B₁) (p₀ : B₀ →ₗ[R] C₀) (p₁ : B₁ →ₗ[R] C₁)
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁)
    (hp₀ : Function.Surjective p₀) (hp₁ : Function.Surjective p₁)
    (he₀ : LinearMap.range i₀ = LinearMap.ker p₀) (he₁ : LinearMap.range i₁ = LinearMap.ker p₁)
    (hI₀ : b₀.comp i₀ = i₁.comp a₀) (hI₁ : b₁.comp i₁ = i₀.comp a₁)
    (hP₀ : c₀.comp p₀ = p₁.comp b₀) (hP₁ : c₁.comp p₁ = p₀.comp b₁)
    (hA₀ : a₁.comp a₀ = f • LinearMap.id) (hA₁ : a₀.comp a₁ = f • LinearMap.id)
    (hB₀ : b₁.comp b₀ = f • LinearMap.id) (hB₁ : b₀.comp b₁ = f • LinearMap.id)
    (hC₀ : c₁.comp c₀ = f • LinearMap.id) (hC₁ : c₀.comp c₁ = f • LinearMap.id) :
    let d₀ := epSignedParityChannel31 a₀ b₁ c₀ i₀ p₁
    let d₁ := epSignedParityChannel31 a₁ b₀ c₁ i₁ p₀
    ∃ h₀ : (A₀ × B₁ × C₀) →ₗ[R] (A₁ × B₀ × C₁),
      ∃ h₁ : (A₁ × B₀ × C₁) →ₗ[R] (A₀ × B₁ × C₀),
        d₁.comp h₀ + h₁.comp d₀ = LinearMap.id ∧
        d₀.comp h₁ + h₀.comp d₁ = LinearMap.id := by
  obtain ⟨hi,hp,he⟩ := epProductRows_exact31 i₀ i₁ p₀ p₁ hi₀ hi₁ hp₀ hp₁ he₀ he₁
  have h := epActualAffineSignedTotalization_contracts31 f
    (epParityPreservingMap31 i₀ i₁) (epParityPreservingMap31 p₀ p₁) hi hp he
    (epParityDifferential31 a₀ a₁) (epParityDifferential31 b₀ b₁) (epParityDifferential31 c₀ c₁)
    (epParityPreserving_closed31 a₀ a₁ b₀ b₁ i₀ i₁ hI₀ hI₁)
    (epParityPreserving_closed31 b₀ b₁ c₀ c₁ p₀ p₁ hP₀ hP₁)
    (epParitySquare_curvature31 f a₀ a₁ hA₀ hA₁)
    (epParitySquare_curvature31 f b₀ b₁ hB₀ hB₁)
    (epParitySquare_curvature31 f c₀ c₁ hC₀ hC₁)
  exact epThreeColumnSigned_oddContraction31 a₀ a₁ b₀ b₁ c₀ c₁ i₀ i₁ p₀ p₁ h

#print axioms epProductRows_exact31
#print axioms epParityPreserving_closed31
#print axioms epParitySquare_curvature31
#print axioms epActualParityAffineExact_contraction31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
