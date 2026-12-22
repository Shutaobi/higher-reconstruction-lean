import HigherReconstruction.DiagonalBRTVAffineExactGradedInput31
import HigherReconstruction.DiagonalBRTVFiniteMF

/-! The underlying two cells of the actual exact-three-column
totalization form precisely a FiniteMF (the frozen BRTV model),
with scalar curvature read via the same total-parity permutation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u 
variable {R : Type u} [CommRing R]

theorem epConjugateCurvature31 {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (e : U ≃ₗ[R] V) (D : Module.End R U) (d : Module.End R V) (f : R)
    (hD : ∀ x, e (D x) = d (e x)) (h : D*D=f•1) : d*d=f•1 := by
  apply LinearMap.ext
  intro y
  let x := e.symm y
  have hex : e x = y := e.apply_symm_apply y
  have hx : D (D x) = f • x := LinearMap.congr_fun h x
  change d (d y) = f • y
  rw [← hex, ← hD, ← hD, hx, map_smul]

theorem epReadCurvatureComponents31 {E O : Type u} [AddCommGroup E] [AddCommGroup O]
    [Module R E] [Module R O] (f : R) (d₀ : E →ₗ[R] O) (d₁ : O →ₗ[R] E)
    (h : epParityDifferential31 d₀ d₁ * epParityDifferential31 d₀ d₁ = f • 1) :
    d₁.comp d₀ = f • LinearMap.id ∧ d₀.comp d₁ = f • LinearMap.id := by
  constructor
  · apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (LinearMap.congr_fun h (x,0))
  · apply LinearMap.ext
    intro x
    exact congrArg Prod.snd (LinearMap.congr_fun h (0,x))

/-- An explicit finite product construction, using only finite
surjections and the usual two finite coordinate presentations. -/
theorem epFiniteModuleProduct31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Finite R M] [Module.Finite R N] : Module.Finite R (M × N) := by
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R:=R) (M:=M)
  obtain ⟨n,t,ht⟩ := Module.Finite.exists_fin (R:=R) (M:=N)
  let p : (Fin m → R) →ₗ[R] M := Fintype.linearCombination R s
  let q : (Fin n → R) →ₗ[R] N := Fintype.linearCombination R t
  have hp : Function.Surjective p := LinearMap.range_eq_top.mp (by
    change LinearMap.range (Fintype.linearCombination R s) = ⊤
    rw [Fintype.range_linearCombination,hs])
  have hq : Function.Surjective q := LinearMap.range_eq_top.mp (by
    change LinearMap.range (Fintype.linearCombination R t) = ⊤
    rw [Fintype.range_linearCombination,ht])
  let e : ((Fin m ⊕ Fin n) → R) ≃ₗ[R] ((Fin m → R) × (Fin n → R)) :=
    { toFun := fun x => (fun i => x (Sum.inl i),fun j => x (Sum.inr j))
      invFun := fun x => Sum.elim x.1 x.2
      left_inv := by intro x; funext i; cases i <;> rfl
      right_inv := fun _ => Prod.ext rfl rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI := Module.Finite.equiv (R:=R) e
  apply Module.Finite.of_surjective (epParityPreservingMap31 p q)
  intro y
  obtain ⟨x₀,h₀⟩ := hp y.1
  obtain ⟨x₁,h₁⟩ := hq y.2
  exact ⟨(x₀,x₁),Prod.ext h₀ h₁⟩

variable {f : R} (A B C : FiniteMF R f)
    (i₀ : A.E →ₗ[R] B.E) (i₁ : A.O →ₗ[R] B.O)
    (p₀ : B.E →ₗ[R] C.E) (p₁ : B.O →ₗ[R] C.O)

/-- Use the genuine two homogeneous rows and original curved maps. -/
def epFiniteMFExactTotal31
    (hP₀I₀ : p₀.comp i₀ = 0) (hP₁I₁ : p₁.comp i₁ = 0)
    (hI₀ : B.d₀.comp i₀ = i₁.comp A.d₀) (hI₁ : B.d₁.comp i₁ = i₀.comp A.d₁)
    (hP₀ : C.d₀.comp p₀ = p₁.comp B.d₀) (hP₁ : C.d₁.comp p₁ = p₀.comp B.d₁) :
    FiniteMF R f := by
  let D := epUnreorderedSignedThree31 A.d₀ A.d₁ B.d₀ B.d₁ C.d₀ C.d₁ i₀ i₁ p₀ p₁
  let d₀ := epSignedParityChannel31 A.d₀ B.d₁ C.d₀ i₀ p₁
  let d₁ := epSignedParityChannel31 A.d₁ B.d₀ C.d₁ i₁ p₀
  have hh : (epParityPreservingMap31 p₀ p₁).comp (epParityPreservingMap31 i₀ i₁) = 0 := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun hP₀I₀ x.1) (LinearMap.congr_fun hP₁I₁ x.2)
  have hD : D*D=f•1 :=
    epActualSignedTotalization_curvature31 f (epParityPreservingMap31 i₀ i₁)
      (epParityPreservingMap31 p₀ p₁)
      (epParityDifferential31 A.d₀ A.d₁) (epParityDifferential31 B.d₀ B.d₁)
      (epParityDifferential31 C.d₀ C.d₁) hh
      (epParityPreserving_closed31 A.d₀ A.d₁ B.d₀ B.d₁ i₀ i₁ hI₀ hI₁)
      (epParityPreserving_closed31 B.d₀ B.d₁ C.d₀ C.d₁ p₀ p₁ hP₀ hP₁)
      (epParitySquare_curvature31 f A.d₀ A.d₁ A.even A.odd)
      (epParitySquare_curvature31 f B.d₀ B.d₁ B.even B.odd)
      (epParitySquare_curvature31 f C.d₀ C.d₁ C.even C.odd)
  have hd : epParityDifferential31 d₀ d₁ * epParityDifferential31 d₀ d₁ = f • 1 :=
    epConjugateCurvature31 (epThreeColumnParityOrder31 (R:=R)) D (epParityDifferential31 d₀ d₁) f
      (epThreeColumnSigned_readsParity31 A.d₀ A.d₁ B.d₀ B.d₁ C.d₀ C.d₁ i₀ i₁ p₀ p₁) hD
  have h := epReadCurvatureComponents31 f d₀ d₁ hd
  letI : Module.Finite R (B.O × C.E) := epFiniteModuleProduct31
  letI : Module.Finite R (B.E × C.O) := epFiniteModuleProduct31
  exact
    { E := A.E × B.O × C.E
      O := A.O × B.E × C.O
      finE := epFiniteModuleProduct31
      finO := epFiniteModuleProduct31
      projE := inferInstance
      projO := inferInstance
      d₀ := d₀
      d₁ := d₁
      even := h.1
      odd := h.2 }

theorem epFiniteMFExactTotal_contracts31
    (hP₀I₀ : p₀.comp i₀ = 0) (hP₁I₁ : p₁.comp i₁ = 0)
    (hI₀ : B.d₀.comp i₀ = i₁.comp A.d₀) (hI₁ : B.d₁.comp i₁ = i₀.comp A.d₁)
    (hP₀ : C.d₀.comp p₀ = p₁.comp B.d₀) (hP₁ : C.d₁.comp p₁ = p₀.comp B.d₁)
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁)
    (hp₀ : Function.Surjective p₀) (hp₁ : Function.Surjective p₁)
    (he₀ : LinearMap.range i₀ = LinearMap.ker p₀) (he₁ : LinearMap.range i₁ = LinearMap.ker p₁) :
    let T := epFiniteMFExactTotal31 A B C i₀ i₁ p₀ p₁ hP₀I₀ hP₁I₁ hI₀ hI₁ hP₀ hP₁
    ∃ h₀ : T.E →ₗ[R] T.O, ∃ h₁ : T.O →ₗ[R] T.E,
      T.d₁.comp h₀ + h₁.comp T.d₀ = LinearMap.id ∧
      T.d₀.comp h₁ + h₀.comp T.d₁ = LinearMap.id :=
  epActualParityAffineExact_contraction31 f A.d₀ A.d₁ B.d₀ B.d₁ C.d₀ C.d₁ i₀ i₁ p₀ p₁
    hi₀ hi₁ hp₀ hp₁ he₀ he₁ hI₀ hI₁ hP₀ hP₁ A.even A.odd B.even B.odd C.even C.odd

#print axioms epConjugateCurvature31
#print axioms epReadCurvatureComponents31
#print axioms epFiniteModuleProduct31
#print axioms epFiniteMFExactTotal31
#print axioms epFiniteMFExactTotal_contracts31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
