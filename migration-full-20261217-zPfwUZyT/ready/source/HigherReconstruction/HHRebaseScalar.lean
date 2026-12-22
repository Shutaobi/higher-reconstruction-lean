import HigherReconstruction.HHRebaseBinary

/-!
# Recovering the specified φ from the raw forward array

In minimal coordinates the projection through the zero-degree letters
defines the scalar map. Its linearity on *all* letters is checked by
the degree condition. The binary Taylor identity gives multiplicativity.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable (a : Arrow M N) (c : Function.Bijective M.zeroCoordinates)

def sectionZero (M : Model k A R) (c : Function.Bijective M.zeroCoordinates) :
    R →ₗ[k] Letters k A :=
  M.zeroLetters.subtype.comp (LinearEquiv.ofBijective M.zeroCoordinates c).symm.toLinearMap

theorem proj_section (x : R) : M.proj (sectionZero M c x) = x :=
  (LinearEquiv.ofBijective M.zeroCoordinates c).apply_symm_apply x

theorem section_proj (x : Letters k A) (hx : x ∈ M.zeroLetters) :
    sectionZero M c (M.proj x) = x :=
  congrArg Subtype.val ((LinearEquiv.ofBijective M.zeroCoordinates c).symm_apply_apply ⟨x,hx⟩)

def scalar (c : Function.Bijective M.zeroCoordinates) : R →ₗ[k] S :=
  N.proj.comp ((unary a.f).comp (sectionZero M c))

theorem degree_zero : Word.Degree M.g N.g 0 (unary a.f) := by
  intro x y hy
  rw [unary_single] at hy
  simpa only [degree,List.map_singleton,List.sum_singleton,add_zero] using
    a.grade [x] (by simp) y hy

theorem scalar_project (x : Letters k A) :
    scalar a c (M.proj x) = N.proj (unary a.f x) := by
  have e : (scalar a c).comp M.proj = N.proj.comp (unary a.f) := by
    apply ext_letter
    intro b
    by_cases h : M.g b = -1
    · have hz : Finsupp.single b (1:k) ∈ M.zeroLetters := by
        apply (M.mem_zeroLetters _).mpr
        intro d hd
        exact (congrArg M.g ((Finsupp.mem_support_single d b (1:k)).mp hd).1).trans h
      rw [LinearMap.comp_apply,scalar,LinearMap.comp_apply,LinearMap.comp_apply,
          section_proj c _ hz,LinearMap.comp_apply]
    · rw [LinearMap.comp_apply,M.projGrade b h,map_zero,LinearMap.comp_apply]
      symm
      apply N.proj_kill
      intro d hd
      have e := degree_zero a b d hd
      omega
  exact LinearMap.congr_fun e x

theorem scalar_one : scalar a c 1 = 1 := by
  conv => lhs; rw [← M.projUnit]
  rw [scalar_project,unary_single,a.strict.unit,N.projUnit]

variable (m : ∀ b, M.m [b] = 0) (n : ∀ b, N.m [b] = 0)

include m n in
theorem scalar_mul (x y : R) : scalar a c (x*y) = scalar a c x * scalar a c y := by
  obtain ⟨u,hu⟩ := c.surjective x
  obtain ⟨v,hv⟩ := c.surjective y
  change M.proj u.val = x at hu
  change M.proj v.val = y at hv
  rw [← hu,← hv,← proj_product,scalar_project,scalar_project,scalar_project,
      unary_product m n a.grade a.commute,proj_product]

def scalarAlg (c : Function.Bijective M.zeroCoordinates)
    (m : ∀ b, M.m [b] = 0) (n : ∀ b, N.m [b] = 0) :
    R →ₐ[k] S :=
  AlgHom.ofLinearMap (scalar a c) (scalar_one a c) (scalar_mul a c m n)

end HigherReconstruction.HHPrimitive.Rebase
