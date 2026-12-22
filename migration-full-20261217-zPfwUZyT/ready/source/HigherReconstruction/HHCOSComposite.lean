import HigherReconstruction.HHCOSCohomology

/-!
# The actual second map p₂ F

Use a coalgebra composite to check all Taylor coefficients and take
the inverse on the marked degree-q piece from the given full isomorphism.
No invertibility of the maps on cohomology is inserted for the composite.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {φ} (P : DGSide U Q) (s : Transition N U) (F : Iso φ M N)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)

def composite : Words k A →ₗ[k] Q := (P.taylorQ s).comp (expand F.f)

theorem composite_taylor : Taylor M P.weight P.dQ (composite P s F) := by
  have c₁ : Coal M (model φ N) (expand F.f) :=
    Coal.of_array F.gr F.st F.forward.id0
  have c₂ : Coal (model φ N) (model φ U) (expand s.f) :=
    Coal.of_array s.grade s.strict (transition φ s).id0
  have h : (model φ U).b.comp ((expand s.f).comp (expand F.f)) =
      ((expand s.f).comp (expand F.f)).comp M.b := by
    change U.b.comp _ = _
    rw [← LinearMap.comp_assoc,s.amap,LinearMap.comp_assoc,F.comm,LinearMap.comp_assoc]
  obtain ⟨t,_,e⟩ := (c₂.comp c₁).transition h
  have ht := taylor (dg φ P) t
  have eq : (dg φ P).taylorQ t = composite P s F := by
    rw [taylorQ,e,composite,taylorQ,LinearMap.comp_assoc]
    rfl
  rw [eq] at ht
  exact ht

theorem top_bijective (q : ℤ) : Function.Bijective (topUnary q F.gr) := by
  have a : Function.LeftInverse (topUnary q F.gr') (topUnary q F.gr) := by
    intro x
    apply Subtype.ext
    apply read_letter_eq
    change letter (unary F.g (unary F.f x.val)) = letter x.val
    rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,F.inv,LinearMap.id_apply]
  have b : Function.RightInverse (topUnary q F.gr') (topUnary q F.gr) := by
    intro x
    apply Subtype.ext
    apply read_letter_eq
    change letter (unary F.f (unary F.g x.val)) = letter x.val
    rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,F.inv',LinearMap.id_apply]
  exact ⟨a.injective,b.surjective⟩

theorem composite_class (q : ℤ) (x : Top k M.g q) :
    classes (composite_taylor P s F) m q x =
      classes (taylor P s) n q (topUnary q F.gr x) := by
  apply congrArg (At.boundaries P.weight P.dQ (q+1)).mkQ
  apply Subtype.ext
  change composite P s F (letter x.val) = P.taylorQ s (letter (unary F.f x.val))
  rw [composite,LinearMap.comp_apply,expand_letter]

include n in
theorem composite_bijective (qi : Function.Bijective (Unary.onH (N.d₁_unary U s.amap))) (q : ℤ) :
    Function.Bijective (classes (composite_taylor P s F) m q) := by
  have e : ⇑(classes (composite_taylor P s F) m q) =
      ⇑(classes (taylor P s) n q) ∘ ⇑(topUnary q F.gr) :=
    funext (composite_class P s F m n q)
  rw [e]
  exact (classes_bijective P s n qi q).comp (top_bijective F q)

include n in
theorem composite_zero (x : Top k M.g (-1)) :
    project P (classes (composite_taylor P s F) m (-1) x) = φ (M.zeroCoordinates x) := by
  rw [composite_class P s F m n,project_class]
  exact LinearMap.congr_fun F.projection x.val

end HigherReconstruction.HHPrimitive.COS
