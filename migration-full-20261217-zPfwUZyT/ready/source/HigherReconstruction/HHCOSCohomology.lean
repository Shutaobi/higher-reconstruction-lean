import HigherReconstruction.HHCOSInput

/-!
# The same cohomology map in the bar, dg, and minimal-model presentations

Convert between two concrete presentations of boundaries. In particular,
the class of a word of length one in a transition is computed by its
unary map; no independent comparison isomorphism is used.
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


variable (P : DGSide U Q) (s : Transition N U)
  (n : ∀ b, N.m [b] = 0)

theorem boundaries_eq (i : ℤ) :
    LinearMap.range (HHSemi.boundary P i) = At.boundaries P.weight P.dQ i := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,h,e⟩
    exact ⟨⟨y,h⟩,Subtype.ext e⟩

def identify (i : ℤ) : HHSemi.Cohom P i ≃ₗ[k] At.H P.weight P.dQ i :=
  Submodule.quotEquivOfEq _ _ (boundaries_eq P i)

theorem identify_mk (i : ℤ) (x : HHSemi.cycles P i) :
    identify P i (HHSemi.cls P i x) = (At.boundaries P.weight P.dQ i).mkQ x :=
  Submodule.quotEquivOfEq_mk _ _ _ _

theorem taylor_letter (x : Letters k B) :
    P.taylorQ s (letter x) = P.unaryQ s x := by
  rw [taylorQ,LinearMap.comp_apply,expand_letter,coreQ,LinearMap.comp_apply]
  have e : corestrict (letter (unary s.f x)) = unary s.f x :=
    LinearMap.congr_fun Model.corestrict_letter_id _
  rw [e]
  rfl

theorem lift_eq (q : ℤ) (x : Top k N.g q) :
    unaryLift (taylor P s) n q x = Layer.lift P s (Cut.minUnary n) q x :=
  Subtype.ext (taylor_letter P s (out k N.g q x))

theorem class_eq (q : ℤ) (x : Top k N.g q) :
    classes (taylor P s) n q x = identify P (q+1) (Layer.onH P s (Cut.minUnary n) q x) := by
  rw [classes,LinearMap.comp_apply,lift_eq,Layer.onH_apply,identify_mk]

theorem classes_bijective (qi : Function.Bijective (Unary.onH (N.d₁_unary U s.amap))) (q : ℤ) :
    Function.Bijective (classes (taylor P s) n q) := by
  have e : ⇑(classes (taylor P s) n q) =
      ⇑(identify P (q+1)) ∘ ⇑(Layer.equiv P s (Cut.minUnary n) q qi) :=
    funext (class_eq P s n q)
  rw [e]
  exact (identify P _).bijective.comp (Layer.equiv P s (Cut.minUnary n) q qi).bijective

def project : At.H P.weight P.dQ 0 →ₗ[k] S :=
  (HHSemi.πH P).comp (identify P 0).symm.toLinearMap

theorem project_mk (x : At.cycles P.weight P.dQ 0) :
    project P ((At.boundaries P.weight P.dQ 0).mkQ x) = P.π x.val := by
  rw [project,LinearMap.comp_apply,LinearEquiv.coe_coe,← identify_mk,
    LinearEquiv.symm_apply_apply,HHSemi.πH_apply]

theorem project_bijective (h : HHSemi.Presents P) :
    Function.Bijective (project P) :=
  ((HHSemi.presents_iff P).mp h).comp (identify P 0).symm.bijective

theorem project_class (x : Top k N.g (-1)) :
    project P (classes (taylor P s) n (-1) x) = N.zeroCoordinates x := by
  refine (project_mk P (unaryLift (taylor P s) n (-1) x)).trans ?_
  rw [lift_eq,Layer.lift_apply]
  change P.π (P.unsuspend (unary s.f x.val)) = N.proj x.val
  rw [P.proj,transition_proj]

end HigherReconstruction.HHPrimitive.COS
