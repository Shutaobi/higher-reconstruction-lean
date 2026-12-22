import HigherReconstruction.SCMono
import HigherReconstruction.OneLoopModel

/-!
# A Jacobi-algebra isomorphism to the formal line gives the actual scalar-series presentation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

abbrev Line (k : Type) [Field k] := Free k Unit

def digits (k : Type) [Field k] : Line k →ₗ[k] (ℕ → k) where
  toFun a := OneLoop.decode () (bare a)
  map_add' := by intros;funext n;rfl
  map_smul' := by intros;funext n;rfl

theorem digits_one (k : Type) [Field k] : digits k 1 = OneLoop.unit k :=
  (OneLoop.line k (i:=()) (fun _ => Subsingleton.elim _ _)).one

theorem digits_product (a b : Line k) :
    digits k (a*b) = OneLoop.prod (digits k a) (digits k b) :=
  OneLoop.decode_product (i:=()) (fun _ => Subsingleton.elim _ _)
    (asFormal a).property (asFormal b).property

theorem digits_bijective (k : Type) [Field k] : Function.Bijective (digits k) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have e := congrArg (OneLoop.encode ()) h
    change OneLoop.encode () (OneLoop.decode () (asFormal a).val) =
      OneLoop.encode () (OneLoop.decode () (asFormal b).val) at e
    rw [OneLoop.encode_decode (fun _ => Subsingleton.elim _ _) (asFormal a).property,
      OneLoop.encode_decode (fun _ => Subsingleton.elim _ _) (asFormal b).property] at e
    exact e
  · intro f
    exact ⟨(⟨OneLoop.encode () f,OneLoop.encode_valid () f⟩ : Formal k Unit),
      OneLoop.decode_encode () f⟩

variable [Fintype J] {W : Series k J}

def scalarQuotient (φ : JacRing W ≃ₐ[k] Line k) : Series k J →ₗ[k] (ℕ → k) :=
  (digits k).comp (φ.toLinearMap.comp ((πFree W).toLinearMap.comp (rectify k J)))

theorem scalarQuotient_apply (φ : JacRing W ≃ₐ[k] Line k) (u : Free k J) :
    scalarQuotient φ (bare u) = digits k (φ (πFree W u)) := by
  change digits k (φ (πFree W (rectify k J (asFormal u).val))) = _
  rw [rectify_value]

def linePresentation (φ : JacRing W ≃ₐ[k] Line k) : OneLoop.Presentation W where
  q := scalarQuotient φ
  one := by
    change scalarQuotient φ (bare 1) = _
    rw [scalarQuotient_apply,map_one,map_one,digits_one]
  add := fun _ _ => map_add _ _ _
  smul := by intro a P _;exact map_smul (scalarQuotient φ) a P
  mul := by
    intro P Q hp hq
    let a : Free k J := (⟨P,hp⟩ : Formal k J)
    let b : Free k J := (⟨Q,hq⟩ : Formal k J)
    change scalarQuotient φ (bare (a*b)) =
      OneLoop.prod (scalarQuotient φ (bare a)) (scalarQuotient φ (bare b))
    rw [scalarQuotient_apply,scalarQuotient_apply,scalarQuotient_apply,map_mul,map_mul,
      digits_product]
  onto := by
    intro f
    obtain ⟨a,rfl⟩ := (digits_bijective k).2 f
    obtain ⟨b,rfl⟩ := φ.surjective a
    obtain ⟨z,rfl⟩ := πFree_surjective W b
    exact ⟨bare z,(asFormal z).property,scalarQuotient_apply φ z⟩
  kernel := by
    intro P hp
    let a : Free k J := (⟨P,hp⟩ : Formal k J)
    change scalarQuotient φ (bare a) = 0 ↔ bare a ∈ jac (order J) W
    rw [scalarQuotient_apply,←map_zero (digits k),(digits_bijective k).1.eq_iff,
      ←map_zero φ,φ.injective.eq_iff]
    exact jac_ker _

theorem line_unique [CharZero k] (h : Normal (bouquet J) W) (φ : JacRing W ≃ₐ[k] Line k) :
    (∃ a : J, ∀ b, b = a) ∧ W = 0 := by
  apply (linePresentation φ).unique_minimal (graded _ _ h)
  intro n hn
  rw [minimal _ h n hn,map_zero]

#print axioms digits_bijective
#print axioms linePresentation
#print axioms line_unique
end HigherReconstruction.PCDual.GZ.Jacobi.Single
