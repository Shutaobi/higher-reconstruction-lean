import HigherReconstruction.HHBarWindowAugment

/-!
# §4: the Postnikov-stage model theorem

All clauses are conclusions. In particular the twisting equation, the
augmentation on the chosen quotient R, and the unary quasi-isomorphism
are proved, not supplied as fields of a comparison hypothesis. The
bottom c and the suspended cutoff c−1 are kept distinct.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {I : Type u} {N : Model k I R} (w : Window E N (c-1))


/-- The explicit cofree Taylor formulation of a homologically unital
minimal model N → Q/(Q^{<c}+d Q^{c−1}); we impose strict units. -/
def IsTruncationModel (h : c ≤ 0) (N : Model k I R)
    (F : Words k I →ₗ[k] P.Trunc c) (G : Letters k I →ₗ[k] P.Trunc c) : Prop :=
  N.d₁ = 0 ∧
  (∀ i, c-1 ≤ N.g i) ∧
  F (word []) = 0 ∧
  (∀ z, F (word z) ∈ P.truncW c (degree N.g z + 1)) ∧
  F (word [N.u]) = 1 ∧
  (∀ z, N.u ∈ z → 2 ≤ z.length → F (word z) = 0) ∧
  (P.truncπ h).toLinearMap.comp F = N.τ ∧
  F.comp N.b = -((P.truncD c).comp F) + quadratic N.g F ∧
  (∀ x, F (letter x) = G x) ∧
  ∃ e : (P.truncD c).comp G = G.comp N.d₁, Function.Bijective (Unary.onH e)

theorem window_model (h : c ≤ 0) (bottom : ∀ i, c-1 ≤ N.g i)
    (minimal : E.d₁ = 0) (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    P.IsTruncationModel h N (P.windowTaylor t w) (P.windowUnary t w) :=
  ⟨window_minimal w minimal,bottom,P.windowTaylor_nil t w,P.windowTaylor_grade t w,
   P.windowTaylor_unit t w,P.windowTaylor_strict t w,P.truncπ_windowTaylor t w h,
   P.windowTaylor_equation t w,P.windowTaylor_unary t w,
   P.windowUnary_chain t w minimal,P.windowUnary_bijective t w minimal qi⟩

theorem cutWindow_model (h : c ≤ 0) (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    let c' : c-1 ≤ -1 := by omega
    let e := minimal_letters E minimal
    let D := Cut.model E e c'
    let W := Cut.window E e c'
    P.IsTruncationModel h D (P.windowTaylor t W) (P.windowUnary t W) ∧
      (P.windowTaylor t W).comp (expand (Cut.projection E e c').f) = P.cutTaylor c t := by
  intro c' e D W
  exact ⟨P.window_model t W h (Cut.bottom E e c') minimal qi,P.windowTaylor_projection t W⟩

theorem postnikov_model (r : ℕ) (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    ∃ (F : Words k (Cut.Index E.g (-(r : ℤ)-1)) →ₗ[k] P.Trunc (-(r : ℤ)))
      (G : Letters k (Cut.Index E.g (-(r : ℤ)-1)) →ₗ[k] P.Trunc (-(r : ℤ))),
      P.IsTruncationModel (by omega : -(r : ℤ) ≤ 0)
        (Cut.model E (minimal_letters E minimal) (by omega : -(r : ℤ)-1 ≤ -1)) F G ∧
      F.comp (expand (Cut.projection E (minimal_letters E minimal)
        (by omega : -(r : ℤ)-1 ≤ -1)).f) = P.cutTaylor (-(r : ℤ)) t := by
  exact ⟨_,_,P.cutWindow_model t (by omega : -(r : ℤ) ≤ 0) minimal qi⟩

variable (w₀ : Window E N (0-1))

theorem windowZero_unary (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    Function.Bijective (P.windowUnary t w₀) := by
  have q := (Unary.bijective_iff _).mp (P.windowUnary_bijective t w₀ minimal qi)
  rw [window_minimal w₀ minimal,P.truncD_zero] at q
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := q.inj x rfl 0 hx
    exact hy
  · intro y
    obtain ⟨x,_,z,e⟩ := q.surj y rfl
    exact ⟨x,by simpa only [LinearMap.zero_apply,add_zero] using e⟩

theorem windowZero_strict (z : List I) (len : 2 ≤ z.length) :
    P.windowTaylor t w₀ (word z) = 0 := by
  have l := degree_le_length N.g N.nonpos z
  have e := P.windowTaylor_grade t w₀ z
  rwa [P.trunc_below 0 (by omega : degree N.g z+1 < 0),Submodule.mem_bot] at e

#print axioms cutWindow_model
#print axioms postnikov_model
#print axioms windowZero_unary
#print axioms windowZero_strict
end HigherReconstruction.HHBarMap.DGSide


