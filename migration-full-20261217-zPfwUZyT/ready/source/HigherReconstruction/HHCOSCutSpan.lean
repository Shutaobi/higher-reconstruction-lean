import HigherReconstruction.HHCOSCutNatural

/-!
# The strictified span agrees with a chosen cut path on every class

The new span need not be equal to the given path in a localization.
What is proved is equality of their maps on *all* homogeneous cohomology
classes after passing to the actual good truncations.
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

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (d : ℤ) (hd : 2 ≤ d)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))
  (f : Arrow (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd)))


theorem extension_natural (r : Represents t s qi qi' m n d hd p f)
    (F : Iso φ M N)
    (e : (expand (Cut.down k N.g (1-d))).comp (expand F.f) =
      (expand f.f).comp (expand (Cut.down k M.g (1-d))))
    (q : Zigzag (side P₁) (side P₂))
    (a : ∀ i (x : Top k M.g i),
      classes (taylor P₂ s) n i (topUnary i F.gr x) =
        q.equiv (i+1) (classes (taylor P₁ t) m i x))
    (j : ℤ) (z : H (side P₁) j) :
    (P₂.cutArrow (2-d)).onH j (q.equiv j z) = p.equiv j ((P₁.cutArrow (2-d)).onH j z) := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨x,rfl⟩ := (classes_bijective P₁ t m qi i).surjective z
  rw [← a i x,to_window_class s qi' n d hd,to_window_class t qi m d hd,
    top_square φ m n d hd f F e i x]
  exact r.2.2 i (topUnary i (Cut.projection M m (suspendedCutoff d hd)).grade x)

theorem cut_natural_ext (q : Zigzag (side P₁) (side P₂))
    (a : ∀ j (z : H (side P₁) j),
      (P₂.cutArrow (2-d)).onH j (q.equiv j z) = p.equiv j ((P₁.cutArrow (2-d)).onH j z))
    (i : ℤ) : (q.cut (2-d)).equiv i = p.equiv i := by
  apply LinearEquiv.ext
  intro z
  rcases lt_or_ge i (2-d) with l|l
  · exact (P₂.cohomology_below (2-d) i l).elim _ _
  rcases lt_or_ge 0 i with g|g
  · exact ((truncated P₂ (2-d)).H_zero_of_weight (P₂.trunc_above (2-d) g)).elim _ _
  have onto : Function.Surjective ((P₁.cutArrow (2-d)).onH i) :=
    (P₁.cohomology_bijective (2-d) i l).surjective
  obtain ⟨x,rfl⟩ := onto z
  exact (q.cut_H l g x).trans (a i x)

def Follows (φ : R ≃ₐ[k] S) (d : ℤ) (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d))) : Prop :=
  ∃ X : Span φ P₁ P₂, ∀ i, (X.zigzag.cut (2-d)).equiv i = p.equiv i

include coords coords' in
theorem strictify_cut (cos : HasEnvelope M m) (r : Represents t s qi qi' m n d hd p f)
    (extendsF : Extension φ m n (suspendedCutoff d hd) f) :
    Follows φ d p := by
  obtain ⟨F,e⟩ := extendsF
  obtain ⟨X,a⟩ := strictify_classes (P:=P₁) (P':=P₂) t s m n qi qi' coords coords' cos F
  exact ⟨X,cut_natural_ext d p X.zigzag
    (extension_natural φ t s qi qi' m n d hd p f r F e X.zigzag a)⟩

end HigherReconstruction.HHPrimitive.COS
