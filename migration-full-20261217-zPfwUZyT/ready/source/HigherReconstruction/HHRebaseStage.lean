import HigherReconstruction.HHRebaseInduced

/-!
# The first stage computes the same H⁰ as the full model

A degree-zero vector has no coordinates outside the retained
alphabet. Projection and inclusion therefore provide inverse
coordinate changes even when the cut is at degree zero.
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


variable {q : ℤ} (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (h : q ≤ -1)

theorem cutCoordinates (c : Function.Bijective M.zeroCoordinates) :
    Function.Bijective (Cut.model M m h).zeroCoordinates := by
  constructor
  · have gr : Word.Degree (Cut.model M m h).g M.g 0 (Cut.raw k M.g q) := by
      intro a b hb
      rw [Cut.raw_single] at hb
      rw [add_zero]
      exact congrArg M.g ((Finsupp.mem_support_single b a.val (1:k)).mp hb).1
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h0 : Cut.raw k M.g q x.val ∈ M.zeroLetters := by
      apply (M.mem_zeroLetters _).mpr
      intro a ha
      simpa only [add_zero] using gr.pure
        (((Cut.model M m h).mem_zeroLetters _).mp x.property) a ha
    let y : M.zeroLetters := ⟨_,h0⟩
    have hy : y = 0 := c.injective (hx.trans (map_zero M.zeroCoordinates).symm)
    have he : Cut.raw k M.g q x.val = 0 := congrArg Subtype.val hy
    apply Subtype.ext
    change x.val = 0
    exact (LinearMap.congr_fun (Cut.clip_raw (k:=k) M.g q) x.val).symm.trans
      ((congrArg (Cut.clip k M.g q) he).trans (map_zero _))
  · intro r
    obtain ⟨x,hx⟩ := c.surjective r
    refine ⟨⟨Cut.clip k M.g q x.val,?_⟩,(Cut.proj_clip M h _).trans hx⟩
    apply ((Cut.model M m h).mem_zeroLetters _).mpr
    intro a ha
    have hb := Finsupp.mem_support_iff.mp ha
    rw [Cut.clip_eval] at hb
    exact (M.mem_zeroLetters _).mp x.property a.val (Finsupp.mem_support_iff.mpr hb)

variable (c : Function.Bijective M.zeroCoordinates) (e : Function.Bijective N.zeroCoordinates)
  (a : Arrow (Cut.model M m h) (Cut.model N n h)) (iso : Function.Bijective (unary a.f))

def stagePhi (c : Function.Bijective M.zeroCoordinates)
    (e : Function.Bijective N.zeroCoordinates)
    (iso : Function.Bijective (unary a.f)) : R ≃ₐ[k] S :=
  induced a (cutCoordinates m h c) (cutCoordinates n h e) iso
    (Cut.minimal M m h) (Cut.minimal N n h)

theorem stagePhi_realizes :
    Realizes (stagePhi m n h a c e iso) (Cut.model M m h) (Cut.model N n h) a.f :=
  induced_realizes a (cutCoordinates m h c) (cutCoordinates n h e) iso
    (Cut.minimal M m h) (Cut.minimal N n h)

theorem stagePhi_unique (hz : Realizes φ (Cut.model M m h) (Cut.model N n h) a.f) :
    stagePhi m n h a c e iso = φ :=
  realizes_unique _ _ (stagePhi_realizes m n h c e a iso) hz (cutCoordinates m h c)

end HigherReconstruction.HHPrimitive.Rebase
