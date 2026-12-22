import HigherReconstruction.HHCOSCutCompare

/-!
# Collapse any path of actual sections to one minimal arrow

Representatives are required to track *every* homogeneous class of the
fixed path. Different choices induce exactly the same H⁰ isomorphism.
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

def Represents : Prop :=
  f.f [] = 0 ∧ Function.Bijective (unary f.f) ∧
  Tracks (dgCutoff d hd) (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
    (Cut.minimal M m (suspendedCutoff d hd)) (Cut.minimal N n (suspendedCutoff d hd)) p f

theorem representative : ∃ f, Represents t s qi qi' m n d hd p f :=
  compare_cut (dgCutoff d hd) (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
    (Cut.minimal M m (suspendedCutoff d hd)) (Cut.minimal N n (suspendedCutoff d hd)) p

theorem representative_reads (r : Represents t s qi qi' m n d hd p f) :
    Reads (stagePhi m n (suspendedCutoff d hd) f coords coords' r.2.1) (dgCutoff d hd) p :=
  reads_induced (dgCutoff d hd) (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
    (Cut.minimal M m (suspendedCutoff d hd)) (Cut.minimal N n (suspendedCutoff d hd))
    (cutCoordinates m (suspendedCutoff d hd) coords)
    (cutCoordinates n (suspendedCutoff d hd) coords') p f r.2.1 r.2.2

include coords coords' in
theorem representative_label (r : Represents t s qi qi' m n d hd p f) :
    Reads φ (dgCutoff d hd) p ↔
    Realizes φ (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd)) f.f :=
  tracks_label φ (dgCutoff d hd) (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
    (Cut.minimal M m (suspendedCutoff d hd)) (Cut.minimal N n (suspendedCutoff d hd))
    (cutCoordinates m (suspendedCutoff d hd) coords)
    (cutCoordinates n (suspendedCutoff d hd) coords') p f r.2.1 r.2.2

include t s qi qi' m n coords coords' in
theorem label_exists_unique : ∃! ψ : R ≃ₐ[k] S, Reads ψ (dgCutoff d hd) p := by
  obtain ⟨a,r⟩ := representative t s qi qi' m n d hd p
  refine ⟨_,representative_reads t s qi qi' m n d hd coords coords' p a r,?_⟩
  intro ψ y
  exact (stagePhi_unique ψ m n (suspendedCutoff d hd) coords coords' a r.2.1
    ((representative_label ψ t s qi qi' m n d hd coords coords' p a r).mp y)).symm

end HigherReconstruction.HHPrimitive.COS
