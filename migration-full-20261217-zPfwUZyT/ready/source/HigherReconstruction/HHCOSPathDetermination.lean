import HigherReconstruction.HHCOSOverMatrix
import HigherReconstruction.HHCOSCutTracks

/-!
# Actual zigzags and the fixed-label Postnikov theorem

One direction needs only the endpoints and an arbitrary bare dg path.
For the reverse direction the COS adjunction is the named external input.
The Ext test quantifies over *all* simple right modules, with the second
algebra action transported along the specific H⁰ map of the path.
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
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (above : Intrinsic.Above P₁ d) (above' : Intrinsic.Above P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))


include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem path_determination (read : Reads φ (dgCutoff d hd) p)
    (cos : HasEnvelope M m) :
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    (∃ a, Represents t s qi qi' m n d hd p a) ∧
    (∀ a, Represents t s qi qi' m n d hd p a →
      (Extension φ m n (suspendedCutoff d hd) a ↔ Matches φ P₁ P₂ d)) ∧
    (Matches φ P₁ P₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
    (Matches φ P₁ P₂ d ↔ layers φ h₁ h₂ (1-d)) ∧
    (Matches φ P₁ P₂ d ↔ Nonempty (Span φ P₁ P₂)) ∧
    (Matches φ P₁ P₂ d ↔ Over φ P₁ P₂) := by
  intro h₁ h₂
  let rep := Represents t s qi qi' m n d hd p
  have info (a) (r : rep a) :
      (Extension φ m n (suspendedCutoff d hd) a ↔ Matches φ P₁ P₂ d) ∧
      (Matches φ P₁ P₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
      (heads φ h₁ h₂ (1-d) ↔ Extension φ m n (suspendedCutoff d hd) a) ∧
      (layers φ h₁ h₂ (1-d) ↔ Extension φ m n (suspendedCutoff d hd) a) := by
    have e := stagePhi_unique φ m n (suspendedCutoff d hd) coords coords' a r.2.1
      ((representative_label φ t s qi qi' m n d hd coords coords' p a r).mp read)
    rw [← e]
    exact postnikov t s qi qi' m n d hd coords coords' fg fg' above above'
      roots Z residue a r.1 r.2.1
  obtain ⟨a,r⟩ := representative t s qi qi' m n d hd p
  obtain ⟨e,head,_,layer⟩ := info a r
  have back (o : Over φ P₁ P₂) : Matches φ P₁ P₂ d :=
    Over.matches φ t s qi qi' m n (IsLocalRing.maximalIdeal Z)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) residue o d
  have go (b : Matches φ P₁ P₂ d) : Nonempty (Span φ P₁ P₂) := by
    obtain ⟨F,_⟩ := e.mpr b
    exact strictify t s qi qi' m n coords coords' cos F
  refine ⟨⟨a,r⟩,fun f l => (info f l).1,head,(layer.trans e).symm,
    ⟨go,?_⟩,⟨?_,back⟩⟩
  · rintro ⟨X⟩
    exact back X.over
  · intro b
    exact (go b).some.over

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem over_iff_cut (cos : HasEnvelope M m) :
    Over φ P₁ P₂ ↔ CutOver φ P₁ P₂ (dgCutoff d hd) ∧ Matches φ P₁ P₂ d := by
  constructor
  · intro e
    exact ⟨Over.cut φ (dgCutoff d hd) e,
      Over.matches φ t s qi qi' m n (IsLocalRing.maximalIdeal Z)
        (IsLocalRing.maximalIdeal_le_jacobson ⊥) residue e d⟩
  · rintro ⟨⟨p,h⟩,b⟩
    exact (path_determination φ t s qi qi' m n d hd coords coords' fg fg' above above'
      roots Z residue p h cos).2.2.2.2.2.mp b

end HigherReconstruction.HHPrimitive.COS
