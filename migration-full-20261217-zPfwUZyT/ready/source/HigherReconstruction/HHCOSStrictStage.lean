import HigherReconstruction.HHBarLiftPostnikov
import HigherReconstruction.HHCOSApplications

/-!
# Strict dg comparison of the actual quotients, followed by strictification

The input is a single unital dg quasi-isomorphism of the good cuts.
Every compatible choice of the lifted minimal-section comparison has
the same unary map. The conclusion is a span of dg quasi-isomorphisms;
it does not assert that the original dg map lifts as a strict dg map.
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

variable (F : StrictDG (P₁.truncW (2-d)) (P₁.truncD (2-d))
    (P₂.truncW (2-d)) (P₂.truncD (2-d))) (hf : F.QuasiIso)

set_option maxHeartbeats 1600000 in
include qi qi' m n d hd coords coords' fg fg' roots above above' residue hf in
theorem strict_stage (cos : HasEnvelope M m) :
    let ψ := strictLabel t s qi qi' m n coords coords' d hd F hf
    let h := suspendedCutoff d hd
    let rep := Represented t s m n d hd F
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    (∃ a, rep a) ∧
    (∀ a, rep a → ∃ b : Function.Bijective (unary a.f),
      stagePhi m n h a coords coords' b = ψ) ∧
    ((Matches ψ P₁ P₂ d ∨ heads ψ h₁ h₂ (1-d) ∨ layers ψ h₁ h₂ (1-d)) ↔
      ((∀ a, rep a → Extension ψ m n h a) ∧ Nonempty (Span ψ P₁ P₂))) := by
  intro ψ h rep h₁ h₂
  let I := IsLocalRing.maximalIdeal Z
  have hI : I ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥
  let L₁ := Intrinsic.canonical P₁
  let L₂ := Intrinsic.canonical P₂
  have matchIff := matches_iff ψ L₁ L₂ I hI residue (d:=d)
  obtain ⟨existsRep,each,head,layer,_,allExt⟩ := strict_postnikov L₁ L₂ t s qi qi' m n
    coords coords' fg fg' roots I hI residue d hd (Intrinsic.to_bound L₁ above)
    (Intrinsic.to_bound L₂ above') F hf
  refine ⟨existsRep,?_,?_⟩
  · intro a r
    obtain ⟨b,p,_⟩ := each a r
    exact ⟨b,stagePhi_unique ψ m n h coords coords' a b p⟩
  · constructor
    · intro test
      have eq : matrices ψ L₁ L₂ d := test.elim matchIff.mp (fun v => v.elim head.mpr layer.mp)
      have all := allExt.mpr eq
      obtain ⟨a,r⟩ := existsRep
      obtain ⟨u,_⟩ := all a r
      exact ⟨all,strictify t s qi qi' m n coords coords' cos u⟩
    · intro result
      exact .inl (matchIff.mpr (allExt.mp result.1))

end HigherReconstruction.HHPrimitive.COS
