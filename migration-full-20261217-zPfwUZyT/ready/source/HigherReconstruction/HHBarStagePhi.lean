import HigherReconstruction.HHBarStageZero
import HigherReconstruction.HHBarWindowAugment

/-!
# §4: the coefficient homomorphism of a stage map is forced

The chosen projections on cohomology identify H⁰(Q) with R. This
module uses those projections explicitly. The unique specified φ
commutes with the original stage augmentations and is unchanged by
further good truncation, not just conjugate to some isomorphism.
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



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace StrictDG
variable {c' c'' a : ℤ}
  (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c') (P'.truncD c'))
  (G : StrictDG (P'.truncW c') (P'.truncD c') (P''.truncW c'') (P''.truncD c''))
  (h : c ≤ b) (h' : c' ≤ b) (h'' : c'' ≤ b)


variable (hc : c ≤ 0) (hc' : c' ≤ 0) (hc'' : c'' ≤ 0)


variable (p₀ : Function.Bijective P.projectHZero) (p₀' : Function.Bijective P'.projectHZero)
  (p₀'' : Function.Bijective P''.projectHZero)


noncomputable def stagePhiHom : R →ₐ[k] R' :=
  P'.projectHZero.comp ((F.stageZeroHom hc').comp
    (AlgEquiv.ofBijective P.projectHZero p₀).symm.toAlgHom)

theorem stagePhiHom_class (x : P.HZero) :
    F.stagePhiHom hc' p₀ (P.projectHZero x) =
      P'.projectHZero (F.stageZeroHom hc' x) := by
  let u := AlgEquiv.ofBijective P.projectHZero p₀
  change P'.projectHZero (F.stageZeroHom hc' (u.symm (u x))) = _
  rw [u.symm_apply_apply]

theorem stagePhiHom_square (x : P.Trunc c) :
    F.stagePhiHom hc' p₀ (P.truncπ hc x) = P'.truncπ hc' (F.alg x) := by
  change F.stagePhiHom hc' p₀ (P.projectHZero (P.truncZero.symm (P.cutMap hc x))) = _
  rw [stagePhiHom_class,stageZeroHom_natural]
  rfl

include p₀ in
theorem stage_surjective : Function.Surjective (P.truncπ hc) :=
  p₀.surjective.comp (P.truncZero.symm.surjective.comp (P.cutMap_surj hc))

theorem stagePhiHom_unique (φ : R →ₐ[k] R')
    (sq : ∀ x, φ (P.truncπ hc x) = P'.truncπ hc' (F.alg x)) :
    φ = F.stagePhiHom hc' p₀ := by
  apply AlgHom.ext
  intro r
  obtain ⟨x,rfl⟩ := stage_surjective hc p₀ r
  rw [sq,stagePhiHom_square]

include hc in
theorem stagePhiHom_comp : (F.thenMap G).stagePhiHom hc'' p₀ =
    (G.stagePhiHom hc'' p₀').comp (F.stagePhiHom hc' p₀) := by
  symm
  apply stagePhiHom_unique _ hc
  intro x
  rw [AlgHom.comp_apply,stagePhiHom_square,stagePhiHom_square]
  rfl

theorem stagePhiHom_restrict (hb : b ≤ 0) :
    (F.restrictStage h').stagePhiHom hb p₀ = F.stagePhiHom (h'.trans hb) p₀ := by
  rw [stagePhiHom,stageZeroHom_restrict]
  rfl

include hc p₀' in
theorem stagePhiHom_bijective_iff :
    Function.Bijective (F.stagePhiHom hc' p₀) ↔ Function.Bijective (F.onH 0) := by
  let u := AlgEquiv.ofBijective P.projectHZero p₀
  change Function.Bijective (P'.projectHZero ∘ ((F.stageZeroHom hc') ∘ u.symm)) ↔ _
  rw [Function.Bijective.of_comp_iff' p₀',Function.Bijective.of_comp_iff _ u.symm.bijective,
    F.stageZeroHom_bijective_iff hc hc']

include hc p₀' in
noncomputable def stagePhi (is0 : Function.Bijective (F.onH 0)) : R ≃ₐ[k] R' :=
  AlgEquiv.ofBijective (F.stagePhiHom hc' p₀) ((F.stagePhiHom_bijective_iff hc hc' p₀ p₀').mpr is0)

theorem stagePhi_square (is0 : Function.Bijective (F.onH 0)) (x : P.Trunc c) :
    F.stagePhi hc hc' p₀ p₀' is0 (P.truncπ hc x) = P'.truncπ hc' (F.alg x) :=
  F.stagePhiHom_square hc hc' p₀ x

theorem stagePhi_unique (is0 : Function.Bijective (F.onH 0)) (φ : R ≃ₐ[k] R')
    (sq : ∀ x, φ (P.truncπ hc x) = P'.truncπ hc' (F.alg x)) :
    φ = F.stagePhi hc hc' p₀ p₀' is0 := by
  apply AlgEquiv.ext
  intro r
  obtain ⟨x,rfl⟩ := stage_surjective hc p₀ r
  rw [sq,stagePhi_square]

#print axioms stagePhiHom_comp
#print axioms stagePhiHom_restrict
#print axioms stagePhiHom_bijective_iff
#print axioms stagePhi_square
#print axioms stagePhi_unique
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


