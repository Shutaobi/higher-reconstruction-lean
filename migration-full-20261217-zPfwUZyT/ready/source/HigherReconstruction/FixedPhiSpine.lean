import HigherReconstruction.FixedPhi
import HigherReconstruction.FixedPhiDual
import HigherReconstruction.FixedPhiNormalization
import HigherReconstruction.Spine

/-!
# Connecting Corollary 4.7 to Theorem 5.3

This file eliminates the free extension premise of fixedPhi_criterion.
The output is the exact predicate consumed by the recovery and isolated/
single-curve applications of the reconstruction spine. The two δ-conditions
are numerical consequences of NCCR duality, not proved geometrically here.
-/

namespace HigherReconstruction
open FixedPhi

variable {k C D M N : Type*} [Field k] [CommRing C] [CommRing D]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module C M] [Module D N] [SMulCommClass C k M] [SMulCommClass D k N]
  {I : Type*} {A : I → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]
  {E T P : I → I → Type*} {X Y : I}
  {Sections : ℕ → Type*} {Full S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
  {a : Actions k C (A X) M} {b : Actions k D (A Y) N}

/-- Corollary 4.7 and Lemma 5.2 give the fixed-φ criterion required
by Spine.recovery_5_3, Spine.corollary_5_4, Spine.corollary_7_8 and
Spine.corollary_8_5. The same restriction map is used on both sides. -/
theorem fixedPhi_from_tower [Finite (MaximalSpectrum D)]
    (s : Stages k A X Y E T P (Sections 1) Full)
    (depth : Spine.Postnikov k 1 Sections Full S₁ S₂ s.restrict)
    (δ₁ : ∀ f i j, (depth.compare f).source.ext i j = if i = j then 1 else 0)
    (δ₂ : ∀ f i j, (depth.compare f).target.ext i j = if i = j then 1 else 0)
    (x : a.cycles) (y : b.cycles)
    (coordinates : Sections 1 ≃ FirstIso x y)
    (compatible : ∀ f, (coordinates f).h0 = s.firstH0 f)
    (scalars : EndScalars b)
    (t : ∀ φ : A X ≃ₐ[k] A Y, Change a b φ) :
    Spine.FixedCriterion (fun z : Zig E X Y ↦ z.h0 s.read)
      (fun φ ↦ (t φ).transportEquiv) (cyclic C (a.kappa x)) (cyclic D (b.kappa y)) :=
  fun φ ↦ fixedPhi_criterion s (Spine.three_extension depth δ₁ δ₂)
    x y coordinates compatible scalars φ (t φ)


/-- Expand the two numerical δ-premises using the duality data one pair
of simples at a time, and the scalar premise using the finite-free residue
frame from the last step of Proposition 5.1. -/
theorem fixedPhi_from_duality [Finite (MaximalSpectrum D)]
    {O R ι : Type*} [CommRing O] [Ring R] [Algebra O R] [Module O N] [Fintype ι]
    (frame : DualFrame b O R ι)
    (s : Stages k A X Y E T P (Sections 1) Full)
    (depth : Spine.Postnikov k 1 Sections Full S₁ S₂ s.restrict)
    (cy₁ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).source.ext i j))
    (cy₂ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).target.ext i j))
    (x : a.cycles) (y : b.cycles)
    (coordinates : Sections 1 ≃ FirstIso x y)
    (compatible : ∀ f, (coordinates f).h0 = s.firstH0 f)
    (t : ∀ φ : A X ≃ₐ[k] A Y, Change a b φ) :
    Spine.FixedCriterion (fun z : Zig E X Y ↦ z.h0 s.read)
      (fun φ ↦ (t φ).transportEquiv) (cyclic C (a.kappa x)) (cyclic D (b.kappa y)) :=
  fixedPhi_from_tower s depth (fun f i j ↦ (cy₁ f i j).delta)
    (fun f i j ↦ (cy₂ f i j).delta) x y coordinates compatible frame.endScalars t

#print axioms fixedPhi_from_tower
#print axioms fixedPhi_from_duality

end HigherReconstruction
