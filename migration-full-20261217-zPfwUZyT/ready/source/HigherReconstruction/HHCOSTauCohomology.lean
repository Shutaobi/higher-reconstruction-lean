import HigherReconstruction.HHCOSTau

/-!
# Exact effect of τ≤0 on cohomology

The inclusion induces an isomorphism in every nonpositive degree.
It is a quasi-isomorphism precisely if positive cohomology vanishes.
At degree zero the lift uses the cycle subspace, and every possible
boundary comes from degree -1, which was retained in full.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


theorem bijective_subsingleton {X Y : Type u} [Nonempty X] (f : X → Y)
    (hx : Subsingleton X) (hy : Subsingleton Y) : Function.Bijective f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun a b _ => hx.elim _ _,fun y => ⟨x,hy.elim _ _⟩⟩

namespace AlgebraDG
variable (X : AlgebraDG k)

theorem H_zero_of_weight {i : ℤ} (h : X.W i = ⊥) : Subsingleton (H X i) := by
  have eq (z : H X i) : z = 0 := by
    obtain ⟨x,rfl⟩ := (At.boundaries X.W X.d i).mkQ_surjective z
    have hx : x.val ∈ X.W i := x.property.1
    rw [h,Submodule.mem_bot] at hx
    rw [show x = 0 from Subtype.ext hx,map_zero]
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

theorem incl_bijective (i : ℤ) (hi : i ≤ 0) : Function.Bijective (X.incl.onH i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x,rfl⟩ := (At.boundaries X.tau.W X.tau.d i).mkQ_surjective z
    rw [StrictDG.onH_mk,At.zero_iff,At.zero_iff]
    rintro ⟨y,hy,e⟩
    have h : y ∈ X.piece (i-1) := by rwa [X.tau_neg (by omega)]
    exact ⟨⟨y,X.piece_le _ h⟩,h,Subtype.ext e⟩
  · intro z
    obtain ⟨x,rfl⟩ := (At.boundaries X.W X.d i).mkQ_surjective z
    have h : x.val ∈ X.piece i :=
      X.piece_mem.mpr ⟨x.property.1,fun _ => x.property.2,by omega⟩
    let v : X.tau.T := ⟨x.val,X.piece_le _ h⟩
    let y : At.cycles X.tau.W X.tau.d i := ⟨v,h,Subtype.ext x.property.2⟩
    exact ⟨(At.boundaries X.tau.W X.tau.d i).mkQ y,rfl⟩

def inclEquiv (i : ℤ) (hi : i ≤ 0) : H X.tau i ≃ₗ[k] H X i :=
  LinearEquiv.ofBijective _ (X.incl_bijective i hi)

def Connective : Prop := ∀ i : ℤ, 0 < i → Subsingleton (H X i)

theorem connective_of_nonpositive (h : X.Nonpositive) : X.Connective :=
  fun i hi => X.H_zero_of_weight (h i hi)

theorem incl_quasi_iff : X.incl.QuasiIso ↔ X.Connective := by
  constructor
  · intro q i hi
    have hs := X.tau.connective_of_nonpositive X.tau_nonpositive i hi
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := (q i).surjective x
    obtain ⟨b,rfl⟩ := (q i).surjective y
    exact congrArg (X.incl.onH i) (hs.elim a b)
  · intro h i
    rcases le_or_gt i 0 with hi|hi
    · exact X.incl_bijective i hi
    · exact bijective_subsingleton _ (X.tau.connective_of_nonpositive X.tau_nonpositive i hi)
        (h i hi)

end AlgebraDG

theorem Zigzag.connective (p : Zigzag X Y) : X.Connective ↔ Y.Connective := by
  constructor
  · intro h i hi
    exact ⟨fun x y => (p.equiv i).symm.injective ((h i hi).elim _ _)⟩
  · intro h i hi
    exact ⟨fun x y => (p.equiv i).injective ((h i hi).elim _ _)⟩

end HigherReconstruction.HHPrimitive.COS
