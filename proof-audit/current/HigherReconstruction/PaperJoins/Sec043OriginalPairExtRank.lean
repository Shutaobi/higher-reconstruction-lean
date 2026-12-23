import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.SimpleModule.Basic
import HigherReconstruction.PaperJoins.Sec043OriginalFixedRelative
import HigherReconstruction.PaperJoins.Sec043OriginalZeroPairZigzag
import HigherReconstruction.PaperJoins.Sec043OriginalZeroFixedTaylor

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
open HigherReconstruction.HHPrimitive.Rebase
universe u
variable {k : Type u} [Field k]

/-- This is the actual ordered-pair index over the good degree-zero
quotient of X; the vanishing concerns its indices, not only their values. -/
theorem originalPairEmpty43 (X : Negative k) (hx : Subsingleton (H X.D 0)) :
    IsEmpty (Pair k (X.Trunc 0)) :=
  ⟨fun i => originalZeroNoSimpleRight X hx i.1.carrier i.1.simple⟩

private theorem goodNontrivialOfPair43 (X : Negative k) (i : Pair k (X.Trunc 0)) :
    Nontrivial (X.Trunc 0) := by
  rcases subsingleton_or_nontrivial (X.Trunc 0) with h | h
  · have hz : Subsingleton (H X.D 0) :=
      ⟨fun x y => (baseLabel_bijective X).injective (h.elim _ _)⟩
    exact ((originalPairEmpty43 X hz).false i).elim
  · exact h

/-- There is no global assumption on either X.D.T or X.good0. An actual
simple pair already proves Nontrivial locally, so the genuine normalized
cochain complex computes this entry. In the empty-index case the function
still has the right domain, with *no* inserted dummy rank. -/
def originalPairExtRank43 (X : Negative k) (i : Pair k (X.Trunc 0)) (d : ℤ) : ℕ := by
  letI : Nontrivial (X.Trunc 0) := goodNontrivialOfPair43 X i
  letI : Nontrivial X.D.T := originalTotalNontrivial X
  exact Module.finrank k (Intrinsic.Ext (originalDGSide X) i.1.carrier i.2.carrier d)

/-- Abstract the two *specific* DG-sides, not either of the two simple
modules. The latter retain their original right actions; on the other
side only the scalar algebra changes by θ⁻¹. No resolutions here. -/
private def labelledExtEntries43
    {R S Q₁ Q₂ A B : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    [Ring Q₁] [Algebra k Q₁] [Ring Q₂] [Algebra k Q₂]
    {U : Model k A R} {V : Model k B S}
    (θ : R ≃ₐ[k] S) (P₁ : DGSide U Q₁) (P₂ : DGSide V Q₂) (d : ℤ) : Prop :=
  ∀ i : Pair k R,
    Module.finrank k (Intrinsic.Ext P₁ i.1.carrier i.2.carrier d) =
    Module.finrank k (Rebase.transportedExt θ P₂ i.1.carrier i.2.carrier d)

/-- Rebundling the two finite simple modules. The tactic never searches
inside a normalized complex and never rewrites one module action into
another: both conclusions already use the same transported action. -/
private theorem labelledExtEntries_iff_matches43
    {R S Q₁ Q₂ A B : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    [Ring Q₁] [Algebra k Q₁] [Ring Q₂] [Algebra k Q₂]
    {U : Model k A R} {V : Model k B S}
    (θ : R ≃ₐ[k] S) (P₁ : DGSide U Q₁) (P₂ : DGSide V Q₂) (d : ℤ)
    {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
    [Module.Finite Z R] (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
    (res : Function.Surjective (algebraMap k (Z ⧸ I))) :
    labelledExtEntries43 θ P₁ P₂ d ↔ Rebase.Matches θ P₁ P₂ d := by
  constructor
  · intro h S₁ S₂ _ _ _ _ _ _ _ _ _ _
    exact h (Intrinsic.simple (R := R) I hI res S₁, Intrinsic.simple (R := R) I hI res S₂)
  · intro h i
    exact h i.1.carrier i.2.carrier

/-- The two proof parameters permit writing the genuine normal complexes
even in the branch in which *no* simple pair exists. For any pair these
parameters are consequences, not extra hypotheses (see below). Fix the
DG sides BEFORE traversing the pairs. -/
def originalPairExtMatrix43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (d : ℤ) : Prop :=
  ∀ (hx : Nontrivial X.D.T) (hy : Nontrivial Y.D.T),
    letI : Nontrivial X.D.T := hx
    letI : Nontrivial Y.D.T := hy
    labelledExtEntries43 θ (originalDGSide X) (originalDGSide Y) d

theorem originalPairExtMatrix_empty43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) (d : ℤ) : originalPairExtMatrix43 X Y θ d := by
  intro _ _
  exact fun i => ((originalPairEmpty43 X hx).false i).elim

theorem originalPairExtMatrix_iff_Matches43 (X Y : Negative k)
    [Nontrivial X.D.T] [Nontrivial Y.D.T] (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (d : ℤ)
    {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [Module.Finite Z (X.Trunc 0)]
    (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
    (res : Function.Surjective (algebraMap k (Z ⧸ I))) :
    originalPairExtMatrix43 X Y θ d ↔ Rebase.Matches θ (originalDGSide X) (originalDGSide Y) d := by
  have fixed := labelledExtEntries_iff_matches43 θ (originalDGSide X) (originalDGSide Y) d I hI res
  constructor
  · intro h
    exact fixed.mp (h inferInstance inferInstance)
  · intro h _ _
    exact fixed.mpr h

/-- A pair supplies both nontriviality proofs used by the matrix.
No arbitrary target pair is chosen: θ identifies the very same two
modules, and supplies a target nonzero unit. -/
theorem originalPairBothTotals43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (i : Pair k (X.Trunc 0)) : Nontrivial X.D.T ∧ Nontrivial Y.D.T := by
  letI : Nontrivial (X.Trunc 0) := goodNontrivialOfPair43 X i
  letI : Nontrivial (Y.Trunc 0) :=
    ⟨⟨θ 0, θ 1, fun h => zero_ne_one (θ.injective h)⟩⟩
  exact ⟨originalTotalNontrivial X, originalTotalNontrivial Y⟩

/-- Converse if a branch discriminator is specified existentially instead:
one original right simple is enough (take the same carrier twice). The
residue hypotheses are precisely those already needed to store a finite
right simple; no second center, choice of a distinguished global simple,
or nonzero cochain algebra is requested. -/
theorem originalPairNonempty_iff_good043 (X : Negative k)
    {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [Module.Finite Z (X.Trunc 0)]
    (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
    (res : Function.Surjective (algebraMap k (Z ⧸ I))) :
    Nonempty (Pair k (X.Trunc 0)) ↔ Nontrivial (X.Trunc 0) := by
  constructor
  · rintro ⟨i⟩
    exact goodNontrivialOfPair43 X i
  · intro h
    letI : Nontrivial (X.Trunc 0) := h
    obtain ⟨J, hJ⟩ := Ideal.exists_maximal ((X.Trunc 0)ᵐᵒᵖ)
    let P : Submodule (X.Trunc 0)ᵐᵒᵖ (X.Trunc 0)ᵐᵒᵖ := J
    let V := (X.Trunc 0)ᵐᵒᵖ ⧸ P
    letI : IsSimpleModule (X.Trunc 0)ᵐᵒᵖ V :=
      (isSimpleModule_iff_isCoatom (m := P)).mpr hJ.out
    let v : SimpleRight k (X.Trunc 0) := Intrinsic.simple (R := X.Trunc 0) I hI res V
    exact ⟨(v, v)⟩

#print axioms originalPairBothTotals43
#print axioms originalPairNonempty_iff_good043
#print axioms originalPairEmpty43
#print axioms originalPairExtRank43
#print axioms originalPairExtMatrix_empty43
#print axioms originalPairExtMatrix_iff_Matches43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
