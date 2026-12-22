import HigherReconstruction.DiagonalBRTVFoldPointHighTailCore31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! A bounded complex of the actual high Fold rows, with cochain index -m.
The common coordinate space records both parity rows, but at each
degree the wrong parity is literally zero. No exactness assertion about
the Tate low quotient or the augmentation is made in this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed DiagonalWeights
open ExteriorFiniteBasis DiagonalTower PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

private theorem pointHighTail_weight_bound31 (n : ℕ) (i : Idx n) : weight n i ≤ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    change Idx n ⊕ Idx n at i
    rcases i with i | i
    · change weight n i ≤ (n+1:ℕ)
      have h := ih i
      omega
    · change weight n i + 1 ≤ (n+1:ℕ)
      have h := ih i
      omega

theorem pointHighTailTerm31_outside (n : ℤ)
    (h : n < -(Fintype.card I : ℤ) ∨ 0 < n) : Subsingleton (pointHighTailTerm31 (R:=R) hb n : Type u) := by
  have hnone : ∀ i : PointParityRows31 hb, ¬ pointHighTailMask31 hb n i := by
    intro i hi
    rcases i with i | i
    · change n ≤ 0 ∧ n%2=0 ∧ 1-n ≤ len I i.val at hi
      have hle : len I i.val ≤ (Fintype.card I : ℤ) :=
        pointHighTail_weight_bound31 (Fintype.card I) i.val
      rcases h with h | h <;> omega
    · change n ≤ 0 ∧ n%2≠0 ∧ 1-n ≤ len I i.val at hi
      have hle : len I i.val ≤ (Fintype.card I : ℤ) :=
        pointHighTail_weight_bound31 (Fintype.card I) i.val
      rcases h with h | h <;> omega
  exact ⟨fun x y => Subtype.ext (funext fun i => (x.property i (hnone i)).trans (y.property i (hnone i)).symm)⟩

abbrev PointHighTailIdx31 (n : ℤ) := {i : PointParityRows31 hb // pointHighTailMask31 hb n i}

def pointHighTailEquiv31 (n : ℤ) :
    (pointHighTailTerm31 (R:=R) hb n : Type u) ≃ₗ[R] (PointHighTailIdx31 hb n → R) := by
  classical
  exact {
    toFun := fun x i => x.val i.val
    invFun := fun z => ⟨(fun i => if h : pointHighTailMask31 hb n i then z ⟨i,h⟩ else 0), by
      intro i hi
      exact dif_neg hi⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      change (if h : pointHighTailMask31 hb n i then x.val i else 0) = x.val i
      by_cases hi : pointHighTailMask31 hb n i
      · rw [dif_pos hi]
      · rw [dif_neg hi, x.property i hi]
    right_inv := by
      intro z
      funext i
      change (if h : pointHighTailMask31 hb n i.val then z ⟨i.val,h⟩ else 0) = z i
      rw [dif_pos i.property]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def pointHighTailBasis31 (n : ℤ) :
    Module.Basis (PointHighTailIdx31 hb n) R (pointHighTailTerm31 (R:=R) hb n) := by
  classical
  exact (Pi.basisFun R _).map (pointHighTailEquiv31 (R:=R) hb n).symm

def pointHighTailComplex31 : BoundedCoh R where
  cochain := {
    X n := pointHighTailTerm31 (R:=R) hb n
    d := pointHighTailD31 s hb
    dd := pointHighTailD31_square s hb }
  finiteTerm n := Module.Finite.of_basis (pointHighTailBasis31 (R:=R) hb n)
  lower := -(Fintype.card I : ℤ)
  upper := 0
  outside n h := pointHighTailTerm31_outside (R:=R) hb n h

theorem pointHighTailComplex31_projective :
    BoundedCoh.NativeBoundedProjective31 (pointHighTailComplex31 s hb) := by
  intro n
  change Module.Projective R (pointHighTailTerm31 (R:=R) hb n)
  letI : Module.Free R (pointHighTailTerm31 (R:=R) hb n) :=
    Module.Free.of_basis (pointHighTailBasis31 (R:=R) hb n)
  infer_instance

#print axioms pointParityD31_square
#print axioms pointHighTailD31_square
#print axioms pointHighTailTerm31_outside
#print axioms pointHighTailEquiv31
#print axioms pointHighTailComplex31
#print axioms pointHighTailComplex31_projective
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
