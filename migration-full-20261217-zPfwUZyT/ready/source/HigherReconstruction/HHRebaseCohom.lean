import HigherReconstruction.HHRebaseModel

/-!
# Finiteness and the actual two actions under φ

The underlying complexes are literally the same.  Degree-zero lifts
selected by the two presentations may differ; compare their actions
through the proved null-homotopies on boundaries, not by equating lifts.
No common central ring for the two dg algebras is needed.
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


variable {P : DGSide U Q} (h : HHSemi.Presents P) (p : HHSemi.Presents (dg φ P))

theorem rep (x : R) : P.π (p.rep x).val = φ x := by
  apply φ.symm.injective
  exact (p.π_rep x).trans (φ.symm_apply_apply x).symm

theorem left (i : ℤ) (x : R) (v : p.Graded i) :
    x • v = φ x • (show h.Graded i from v) := by
  exact h.congr i (a:=p.rep x) (b:=h.rep (φ x)) ((rep φ p x).trans (h.π_rep _).symm) v

theorem right (i : ℤ) (x : R) (v : p.Graded i) :
    p.rightAlg i (op x) v = h.rightAlg i (op (φ x)) v :=
  h.right_congr i (a:=p.rep x) (b:=h.rep (φ x)) ((rep φ p x).trans (h.π_rep _).symm) v

def toCommon (i : ℤ) : h.Graded i →ₛₗ[φ.symm.toRingEquiv.toRingHom] p.Graded i where
  toFun := id
  map_add' _ _ := rfl
  map_smul' s v := by
    change s • v = φ.symm s • (show p.Graded i from v)
    rw [left φ h p, φ.apply_symm_apply]

include h in
theorem finite (i : ℤ) (fg : Module.Finite S (h.Graded i)) :
    Module.Finite R (p.Graded i) := by
  letI : RingHomSurjective φ.symm.toRingEquiv.toRingHom := ⟨φ.symm.surjective⟩
  exact Module.Finite.of_surjective (toCommon φ h p i) Function.surjective_id

end HigherReconstruction.HHPrimitive.Rebase
