import HigherReconstruction.HHPrimitiveFinitePostnikov

/-!
# §4: quantify over ordinary simple right modules, without resolution data

The direct normalized bar Hom groups are canonically comparable to the
cohomology computed by every K-projective resolution. No finite-dimensional
hypothesis is placed on S and T before quantifying. The central finite
module criterion proves that these indices exhaust the earlier bundled
ones in either direction.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


namespace Intrinsic
variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  (P : DGSide U Q) (P' : DGSide U' Q')

abbrev Ext (S T : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [IsScalarTower k Rᵐᵒᵖ S] [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    [IsScalarTower k Rᵐᵒᵖ T] (i : ℤ) :=
  NormalH P (rightAct k R S) (rightAct k R T) i

def Above (d : ℤ) : Prop :=
  ∀ (S T : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
    [IsSimpleModule Rᵐᵒᵖ T], ∀ i, d < i → Subsingleton (Ext P S T i)

def Matrix (d : ℤ) : Prop :=
  ∀ (S T : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
    [IsSimpleModule Rᵐᵒᵖ T],
    Module.finrank k (Ext P S T d) = Module.finrank k (Ext P' S T d)

def canonical : Resolutions P :=
  fun i => HigherReconstruction.HHBarMap.normalResolution P (rightAct k R i.carrier)

variable {P P'} (L : Resolutions P) (L' : Resolutions P') {d : ℤ}

def compute (i : Pair k R) (p : ℤ) :
    Ext P i.1.carrier i.2.carrier p ≃ₗ[k] pairLinear L i p :=
  normalToResolved (L i.1) (rightAct k R i.2.carrier) p

theorem to_bound (a : Above P d) (i : Pair k R) (p : ℤ) (hi : d < p) :
    Subsingleton (pairExt L i p) := by
  let c := compute L i p
  exact ⟨fun x y => c.symm.injective ((a i.1.carrier i.2.carrier p hi).elim _ _)⟩

theorem to_matrix (a : Matrix P P' d) : SameMatrix L L' d := by
  intro i
  rw [← (compute L' i d).finrank_eq,← (compute L i d).finrank_eq]
  exact (a i.1.carrier i.2.carrier).symm

variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
    [Module.Finite Z R] (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
    (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

def simple (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
    (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
    (S : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S] : SimpleRight k R where
  carrier := S
  finite := HHSemi.simple_right_finite k R S I hI residue

include hI residue in
theorem matrix_iff : Matrix P P' d ↔ SameMatrix L L' d := by
  refine ⟨to_matrix L L',fun a => ?_⟩
  intro S T _ _ _ _ _ _ _ _ _ _
  let i : Pair k R := (simple (R:=R) I hI residue S,simple (R:=R) I hI residue T)
  have e := a i
  rw [← (compute L' i d).finrank_eq,← (compute L i d).finrank_eq] at e
  exact e.symm

include hI residue in
theorem above_iff : Above P d ↔ ∀ i j, d < j → Subsingleton (pairExt L i j) := by
  refine ⟨to_bound L,fun a => ?_⟩
  intro S T _ _ _ _ _ _ _ _ _ _ j hj
  let i : Pair k R := (simple (R:=R) I hI residue S,simple (R:=R) I hI residue T)
  exact ⟨fun x y => (compute L i j).injective ((a i j hj).elim _ _)⟩

#print axioms canonical
#print axioms compute
#print axioms matrix_iff
#print axioms above_iff
end Intrinsic
end HigherReconstruction.HHPrimitive

