import HigherReconstruction.PeifferLiteralTaylorWordDesuspension31
import HigherReconstruction.PeifferLiteralNativeTaylorGammaWordRead31

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










/-- The actual original unary image of the unsuspended Taylor ternary
coefficient, evaluated on three actual original degree-zero inputs. -/
def actualNativeBKSTernary31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    (Corner.data (C R M) k).Q := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  exact F (letter (BarVariation.taylor (BarDesuspension.twist T.M.g T.M.m)
    (letter (E x) * letter (E y) * letter (E z))))

theorem actualNativeBKSTernary_eq_neg31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    actualNativeBKSTernary31 i x y z = -actualNativeRawTernary i x y z := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  have h (p : A₁) (j : T.J) (hj : j ∈ (E p).support) : T.M.g j = -1 := by
    have hp : E p ∈ T.M.zeroLetters := by
      change ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).val ∈ T.M.zeroLetters
      exact ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).property
    exact (T.M.mem_zeroLetters _).mp hp j hj
  exact (literal_desuspension_word_even31 T.M.g T.M.m F (E x) (E y) (E z)
    (h x) (h y)).trans (congrArg Neg.neg (actualNativeRawTernary_word31 i x y z).symm)

theorem actualNativeBKSTernary_closed31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    actualNativeBKSTernary31 i x y z ∈ W.piece 1 ⊓ LinearMap.ker W.d := by
  letI := A.active
  rw [actualNativeBKSTernary_eq_neg31]
  exact Submodule.neg_mem _ (actualNativeRawTernary_closed i x y z)

#print axioms actualNativeBKSTernary_eq_neg31
#print axioms actualNativeBKSTernary_closed31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
