import HigherReconstruction.PeifferMarkedFullUnmarkedBKSProjection31
import HigherReconstruction.PeifferMarkedFullOddClassRead31
import HigherReconstruction.PeifferMarkedFullSameChoiceCubicProject31

/-! At the original selected transfer Choice the two real odd words
have the same H^-1 class, not necessarily the same raw value. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open IsLocalRing ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}

local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k

theorem literalFullSameChoiceCubic_nativeBKS_class31
    (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    let t := actualPeifferTaylorChoice i
    markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z) =
      markedFullCycleClass31 W (-1) (literalFullNativeBKSCycle31 i x y z) := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  apply (markedFullOddClass_eq_iff_projection31 W _ _).mpr
  exact (markedFullSameChoiceCubic_project31 W t x y z).trans
    (literalFullNativeBKSCycle_project31 i x y z).symm

#print axioms literalFullSameChoiceCubic_nativeBKS_class31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
