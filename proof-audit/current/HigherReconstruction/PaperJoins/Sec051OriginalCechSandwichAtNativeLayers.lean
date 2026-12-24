import HigherReconstruction.PaperJoins.Sec051OriginalGammaDualPointEvaluationAndOldMark

/- The original H0 sandwich on the old literal fraction coefficient, proved
on all classes separately from the genuine injective-resolution maps.
Pure-function composition avoids unification of large linear equivalences. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u

def PairingRead51 {H X Y K : Type u}
    (p : H → X → K) (q : H → Y → K) (c : X → Y) : Prop :=
  ∀ h x, p h x = q h (c x)

def PairingSandwich51 {H X K : Type u} (p : H → X → K)
    (m : H → H) (a : X → X) : Prop :=
  ∀ h x, p (m h) x = p h (a x)

def SandwichReadSquare51 {X Y : Type u} (c : X → Y) (a : X → X) (b : Y → Y) : Prop :=
  ∀ x, c (a x) = b (c x)

/-- Only point evaluations, the genuine read square and the old product
identity are combined. No assumption about the desired transported law. -/
theorem pairingSandwichAlongRead51 {H X Y K : Type u}
    (p : H → X → K) (q : H → Y → K) (c : X → Y)
    (m : H → H) (a : X → X) (b : Y → Y)
    (ev : PairingRead51 p q c) (old : PairingSandwich51 q m b)
    (hread : SandwichReadSquare51 c a b) :
    PairingSandwich51 p m a := by
  intro h x
  calc
    _ = q (m h) (c x) := ev (m h) x
    _ = q h (b (c x)) := old h (c x)
    _ = q h (c (a x)) := congrArg (q h) (hread x).symm
    _ = _ := (ev h (a x)).symm

/-- Full contragredient linear-dual action, available for end-ring and
normalization transport on an actual coefficient, not just marked vectors. -/
theorem actualDualReadContragredient51 {k X Y : Type u} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (c : X ≃ₗ[k] Y) (a : X →ₗ[k] X) (b : Y →ₗ[k] Y)
    (hread : SandwichReadSquare51 c a b) (w : Y →ₗ[k] k) :
    (c.symm.arrowCongr (LinearEquiv.refl k k)) (w.comp b) =
      ((c.symm.arrowCongr (LinearEquiv.refl k k)) w).comp a := by
  apply LinearMap.ext
  intro x
  change w (b (c x)) = w (c (a x))
  exact congrArg w (hread x).symm

/-- Extend the verified product equality by actual layer surjectivity. The
specializer supplies functions only, never a new equality on all classes. -/
theorem pairingSandwichViaLayers51 {H X Y K : Type u}
    (p : H → X → K) (m : H → H) (a : X → X) (onNum : Y → Y)
    (layer : ℕ → Y → X)
    (rep : ∀ z : X, ∃ (n : ℕ) (y : Y), layer n y = z)
    (read : ∀ n y, a (layer n y) = layer n (onNum y))
    (products : ∀ (x : H) (n : ℕ) (y : Y),
      p (m x) (layer n y) = p x (layer n (onNum y))) :
    PairingSandwich51 p m a := by
  intro x z
  obtain ⟨n,y,rfl⟩ := rep z
  exact (products x n y).trans (congrArg (p x) (read n y)).symm

#print axioms pairingSandwichViaLayers51
#print axioms pairingSandwichAlongRead51
#print axioms actualDualReadContragredient51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
attribute [local instance] cechKModule51

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalOddSandwichFn51 (a b : ((Standard.C R M).A k)) : (COS.H (full ((Standard.C R M).data k)) (-1)) → (COS.H (full ((Standard.C R M).data k)) (-1)) :=
  fun x => multiply (multiply ((fullH0 ((Standard.C R M).data k)).symm a) x rfl)
    ((fullH0 ((Standard.C R M).data k)).symm b) rfl

set_option maxHeartbeats 1400000 in
def originalLiteralCechSandwich51 (a b : ((Standard.C R M).A k)) : Module.End R (Loc.H t ((Standard.C R M).A k)) :=
  Loc.onH t ((Standard.C R M).A k) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a))

-- All layers of the literal, UNREDUCED Cech cokernel, including numerator torsion.
set_option maxHeartbeats 1400000 in
omit [IsLocalRing R] in
theorem originalLiteralCechSandwichLayer51 (a b y : ((Standard.C R M).A k)) (n : ℕ) :
    originalLiteralCechSandwich51 (t:=t) a b (Loc.layer t ((Standard.C R M).A k) n y) =
      Loc.layer t ((Standard.C R M).A k) n (b * (y * a)) :=
  Loc.onH_layer t ((Standard.C R M).A k) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) n y

#print axioms originalLiteralCechSandwichLayer51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
