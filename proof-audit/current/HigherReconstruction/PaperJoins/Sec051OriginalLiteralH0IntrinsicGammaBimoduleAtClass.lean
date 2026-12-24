import HigherReconstruction.PaperJoins.Sec051OriginalGammaSandwichReadLaw
import HigherReconstruction.PaperJoins.Sec051OriginalCechDualSandwichAtAllClasses
import HigherReconstruction.PaperJoins.Sec051OriginalLiteralGammaFractionMarkAndAction
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u

-- Same approved budget, before *any* actual dependent binder.
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {k R M : Type u}
variable [ik : Field k] [iR : CommRing R] [ikR : Algebra k R]
variable [IsLocalRing R] [iNoeth : IsNoetherianRing R]
variable [iM : AddCommGroup M] [iRM : Module R M] [iFin : Module.Finite R M]
variable [ikM : Module k M] [itower : IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
variable [iE : AddCommGroup E] [iZE : Module (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [iF : AddCommGroup F] [iZF : Module (Subalgebra.center R ((Standard.C R M).A k)) F]
variable [iG : AddCommGroup G] [iZG : Module (Subalgebra.center R ((Standard.C R M).A k)) G]
variable (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E)
variable (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F)
variable (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
variable (hj : Function.Injective j)
variable (h0 : LinearMap.ker f = LinearMap.range j)
variable (h1 : LinearMap.ker g = LinearMap.range f)
variable [injE : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [injF : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]


variable {P : Pack k ((Standard.C R M).A k)}
variable (s : OriginalMCMCoefficientStatement51 k R M P t)

-- The original odd bimodule action tested on an arbitrary actual native
-- H1 class. Unlike failed 1242, we do not declare the giant PairingSandwich
-- proposition: all arguments including the individual x,z are supplied.
def originalIntrinsicGammaBimoduleAt51
    (a b : ((Standard.C R M).A k))
    (x : COS.H (full ((Standard.C R M).data k)) (-1))
    (z : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) :=
  pairingSandwichAlongRead51
    (H:=COS.H (full ((Standard.C R M).data k)) (-1))
    (X:=H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1)
    (Y:=Loc.H t ((Standard.C R M).A k)) (K:=k)
    (fun x z => originalOddIntoActualGammaDual51 s j f g hj h0 h1 x z)
    (fun x z => originalOddIntoLiteralH0Dual51 s x z)
    (originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1)
    (originalOddSandwichFn51 (k:=k) (R:=R) (M:=M) a b)
    (intrinsicGammaSandwich51 (t:=t) j f g hj h0 h1 a b)
    (originalLiteralCechSandwich51 (t:=t) a b)
    (fun x z => originalIntrinsicGammaDualEvaluation51 s j f g hj h0 h1 x z)
    (fun x y => originalLiteralCechDualSandwichLaw51 s a b x y)
    (fun z => originalIntrinsicGammaSandwichReadAt51 (t:=t) j f g hj h0 h1 a b z)
    x z

#print axioms originalIntrinsicGammaBimoduleAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
