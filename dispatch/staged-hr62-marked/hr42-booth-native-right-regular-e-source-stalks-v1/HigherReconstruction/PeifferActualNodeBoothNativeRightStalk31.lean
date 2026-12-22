import HigherReconstruction.PeifferBoothNativeRightStalkMaps31
import HigherReconstruction.PeifferActualNodeBoothNativeRightChainCut31
import HigherReconstruction.PeifferActualNodeBoothRightSummand31

/-! The actual regular right module and its e-summand, now on the source
side as native stalks. Keep the original coefficient, inclusion, and
projection; no dg quotient or enhancement identification is claimed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Corner
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev actualNodeBoothNativeRegularStalk31 : ActualNodeBoothNativeRightCochain31 k :=
  nativeRightStalk31 (Λ := ActualNodeBoothLambda31 k) (ActualNodeBoothRightRegular31 k)

abbrev actualNodeBoothNativeEStalk31 : ActualNodeBoothNativeRightCochain31 k :=
  nativeRightStalk31 (Λ := ActualNodeBoothLambda31 k) (ActualNodeBoothRightE31 k)

def actualNodeBoothNativeStalkLeft31 (a : ActualNodeBoothLambda31 k) :
    NativeRightChain31 (actualNodeBoothNativeRegularStalk31 k)
      (actualNodeBoothNativeRegularStalk31 k) :=
  nativeRightStalkChain31 (Λ := ActualNodeBoothLambda31 k) (actualNodeBoothRegularLeft31 k a)

def actualNodeBoothNativeStalkIncl31 :
    NativeRightChain31 (actualNodeBoothNativeEStalk31 k) (actualNodeBoothNativeRegularStalk31 k) :=
  nativeRightStalkChain31 (Λ := ActualNodeBoothLambda31 k) (actualNodeBoothRightEIncl31 k)

def actualNodeBoothNativeStalkProj31 :
    NativeRightChain31 (actualNodeBoothNativeRegularStalk31 k) (actualNodeBoothNativeEStalk31 k) :=
  nativeRightStalkChain31 (Λ := ActualNodeBoothLambda31 k) (actualNodeBoothRightEProj31 k)

theorem actualNodeBoothNativeStalk_proj_incl31 (n : ℤ)
    (x : (actualNodeBoothNativeEStalk31 k).X n) :
    (actualNodeBoothNativeStalkProj31 k).app n ((actualNodeBoothNativeStalkIncl31 k).app n x) = x :=
  Subtype.ext (actualNodeBoothRightE_proj_incl31 k x.val)

theorem actualNodeBoothNativeStalk_incl_proj31 (n : ℤ)
    (x : (actualNodeBoothNativeRegularStalk31 k).X n) :
    (actualNodeBoothNativeStalkIncl31 k).app n ((actualNodeBoothNativeStalkProj31 k).app n x) =
      (nativeRightStalkChain31 (Λ := ActualNodeBoothLambda31 k)
        (actualNodeBoothRightEIdem31 k)).app n x :=
  Subtype.ext (actualNodeBoothRightE_incl_proj31 k x.val)

theorem actualNodeBoothNativeStalk_left_app_val31 (a : ActualNodeBoothLambda31 k) (n : ℤ)
    (x : (actualNodeBoothNativeRegularStalk31 k).X n) :
    ((actualNodeBoothNativeStalkLeft31 k a).app n x).val = actualNodeBoothRegularLeft31 k a x.val :=
  nativeRightStalkChain_app_val31 (actualNodeBoothRegularLeft31 k a) n x

#print axioms actualNodeBoothNativeRegularStalk31
#print axioms actualNodeBoothNativeEStalk31
#print axioms actualNodeBoothNativeStalk_proj_incl31
#print axioms actualNodeBoothNativeStalk_incl_proj31
#print axioms actualNodeBoothNativeStalk_left_app_val31
end HigherReconstruction.ResidueDual.Node
