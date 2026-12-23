import HigherReconstruction.PaperJoins.Sec053OriginalCobarTotalSignedDG
import HigherReconstruction.PaperJoins.Sec053OrdinaryTaylorLiftChainOnActualUnitQuotient

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)
private abbrev ptS : PUnit.{1} := PUnit.unit

/-- Same quotient, actual paste, and total differential -q. -/
abbrev signedOnePointSource53 : AlgebraDG k :=
  originalSignedCobarDG53 (OneNativeObject.objectwise M hm) ptS

/-- The true row of blocks is a strictly unital Taylor morphism into the
signed total algebra itself. The empty word is zero, but the marked single
word is the unit class. -/
def signedOnePointUnit53 :
    {p : Words k J →ₗ[k] (signedOnePointSource53 M hm).T //
      Taylor M (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d p} := by
  let U := signedOnePointSource53 M hm
  let eta : Words k J →ₗ[k] U.T := chosenGeneratorRow53 M hm
  refine ⟨eta, ?_⟩
  refine ⟨chosenGenerator_empty53 M hm, chosenGenerator_grade53 M hm,
    chosenGenerator_mark53 M hm, chosenGenerator_strict53 M hm, ?_⟩
  apply HHBarMap.ext_word
  intro w
  change eta (M.b (word w)) = -U.d (eta (word w)) + quadratic M.g eta (word w)
  simpa only [quadratic_word, originalGeneratorCuts53] using
    originalSignedCobarGeneratorEquation53 M hm w

/-- The inverse direction of ordinary restriction. No coordinates or
nontriviality of the target are used. The derivative is the already
checked whole linear equality on the actual unit ideal quotient. -/
def signedStrictOfActualTaylor53 (Y : AlgebraDG k)
    (p : {t : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d t}) :
    StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d := by
  let U := signedOnePointSource53 M hm
  let V := OneNativeObject.objectwise M hm
  let L : U.T →ₗ[k] Y.T := originalChosenTaylorLift53 (Y:=Y) M p.val hm p.property
  have unit : L 1 = 1 := originalTaylorQuotRead_one53 (Y:=Y) M V p.val p.property ptS
  let A : U.T →ₐ[k] Y.T := {
    toFun := L
    map_zero' := L.map_zero
    map_add' := L.map_add
    map_one' := unit
    map_mul' := fun x y => originalTaylorQuotRead_paste53 (Y:=Y) M V p.val p.property ptS ptS ptS x y
    commutes' := fun c => by
      calc
        _ = L (c • (1:U.T)) := congrArg L (Algebra.algebraMap_eq_smul_one c)
        _ = c • (1:Y.T) := (L.map_smul c 1).trans (congrArg (fun z : Y.T => c • z) unit)
        _ = _ := (Algebra.algebraMap_eq_smul_one c).symm }
  refine { alg := A, grade := ?_, chain := ?_ }
  · intro i x hx
    exact originalTaylorQuotRead_grade53 (Y:=Y) M V p.val p.property ptS ptS i hx
  · intro x
    exact LinearMap.congr_fun (originalTaylorLift_signedChainOnQuotient53 (Y:=Y) M hm p.val p.property) x

/-- Forward direction: evaluation along this very unit on every word.
The target is any ordinary one-object dg algebra of this universe. -/
def signedActualTaylorOfStrict53 (Y : AlgebraDG k)
    (g : StrictDG (signedOnePointSource53 M hm).W (signedOnePointSource53 M hm).d Y.W Y.d) :
    {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p} := by
  let U := signedOnePointSource53 M hm
  let eta := (signedOnePointUnit53 M hm).val
  have t : Taylor M U.W U.d eta := (signedOnePointUnit53 M hm).property
  refine ⟨g.alg.toLinearMap.comp eta, ?_⟩
  refine ⟨(congrArg g.alg t.empty).trans g.alg.map_zero, fun w => g.grade (t.grade w),
    (congrArg g.alg t.unit).trans g.alg.map_one,
    fun w hw n => (congrArg g.alg (t.strict w hw n)).trans g.alg.map_zero, ?_⟩
  have h : eta.comp M.b = -(U.d.comp eta) + quadratic M.g eta := t.chain
  have d : g.alg.toLinearMap.comp U.d = Y.d.comp g.alg.toLinearMap := LinearMap.ext g.chain
  rw [LinearMap.comp_assoc,h,LinearMap.comp_add,LinearMap.comp_neg,quadratic_map,
    ← LinearMap.comp_assoc,d,LinearMap.comp_assoc]

#print axioms signedOnePointUnit53
#print axioms signedStrictOfActualTaylor53
#print axioms signedActualTaylorOfStrict53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
