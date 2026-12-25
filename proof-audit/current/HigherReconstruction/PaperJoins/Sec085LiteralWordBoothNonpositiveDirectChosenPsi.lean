import HigherReconstruction.PaperJoins.Sec085LiteralBoothWordComparisonAtColumn

/-! Transport the actual comparison in the literal Drinfeld quotient to
the actual canonical SY table, using the already proved identity-on-label
CW evaluator in every degree. The only Booth input is the named
comparison theorem on that literal quotient. The final chosen strict map is this transported map itself; no independent h choice is required. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.BoundedCoh BRTV.BoundedQuotient
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.SYStalk.CWArityRows31
open FormalDiagonalHessian
open DiagonalClasses (cycles cls exacts)
open HHPrimitive.COS HHBarMap.DGSide HHArityCone
open FiniteQuotient FiniteQuotient.Standard
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
universe u v
private theorem nativeRawSumCohomBijection85
    {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
    (X Y : S) (n : ℤ) :
    Function.Bijective (fun x : T.Hom X Y n => actualTableRawSumHCohomEquiv31 T X Y n x) :=
  (actualTableRawSumHCohomEquiv31 T X Y n).bijective

variable (k R M : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Dfull" => full (actualSYBoothSourceData85 k R M)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "WordEnd" => nativeWordCochain31 k (nativePerfectK31 R) (ColObj) (ColObj)
local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "Y" => actualSYBoothColumnEnd85 k R M
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)

namespace NativeLiteralWordBoothComparison85
variable {k R M} (B : NativeLiteralWordBoothComparison85 k R M)

omit [IsLocalRing R] in
theorem transported_cohomology (n : ℤ) (x : HHPrimitive.COS.H Dfull n) :
    B.transported.onH n x =
      actualTableRawSumHCohomEquiv31 (SYtbl) (ColObj) (ColObj) n
        (actualSYWordOnH31 k CW (ColObj) (ColObj) n (B.onH n x)) := by
  obtain ⟨z,rfl⟩ := (At.boundaries (Dfull).W (Dfull).d n).mkQ_surjective x
  let G := actualSYWordTargetGen31 k CW
  let hd := actualSYWordTarget_zeroComm31 k CW
  let hi := actualSYWordTarget_id31 k CW
  let hm := actualSYWordTarget_zeroMul31 k CW
  let he := actualSYWordTarget_epsDiff31 k CW
  let w := B.cycle n z
  let t := wordTargetCycles31 k (nativePerfectK31 R) G hd hi hm he (ColObj) (ColObj) n w
  have eq : B.transported.cycles n z =
      actualTableRawSumCycleEquiv31 (SYtbl) (ColObj) (ColObj) n t := by
    apply Subtype.ext
    change B.transported.alg z.val =
      actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) n
        (actualSYWordEval31 k CW (ColObj) (ColObj) n (B.map n ⟨z.val,z.property.1⟩))
    exact B.toFamily.strict_onGrade n (⟨z.val,z.property.1⟩ : (Dfull).W n)
  rw [StrictDG.onH_mk,eq,B.onH_cls]
  change _ = actualTableRawSumHCohomEquiv31 (SYtbl) (ColObj) (ColObj) n
    (wordTargetH31 k (nativePerfectK31 R) G hd hi hm he (ColObj) (ColObj) n
      (cls (WordEnd) n w))
  have hw :
      wordTargetH31 k (nativePerfectK31 R) G hd hi hm he (ColObj) (ColObj) n
        (cls (WordEnd) n w) = cls ((SYtbl).hom (ColObj) (ColObj)) n t :=
    wordTargetH_cls31 k (nativePerfectK31 R) G hd hi hm he (ColObj) (ColObj) n w
  have hr :
      actualTableRawSumHCohomEquiv31 (SYtbl) (ColObj) (ColObj) n
        (cls ((SYtbl).hom (ColObj) (ColObj)) n t) =
      (At.boundaries (Y).W (Y).d n).mkQ
        (actualTableRawSumCycleEquiv31 (SYtbl) (ColObj) (ColObj) n t) :=
    actualTableRawSumHCohomEquiv_cls31 (SYtbl) (ColObj) (ColObj) n t
  exact hr.symm.trans (congrArg
    (actualTableRawSumHCohomEquiv31 (SYtbl) (ColObj) (ColObj) n) hw.symm)

variable {I : Type} [Fintype I] {F : P k I}

/-- The internal actual CW93 comparison transports nonpositive
bijectivity for the literal Booth map, preserving the map itself. -/
theorem transported_nonpositive
    (s : Fibre k R F) (cw : CW93PublishedFiniteStatement31 k R)
    (h : ∀ n : ℤ, n≤0 → Function.Bijective (B.onH n))
    (n : ℤ) (hn : n≤0) : Function.Bijective (B.transported.onH n) := by
  let c := nativeCW93PublishedChoice_on_fibre31 s cw
  have ff := nativeThetaFullFaithful_of_canonical_CW93_31 k c.reference c.nativeComparison
  have e : Function.Bijective (actualSYWordOnH31 k CW (ColObj) (ColObj) n) :=
    actualSYWordOnH_bijective31 k CW ff (ColObj) (ColObj) n
  have heq : (B.transported.onH n : HHPrimitive.COS.H Dfull n → _) =
      (fun z => actualTableRawSumHCohomEquiv31 (SYtbl) (ColObj) (ColObj) n
        (actualSYWordOnH31 k CW (ColObj) (ColObj) n (B.onH n z))) :=
    funext (B.transported_cohomology n)
  rw [heq]
  exact (nativeRawSumCohomBijection85 (SYtbl) (ColObj) (ColObj) n).comp
    (e.comp (h n hn))

#print axioms NativeLiteralWordBoothComparison85.transported_cohomology
#print axioms NativeLiteralWordBoothComparison85.transported_nonpositive
end NativeLiteralWordBoothComparison85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
