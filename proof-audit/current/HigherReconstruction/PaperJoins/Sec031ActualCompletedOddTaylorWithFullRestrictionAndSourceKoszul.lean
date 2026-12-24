import HigherReconstruction.PaperJoins.Sec031TrueOddGraphExtensionAsLinearOperatorAndAffirmedKoszulSymmetry
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.HHAngularCFApplication
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 800000

/-- The old decoder of an arbitrary even PBW vector after genuine doubling. -/
private theorem originalIntegralRelabelIsPush31 [CharZero k] (P : Palette k I) (z : E P→₀k) :
    Finsupp.lmapDomain k k (fun a : E P => twice a) z=push twice zeroQ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x a =>
    rw [push_single,zeroQ,sign_zero,mul_one]
    change Finsupp.mapDomain _ (Finsupp.single x a)=Finsupp.single _ a
    simp only [Finsupp.mapDomain_single]

private theorem originalIntegralDoubledGroundReads31 (P : Palette k I) (n : ℕ) (u : Arrays P)
    (w : List (E P)) :
    originalOddIntegralExtensionL31 P n u (w.map twice) = Finsupp.lmapDomain k k twice (u w) := by
  classical
  let half := fun z : E P=>(z.1,z.2/2)
  have hd : ∀z∈w.map twice,z.2%2=0 := by
    intro z hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    change (2*b.2)%2=0
    omega
  have hword (v : List (E P)) : (v.map twice).map half = v := by
    induction v with
    | nil => rfl
    | cons a t ih =>
      have eq : half (twice a)=a := by
        obtain ⟨c,r⟩:=a
        change (c,2*r/2)=(c,r)
        rw [show 2*r/2=r by omega]
      exact congrArg₂ List.cons eq ih
  change originalOddInterpolationReadL31 P n (w.map twice) u=_
  simp only [originalOddInterpolationReadL31,if_pos hd,LinearMap.comp_apply,LinearMap.proj_apply]
  change Finsupp.lmapDomain k k twice (u ((w.map twice).map half))=_
  rw [hword]

/-- Not just on the dense basis, nor modulo gauge: the literal restriction
is a left inverse on **every** input cochain. This does not make the lift
a Lie map. -/
theorem originalIntegralLiftHasExactLiteralRestriction31 [CharZero k] (P : Palette k I)
    (n : ℕ) (u : Arrays P) : restrict P (originalOddIntegralExtensionL31 P n u)=u := by
  funext w
  change P.basic.repr ((P.odd.repr.symm (originalOddIntegralExtensionL31 P n u (w.map twice))).fst)=u w
  rw [originalIntegralDoubledGroundReads31,originalIntegralRelabelIsPush31,decode_base]
  change P.basic.repr (P.basic.repr.symm (u w))=u w
  exact P.basic.repr.apply_symm_apply _

/-- The finite-ground operator at fixed aerial arity in the genuine native
suspended conventions on BOTH ends. -/
def originalSignedArityLift31 [CharZero k] (P : Palette k I) (n : ℕ) : Module.End k (Arrays P) :=
  (Unsuspend.move (wt true P.g)).toLinearMap.comp
    ((originalOddIntegralExtensionL31 P n).comp (Unsuspend.move (Unsuspend.susp P)).toLinearMap)

theorem originalSignedArityLiftRestrictsToInput31 [CharZero k] (P : Palette k I) (n : ℕ) (u : Arrays P) :
    restrict P (originalSignedArityLift31 P n u)=u := by
  change restrict P (Unsuspend.move (wt true P.g) (originalOddIntegralExtensionL31 P n
    (Unsuspend.move (Unsuspend.susp P) u)))=u
  rw [original_restrict_commutes_with_move31,originalIntegralLiftHasExactLiteralRestriction31]
  exact Unsuspend.shunt_twice _ _

/-- Evaluation agrees with the genuine physical odd candidate on its *same*
aerial basis row, not merely after restriction. -/
theorem originalSignedLiftOnActualSelectedBasis31 [CharZero k]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    originalSignedArityLift31 P X.length (TaylorAt A o P X) =
      Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X) := by
  have h := congrFun (Unsuspend.undo_taylor A o P) X
  change Unsuspend.move (Unsuspend.susp P) (TaylorAt A o P X)=Unsuspend.component A o P X at h
  change Unsuspend.move _ (originalOddIntegralExtensionL31 P _ (Unsuspend.move _ _))=_
  rw [h,original_true_oddCF_is_linear_extension_of_its_even_table31]

/-- A specific shifted odd array on arbitrary inputs of the *complete*
selected source. No finite-support restriction on the source is imposed;
each output word of the interpolation reads finitely many even ground
words of the complete even Taylor series. -/
def originalCompletedOddTaylor31 [CharZero k] {P : Palette k I} {W : ℕ} (T : Series P W) (u : Word k I) : Arrays P :=
  originalSignedArityLift31 P u.length (Stage.Shift.eval T u)

theorem originalCompletedOddTaylorRestrictsExactly31 [CharZero k] {P : Palette k I} {W : ℕ}
    (T : Series P W) (u : Word k I) :
    restrict P (originalCompletedOddTaylor31 T u)=Stage.Shift.eval T u :=
  originalSignedArityLiftRestrictsToInput31 P u.length _

/-- Separate linearity on all source inputs, not just formally linear on
PBW monomials. The argument n of the genuine linear lift is independent
of the particular source element put into the slot. -/
theorem originalCompletedOddTaylorIsSeparatelyLinear31 [CharZero k] {P : Palette k I} {W : ℕ}
    (T : Series P W) (l r : Word k I) (p : ℤ) :
    ∃F : Weight.Pos k I W (p+1) →ₗ[k] Arrays P, ∀x,
      F x=originalCompletedOddTaylor31 T (l++(p,x.val)::r) := by
  obtain ⟨G,h⟩ := Stage.Shift.slot T l r p
  let n:=l.length+(r.length+1)
  refine ⟨(originalSignedArityLift31 P n).comp G,?_⟩
  intro x
  have len : (l++(p,x.val)::r).length=n := by simp [n]
  change originalSignedArityLift31 P n (G x)=originalSignedArityLift31 P _ _
  rw [h x,len]

/-- Genuine Koszul source-symmetry on the same arbitrary completed inputs.
Proving the corresponding bracket/equation in the completion is a separate task. -/
theorem originalCompletedOddTaylorHasKoszulExchange31 [CharZero k] {P : Palette k I} {W : ℕ}
    (T : Series P W) (hs : Stage.Shift.Swap T) (l r : Word k I) (x y : Letter k I)
    (h : Stage.Shift.admissible W (l++x::y::r)) :
    originalCompletedOddTaylor31 T (l++x::y::r)=
      Weight.χ k (x.1*y.1) • originalCompletedOddTaylor31 T (l++y::x::r) := by
  have len : (l++x::y::r).length=(l++y::x::r).length := by simp
  unfold originalCompletedOddTaylor31
  rw [len,hs l r x y h,map_smul]

#print axioms originalIntegralLiftHasExactLiteralRestriction31
#print axioms originalSignedLiftOnActualSelectedBasis31
#print axioms originalCompletedOddTaylorRestrictsExactly31
#print axioms originalCompletedOddTaylorIsSeparatelyLinear31
#print axioms originalCompletedOddTaylorHasKoszulExchange31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
