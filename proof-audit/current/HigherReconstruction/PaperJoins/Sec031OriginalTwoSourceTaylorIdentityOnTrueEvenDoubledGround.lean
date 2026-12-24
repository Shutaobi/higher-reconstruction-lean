import HigherReconstruction.PaperJoins.Sec031GenuineOddQTwoVanishesEntirelyOnEveryEvenWord
import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.HHAngularCFInvariant

/-! Source arity TWO, not the already accepted singleton Q₂.
All four ordered two-source face readings (including the empty blocks)
and the genuine source pair use the same signed physical Taylor rows.
The conclusion is deliberately on the FULL doubled-even ground word;
it does NOT assert the odd mixed-word polynomial continuation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open Ordinary
open scoped Classical BigOperators

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

/-- Exact suspended odd row, not an auxiliary back/avg. Empty source
is the actual odd Clifford product by the original empty-source proof. -/
private abbrev signedOdd2 (X : List (Weight.Key I)) : Arrays P :=
  Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X)

/-- The even native TaylorAt is exactly the named move of the same
ordinary physical even component. -/
private theorem even_move_is_TaylorAt2 (X : List (Weight.Key I)) :
    Unsuspend.move (Unsuspend.susp P) (Unsuspend.component A o P X) =
      TaylorAt A o P X := by
  have h := congrFun (Unsuspend.undo_taylor A o P) X
  change Unsuspend.move (Unsuspend.susp P) (TaylorAt A o P X) =
    Unsuspend.component A o P X at h
  rw [← h]
  exact Unsuspend.shunt_twice (Unsuspend.susp P) (TaylorAt A o P X)

private theorem physical_row_rel2 (X : List (Weight.Key I)) :
    rel twice zeroQ 0 (TaylorAt A o P X) (signedOdd2 A o P X) := by
  rw [← even_move_is_TaylorAt2 A o P X]
  exact native_signed_CF_actual_even_embedding31 A o P X

/-- Read the actual shifted Gerstenhaber pair on the very same two rows. -/
def physicalOddOutside2 (a b : List (Weight.Key I)) : Arrays P :=
  Weight.χ k (Grid.index a-1) • Taylor.bracket (wt true P.g)
    (Grid.index a) (Grid.index b) (signedOdd2 A o P a) (signedOdd2 A o P b)

private theorem physical_outside_rel2 (a b : List (Weight.Key I)) :
    rel twice zeroQ 0 (Grid.outside (TaylorAt A o P) a b)
      (physicalOddOutside2 A o P a b) := by
  change rel twice zeroQ 0
    (Weight.χ k (Grid.index a-1) • Taylor.bracket (Unsuspend.susp P)
      (Grid.index a) (Grid.index b) (TaylorAt A o P a) (TaylorAt A o P b))
    (Weight.χ k (Grid.index a-1) • Taylor.bracket (wt true P.g)
      (Grid.index a) (Grid.index b) (signedOdd2 A o P a) (signedOdd2 A o P b))
  exact ((physical_row_rel2 A o P a).brackets (physical_row_rel2 A o P b)
    (actual_twice_susp31 P) (Grid.index a) (Grid.index b)).smul _

/- Finite sum functoriality, for this one genuine embedding and complete
output, not just the first decoded component. -/
omit [CharZero k] in
private theorem finite_rel_sum2 {J : Type} (S : Finset J)
    (f F : J → Arrays P) (h : ∀ i ∈ S, rel twice zeroQ 0 (f i) (F i)) :
    rel twice zeroQ 0 (∑ i ∈ S, f i) (∑ i ∈ S, F i) := by
  intro w
  rw [Finset.sum_apply, map_sum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi w)

/-- The native original target cut includes its factor 1/2; no
ad hoc doubling in arity two, and U₀/U₂ plus U₁/U₁ both occur. -/
def physicalOddOuterQ2 (X : Fin 2 → Weight.Key I) : Arrays P :=
  (2:k)⁻¹ • Grid.Sym.orderedFaces X (physicalOddOutside2 A o P)

/-- The same original Schouten pair, with the SAME pair support,
coefficient, unshuffle sign and remaining source word. -/
def physicalOddInnerQ2 (X : Fin 2 → Weight.Key I) : Arrays P :=
  ∑ p : Ordered 2, Weight.χ k (Stokes.exponent X p) •
    (∑ t ∈ support₂ o k (X p.val.1) (X p.val.2),
      Weight.entry t (pairQ o k (X p.val.1) (X p.val.2)) •
        signedOdd2 A o P (t::Grid.sublist X (mark p)ᶜ))

private theorem physical_outer_rel2 (X : Fin 2 → Weight.Key I) :
    rel twice zeroQ 0 (outerQ (TaylorAt A o P) X) (physicalOddOuterQ2 A o P X) := by
  rw [outer_shuffle]
  unfold physicalOddOuterQ2
  apply rel.smul
  unfold Grid.Sym.orderedFaces
  apply finite_rel_sum2 P
  intro t ht
  exact (physical_outside_rel2 A o P _ _).smul _

private theorem physical_inner_rel2 (X : Fin 2 → Weight.Key I) :
    rel twice zeroQ 0 (innerQ (TaylorAt A o P) o X) (physicalOddInnerQ2 A o P X) := by
  unfold innerQ physicalOddInnerQ2
  apply finite_rel_sum2 P
  intro p hp
  apply rel.smul
  apply finite_rel_sum2 P
  intro t ht
  exact (physical_row_rel2 A o P _).smul _

/-- Source arity two, all actual target output coefficients, on the original
doubled NONNEGATIVE even words. The original CF polynomial Stokes input
is explicit; the signed bracket and pair support are not re-postulated.
Extending this to half-integer ground exponents of arbitrary parity
requires the nonlinear skeleton/sign/polynomial comparison separately. -/
theorem physicalOddSecondTaylorDefect_all_even_polynomial_words31
    (hCF : Unsuspend.PropositionA5 A o P) (X : Fin 2 → Weight.Key I)
    (hx : ∀ i, 0 ≤ (X i).r) (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    (physicalOddOuterQ2 A o P X) (w.map twice) =
      (physicalOddInnerQ2 A o P X) (w.map twice) := by
  have hpol : PolarizedIdentity o (TaylorAt A o P) := by
    apply (Unsuspend.seven_iff (Unsuspend.bilateral (k:=k) o)
      (Unsuspend.taylor_typed A o P)).mp
    rw [Unsuspend.undo_taylor]
    exact hCF
  have he := hpol (by decide : 0 < 2) X hx w hw
  have hr := ((physical_outer_rel2 A o P X).sub (physical_inner_rel2 A o P X)) w
  rw [Pi.sub_apply,Pi.sub_apply,he,sub_self,map_zero,deg_zero,zero_add,
    show koszulSign k (0:ℤ) = 1 from rfl,one_smul] at hr
  exact sub_eq_zero.mp hr.symm

#print axioms physical_outside_rel2
#print axioms physical_outer_rel2
#print axioms physical_inner_rel2
#print axioms physicalOddSecondTaylorDefect_all_even_polynomial_words31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
