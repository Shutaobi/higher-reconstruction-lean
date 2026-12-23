import HigherReconstruction.PaperJoins.Sec051ActualStableMarkToLiteralH0CechAndDual
import HigherReconstruction.PaperJoins.Sec051OriginalStableMarkLiteralH0CentreSupport
import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientStatement

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M] {P : Pack k ((Standard.C R M).A k)} {t : R}
    (s : OriginalMCMCoefficientStatement51 k R M P t)

/-- Same normalization on the literal un-reduced ordinary quotient, now on
the numerator as well as in the H0 actions. -/
def originalOddIntoLiteralH0Dual51 :
    COS.H (full ((Standard.C R M).data k)) (-1) ≃ₗ[k]
      originalCechOmega51 k R ((Standard.C R M).A k) t :=
  (s.geometric.e.trans s.coefficient).trans (originalStableToH0Dual51 (R:=R) (M:=M) k t)

include s in
omit [IsNoetherianRing R] [Module.Finite R M] in
theorem originalLiteralH0SupportOfOdd51 :
    (centrePrincipal51 R ((Standard.C R M).A k) t).radical = centreJac51 R ((Standard.C R M).A k) :=
  originalStableToH0Support51 (R:=R) (M:=M) k t s.support

private theorem atTwoSurjectiveMarks51 {U X V Y C : Type u}
    (a : U → X) (b : V → Y) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (L D : X → Y → C) (h : ∀ u v, L (a u) (b v) = D (a u) (b v)) (x : X) (y : Y) :
    L x y = D x y := by
  obtain ⟨u, hu⟩ := ha x
  obtain ⟨v, hv⟩ := hb y
  exact ((congrArg₂ L hu hv).symm.trans (h u v)).trans (congrArg₂ D hu hv)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 750000 in
omit [IsNoetherianRing R] [Module.Finite R M] in
private theorem literalH0Dual_markOnRepresentatives51 (n : ℕ) :
    ∀ z (v : Stable R M),
      originalOddIntoLiteralH0Dual51 s ((fullHminus ((Standard.C R M).data k)).toLinearMap z)
        (Loc.layer t ((Standard.C R M).A k) n ((Standard.actual (T:=R) (M:=M) k) v)) =
      Omega.unwrap (s.geometric.e ((fullHminus ((Standard.C R M).data k)).toLinearMap z))
        (Parameter.slot (k:=k) n (P.chart.q ((Standard.actual (T:=R) (M:=M) k) v))) := by
  intro z v
  let W := (Standard.C R M).data k
  let β : Stable R M ≃ₐ[k] (Standard.C R M).A k := Standard.actual k
  let E : originalCechOmega51 k R (Stable R M) t :=
    s.coefficient (s.geometric.e ((fullHminus W).toLinearMap z))
  calc
    _ = E (Loc.layer t (Stable R M) n (β.symm (β v))) :=
      originalStableToH0Dual_layer51 (R:=R) (M:=M) k t E n (β v)
    _ = E (Loc.layer t (Stable R M) n v) :=
      congrArg (fun w : Stable R M => E (Loc.layer t (Stable R M) n w)) (β.symm_apply_apply v)
    _ = _ := s.fraction z n v

set_option maxRecDepth 6500 in
set_option maxHeartbeats 750000 in
omit [IsNoetherianRing R] [Module.Finite R M] in
theorem originalLiteralH0Dual_mark51 (x : COS.H (full ((Standard.C R M).data k)) (-1))
    (n : ℕ) (y : (Standard.C R M).A k) :
    originalOddIntoLiteralH0Dual51 s x (Loc.layer t ((Standard.C R M).A k) n y) =
      Omega.unwrap (s.geometric.e x) (Parameter.slot (k:=k) n (P.chart.q y)) := by
  let W := (Standard.C R M).data k
  let β : Stable R M ≃ₐ[k] (Standard.C R M).A k := Standard.actual k
  let L : COS.H (full W) (-1) → (Standard.C R M).A k → k :=
    fun z v => originalOddIntoLiteralH0Dual51 s z (Loc.layer t ((Standard.C R M).A k) n v)
  let D : COS.H (full W) (-1) → (Standard.C R M).A k → k :=
    fun z v => Omega.unwrap (s.geometric.e z) (Parameter.slot (k:=k) n (P.chart.q v))
  exact atTwoSurjectiveMarks51 (fullHminus W).toLinearMap β
    (fullHminus W).surjective β.surjective L D (literalH0Dual_markOnRepresentatives51 s n) x y

set_option maxRecDepth 6500 in
set_option maxHeartbeats 750000 in
omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Both actual H0 multiplications tested on every fraction; finite
combinations or injectivity of the localization map are not required. -/
theorem originalLiteralH0Dual_products51 (a b y : (Standard.C R M).A k)
    (x : COS.H (full ((Standard.C R M).data k)) (-1)) (n : ℕ) :
    originalOddIntoLiteralH0Dual51 s
      (multiply (multiply ((fullH0 ((Standard.C R M).data k)).symm a) x rfl)
        ((fullH0 ((Standard.C R M).data k)).symm b) rfl)
      (Loc.layer t ((Standard.C R M).A k) n y) =
    originalOddIntoLiteralH0Dual51 s x (Loc.layer t ((Standard.C R M).A k) n (b * (y * a))) := by
  let W := (Standard.C R M).data k
  let A : Stable R M ≃ₐ[k] (Standard.C R M).A k := Standard.actual k
  let E : COS.H (full W) (-1) ≃ₗ[k] originalCechOmega51 k R (Stable R M) t :=
    s.geometric.e.trans s.coefficient
  let v : COS.H (full W) (-1) := multiply ((fullH0 W).symm a) x rfl
  let vb : COS.H (full W) (-1) := multiply v ((fullH0 W).symm b) rfl
  have evalβ (z : COS.H (full W) (-1)) (w : (Standard.C R M).A k) :
      originalOddIntoLiteralH0Dual51 s z (Loc.layer t ((Standard.C R M).A k) n w) =
      E z (Loc.layer t (Stable R M) n (A.symm w)) :=
    originalStableToH0Dual_layer51 (R:=R) (M:=M) k t (E z) n w
  have hright : E vb = originalDualRight51 k R M t b (E v) := s.right v b
  have hleft : E v = originalDualLeft51 k R M t a (E x) := s.left a x
  have hr := congrArg (fun w : originalCechOmega51 k R (Stable R M) t =>
    w (Loc.layer t (Stable R M) n (A.symm y))) hright
  have hl := congrArg (fun w : originalCechOmega51 k R (Stable R M) t =>
    w (Loc.layer t (Stable R M) n (A.symm b * A.symm y))) hleft
  calc
    _ = E vb (Loc.layer t (Stable R M) n (A.symm y)) := evalβ vb y
    _ = E v (Loc.onH t (Stable R M) (LinearMap.mulLeft R (A.symm b))
        (Loc.layer t (Stable R M) n (A.symm y))) := hr
    _ = E v (Loc.layer t (Stable R M) n (A.symm b * A.symm y)) :=
      congrArg (E v) (Loc.onH_layer t (Stable R M) (LinearMap.mulLeft R (A.symm b)) n (A.symm y))
    _ = E x (Loc.onH t (Stable R M) (LinearMap.mulRight R (A.symm a))
        (Loc.layer t (Stable R M) n (A.symm b * A.symm y))) := hl
    _ = E x (Loc.layer t (Stable R M) n ((A.symm b * A.symm y) * A.symm a)) :=
      congrArg (E x) (Loc.onH_layer t (Stable R M) (LinearMap.mulRight R (A.symm a)) n
        (A.symm b * A.symm y))
    _ = E x (Loc.layer t (Stable R M) n (A.symm (b * (y * a)))) := by
      simp only [map_mul,mul_assoc]
    _ = _ := (evalβ x (b * (y * a))).symm

#print axioms originalLiteralH0SupportOfOdd51
#print axioms originalLiteralH0Dual_mark51
#print axioms originalLiteralH0Dual_products51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end