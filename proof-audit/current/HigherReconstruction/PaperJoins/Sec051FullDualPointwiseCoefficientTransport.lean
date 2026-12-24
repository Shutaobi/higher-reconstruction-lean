import HigherReconstruction.PaperJoins.Sec051GenericActualDualSidesOfCheckedPoints

/- Assemble all coefficient consequences at a generic actual full-dual
carrier. All extensionality is discharged on the abstract X; the later
original geometric specialization is a single inferred application. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u

section AbstractDual
variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B]

-- Actual point order b(ya), on the unreduced coefficient, for every class.
theorem dualCechLeftRightSandwich51 (t : R) (a b : B)
    (w : originalCechOmega51 k R B t) :
    cechDualAct51 k R B t (LinearMap.mulLeft R b)
      (cechDualAct51 k R B t (LinearMap.mulRight R a) w) =
    cechDualAct51 k R B t ((LinearMap.mulLeft R b).comp
      (LinearMap.mulRight R a)) w := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,y,rfl⟩ := Loc.rep t B z
  change w (Loc.onH t B (LinearMap.mulRight R a)
    (Loc.onH t B (LinearMap.mulLeft R b) (Loc.layer t B n y))) =
    w (Loc.onH t B ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) (Loc.layer t B n y))
  simp only [Loc.onH_layer]
  change w (Loc.layer t B n ((b*y)*a)) = w (Loc.layer t B n (b*(y*a)))
  rw [mul_assoc]
end AbstractDual

section Record
variable {k Λ D X : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [AddCommGroup X] [Module k X]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (act : W.words.fragment.H0 → W.words.fragment.H0 → Module.End k (X →ₗ[k] k))
    (Support : Prop)
    (Mark : (COS.H (full W) (-1) ≃ₗ[k] (X →ₗ[k] k)) → Prop)

-- The pointwise formulation is equivalent to linear-map equality, not a
-- weakening: an arbitrary z:X is quantified in every dual identity.
structure ActualFullDualPointCoefficient51 where
  support : Support
  geometric : Represents W P
  coefficient : Omega k P.R ≃ₗ[k] (X →ₗ[k] k)
  odd : COS.H (full W) (-1) ≃ₗ[k] (X →ₗ[k] k)
  read : ∀ (x : COS.H (full W) (-1)) (z : X), odd x z = coefficient (geometric.e x) z
  marked : Mark odd
  left : ∀ (a : W.words.fragment.H0) (x : COS.H (full W) (-1)) (z : X),
    odd (multiply ((fullH0 W).symm a) x rfl) z = act a 1 (odd x) z
  right : ∀ (x : COS.H (full W) (-1)) (b : W.words.fragment.H0) (z : X),
    odd (multiply x ((fullH0 W).symm b) rfl) z = act 1 b (odd x) z
  mixed : ∀ (a b : W.words.fragment.H0) (x : COS.H (full W) (-1)) (z : X),
    odd (multiply (multiply ((fullH0 W).symm a) x rfl) ((fullH0 W).symm b) rfl) z =
      act a b (odd x) z
  reduced : D ≃ₐ[k] P.R
  finite_case : Module.Finite k W.words.fragment.H0 →
    Subsingleton D ∧ Subsingleton (COS.H (full W) (-1)) ∧ Subsingleton (X →ₗ[k] k)
  endRing : bothEnd51 k (fun a => act a 1) (fun b => act 1 b) ≃ₐ[k] Subalgebra.center k D
  normalization : ∀ (e : COS.H (full W) (-1) ≃ₗ[k] (X →ₗ[k] k)),
    (∀ (a : W.words.fragment.H0) (x : COS.H (full W) (-1)) (z : X),
      e (multiply ((fullH0 W).symm a) x rfl) z = act a 1 (e x) z) →
    (∀ (x : COS.H (full W) (-1)) (b : W.words.fragment.H0) (z : X),
      e (multiply x ((fullH0 W).symm b) rfl) z = act 1 b (e x) z) →
    ∃! c : (Subring.center D)ˣ, ∀ x : COS.H (full W) (-1),
      e x = coefficient ((Subring.centerCongr reduced.toRingEquiv
        (c : Subring.center D)) • geometric.e x)
end Record

section Assemble
variable {k R B C Λ D X : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring C] [Algebra R C] [Algebra k C]
    [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D] [AddCommGroup X] [Module k X]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (β : B ≃ₐ[k] W.words.fragment.H0) (δ : C ≃ₐ[k] W.words.fragment.H0) (t : R)
    (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) (Λ:=Λ) W P β t D)
    (J0 : originalCechOmega51 k R B t ≃ₗ[k] originalCechOmega51 k R C t)
    (J1 : originalCechOmega51 k R C t ≃ₗ[k] (X →ₗ[k] k))
    (act : W.words.fragment.H0 → W.words.fragment.H0 → Module.End k (X →ₗ[k] k))

-- The two actual read steps, on the SAME source and target coefficient.
-- No concrete dual-map ext or whole action theorem is needed at specialization.
set_option maxRecDepth 6500 in
def assembleFullDualPointCoefficient51
    (h0 : ∀ (a b : W.words.fragment.H0) (w : originalCechOmega51 k R B t),
      J0 (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) w) =
      cechDualAct51 k R C t ((LinearMap.mulLeft R (δ.symm b)).comp
        (LinearMap.mulRight R (δ.symm a))) (J0 w))
    (h1 : ∀ (a b : W.words.fragment.H0) (w : originalCechOmega51 k R C t) (z : X),
      J1 (cechDualAct51 k R C t ((LinearMap.mulLeft R (δ.symm b)).comp
        (LinearMap.mulRight R (δ.symm a))) w) z = act a b (J1 w) z)
    (Support : Prop) (support : Support)
    (Mark : (COS.H (full W) (-1) ≃ₗ[k] (X →ₗ[k] k)) → Prop)
    (marked : Mark (((s.geometric.e.trans s.coefficient).trans J0).trans J1)) :
    ActualFullDualPointCoefficient51 (D:=D) W P act Support Mark := by
  let J := J0.trans J1
  let h := cechToActualDualSidesTrans51 t β δ J0 J1 (fun a => act a 1) (fun b => act 1 b)
    (cechRecordSidesOfSandwich51 t β δ J0 h0)
    (cechToActualDualSidesOfSandwichEval51 t δ J1 act h1)
  let d := (((s.geometric.e.trans s.coefficient).trans J0).trans J1)
  have sides := actualCoefficientOddSidesAfterRead51 W P β t s J (fun a => act a 1) (fun b => act 1 b) h
  refine {
    support := support, geometric := s.geometric, coefficient := s.coefficient.trans J
    odd := d, read := fun _ _ => rfl, marked := marked
    left := fun a x z => congrArg (fun w : X →ₗ[k] k => w z) (sides.1 a x)
    right := fun x b z => congrArg (fun w : X →ₗ[k] k => w z) (sides.2 x b)
    mixed := ?_
    reduced := s.reduced
    finite_case := actualCoefficientFiniteAfterRead51 W P β t s J
    endRing := actualCoefficientEndAfterRead51 W P β t s J (fun a => act a 1) (fun b => act 1 b) h
    normalization := ?_ }
  · intro a b x z
    let v := multiply ((fullH0 W).symm a) x rfl
    let vb := multiply v ((fullH0 W).symm b) rfl
    let w := s.coefficient (s.geometric.e x)
    have hw : s.coefficient (s.geometric.e vb) =
      cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) w := by
      calc
        _ = cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm b))
              (s.coefficient (s.geometric.e v)) := s.right v b
        _ = cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm b))
              (cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) w) :=
          congrArg (cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm b))) (s.left a x)
        _ = _ := dualCechLeftRightSandwich51 t (β.symm a) (β.symm b) w
    change J1 (J0 (s.coefficient (s.geometric.e vb))) z = act a b (J1 (J0 w)) z
    calc
      _ = J1 (J0 (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
            (LinearMap.mulRight R (β.symm a))) w)) z :=
        congrArg (fun q : originalCechOmega51 k R B t => J1 (J0 q) z) hw
      _ = J1 (cechDualAct51 k R C t ((LinearMap.mulLeft R (δ.symm b)).comp
            (LinearMap.mulRight R (δ.symm a))) (J0 w)) z :=
        congrArg (fun q : originalCechOmega51 k R C t => J1 q z) (h0 a b w)
      _ = _ := h1 a b (J0 w) z
  · intro e hl hr
    exact actualCoefficientNormalizationAfterRead51 W P β t s J
      (fun a => act a 1) (fun b => act 1 b) h e
      (fun a x => LinearMap.ext (hl a x)) (fun x b => LinearMap.ext (hr x b))

#print axioms dualCechLeftRightSandwich51
#print axioms assembleFullDualPointCoefficient51
end Assemble
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
