import HigherReconstruction.KEColumn

/-! Raw coefficient identifications for the actual two right projectives
`A` and `eA`, where `A = End_R(R × M)` and `e = inl.comp fst`. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Standard
universe u

section
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- The scalar on the original free summand, evaluated before taking H⁰. -/
def originalBCLFreeScalarRead81 (z : ((C R M).data k).words.C) : R :=
  (z.val ((1 : R), 0)).1

theorem originalBCLFreeScalarFormula81 (z : ((C R M).data k).words.C) :
    z.val = originalBCLFreeScalarRead81 z • (C R M).e := by
  let c := C R M
  have right : z.val.comp c.e = z.val := z.property.1
  have left : c.e.comp z.val = z.val := z.property.2
  have frame : z.val (c.j 1) = c.j (originalBCLFreeScalarRead81 z) :=
    (LinearMap.congr_fun left (c.j 1)).symm
  apply LinearMap.ext
  intro x
  change z.val x = originalBCLFreeScalarRead81 z • c.j (c.p x)
  calc
    z.val x = c.p x • z.val (c.j 1) := c.fixed_formula _ _ right x
    _ = c.p x • c.j (originalBCLFreeScalarRead81 z) :=
      congrArg (fun v => c.p x • v) frame
    _ = c.j (c.p x * originalBCLFreeScalarRead81 z) := (c.j.map_smul _ _).symm
    _ = c.j (originalBCLFreeScalarRead81 z * c.p x) := congrArg c.j (mul_comm _ _)
    _ = _ := c.j.map_smul _ _

/-- The unit of this corner is e, not the ambient identity. -/
def originalBCLFreeScalar81 : ((C R M).data k).words.C ≃ₗ[k] R where
  toFun := originalBCLFreeScalarRead81
  invFun r := ⟨r • (C R M).e, by
    constructor
    · change (r • (C R M).e) * (C R M).e = r • (C R M).e
      rw [smul_mul_assoc, (C R M).e_idem]
    · change (C R M).e * (r • (C R M).e) = r • (C R M).e
      rw [mul_smul_comm, (C R M).e_idem]⟩
  left_inv z := Subtype.ext (originalBCLFreeScalarFormula81 z).symm
  right_inv r := by change r * 1 = r; exact mul_one _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalBCLFreeCutRead81 (a : Module.End R (R × M)) :
    originalBCLFreeScalarRead81 (((C R M).data k).words.cutC a) = (a (1, 0)).1 := rfl

theorem originalBCLFreeComposition81 (z w : ((C R M).data k).words.C) :
    ((z.val * w.val) ((1 : R), 0)).1 =
      originalBCLFreeScalarRead81 z * originalBCLFreeScalarRead81 w := by
  let c := C R M
  have he : z.val.comp c.e = z.val := z.property.1
  calc
    ((z.val * w.val) ((1 : R), 0)).1 =
        c.p (c.p (w.val (c.j 1)) • z.val (c.j 1)) :=
      congrArg c.p (c.fixed_formula _ _ he (w.val (c.j 1)))
    _ = _ := mul_comm _ _

/-- An actual raw free row eA, with inverse ell ↦ inl ∘ ell. -/
def originalBCLFreeRow81 :
    ((C R M).data k).words.R ≃ₗ[k] ((R × M) →ₗ[R] R) where
  toFun y := (C R M).p.comp y.val
  invFun ell := ⟨(C R M).j.comp ell, by
    apply LinearMap.ext
    intro x
    change (C R M).j ((C R M).p ((C R M).j (ell x))) = (C R M).j (ell x)
    rw [(C R M).split]⟩
  left_inv y := Subtype.ext (show (C R M).e * y.val = y.val from y.property)
  right_inv ell := LinearMap.ext (fun x => (C R M).split (ell x))
  map_add' _ _ := LinearMap.ext (fun _ => rfl)
  map_smul' _ _ := LinearMap.ext (fun _ => rfl)

/-- This is the very RL used in the degree -2 word boundary, not multiplication in H⁰. -/
theorem originalBCLRowTimesColumn81
    (y : ((C R M).data k).words.R) (x : ((C R M).data k).words.L) :
    originalBCLFreeScalarRead81 (((C R M).data k).words.RL y x) =
      (originalBCLFreeRow81 y) (x.val ((C R M).j 1)) := rfl

end

/-- The raw left A-action on the original column Ae, with its specified evaluation.
No finite presentation, quotient model, homotopy or choice of a label enters. -/
theorem originalBCLRegularColumnIntertwines81 {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] (a : Module.End R (R × M))
    (z : HigherReconstruction.PeifferBar.Adjoined.FreeComponent.Column R M) :
    (C R M).evalRegular (ExactImage.regularAction a z) = a ((C R M).evalRegular z) :=
  congrArg (fun b : Module.End R (R × M) => b ((C R M).j 1))
    (ExactImage.regularAction_unop a z)

#print axioms originalBCLFreeScalar81
#print axioms originalBCLFreeComposition81
#print axioms originalBCLFreeRow81
#print axioms originalBCLRowTimesColumn81
#print axioms originalBCLRegularColumnIntertwines81
end HigherReconstruction.FiniteQuotient.Standard
