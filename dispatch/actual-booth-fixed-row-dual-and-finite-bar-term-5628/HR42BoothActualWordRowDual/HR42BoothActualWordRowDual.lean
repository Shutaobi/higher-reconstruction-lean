import HigherReconstruction.NBScalar
import HigherReconstruction.PeifferCornerEval

/-! Booth 6.4.6: the actual left-supported row and right-supported
column in the manuscript's ordinary h-word source, including which
coefficient of their product is the scalar pairing. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCTensor.Words
universe u
variable {R G : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    (k : Type u) [Field k] [Algebra k R] [Module k G] [IsScalarTower k R G]
    (E : Corner R G)

def boothWordColumnEquiv : N R (E.data k) ≃ₗ[R] G where
  toFun x := x.val (E.j 1)
  invFun v := ⟨E.p.smulRight v, by
    apply LinearMap.ext
    intro z
    change E.p (E.j (E.p z)) • v = E.p z • v
    rw [E.split]⟩
  left_inv x := Subtype.ext (LinearMap.ext (fun z =>
    (E.fixed_formula G x.val x.property z).symm))
  right_inv v := by
    change E.p (E.j 1) • v = v
    rw [E.split, one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def boothWordRowEquivG : M R (E.data k) ≃ₗ[R] (G →ₗ[R] R) where
  toFun y := E.p.comp y.val
  invFun l := ⟨E.j.comp l, by
    apply LinearMap.ext
    intro z
    change E.j (E.p (E.j (l z))) = E.j (l z)
    rw [E.split]⟩
  left_inv y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change E.j (E.p (y.val z)) = y.val z
    exact LinearMap.congr_fun y.property z
  right_inv l := LinearMap.ext (fun z => E.split (l z))
  map_add' x y := LinearMap.ext (fun z => map_add E.p (x.val z) (y.val z))
  map_smul' a y := LinearMap.ext (fun z => map_smul E.p a (y.val z))

def boothWordRowDual :
    M R (E.data k) ≃ₗ[R] (N R (E.data k) →ₗ[R] R) :=
  (boothWordRowEquivG k E).trans
    (LinearEquiv.arrowCongr (boothWordColumnEquiv k E).symm (LinearEquiv.refl R R))

theorem boothWordRowDual_apply (y : M R (E.data k)) (x : N R (E.data k)) :
    boothWordRowDual k E y x = E.p (y.val (x.val (E.j 1))) := rfl

def boothWordRowColProduct (y : M R (E.data k)) (x : N R (E.data k)) :
    C R (E.data k) :=
  ⟨y.val * x.val,
    (mul_assoc y.val x.val (E.data k).e).trans
      (congrArg (fun z => y.val * z) (fixesL R (E.data k) x)),
    (mul_assoc (E.data k).e y.val x.val).symm.trans
      (congrArg (fun z => z * x.val) (fixesR R (E.data k) y))⟩

private theorem boothWordScalar_unit (a : R) :
    E.p ((scalar R (E.data k) a).val (E.j 1)) = a := by
  rw [scalar_val]
  change E.p (a • E.j (E.p (E.j 1))) = a
  simp only [E.split, map_smul, smul_eq_mul, mul_one]

theorem boothWordCoefficient_read (a : C R (E.data k)) :
    coefficient R (E.data k) (scalar_bijective k E) a = E.p (a.val (E.j 1)) := by
  let ev : C R (E.data k) → R := fun z => E.p (z.val (E.j 1))
  exact (boothWordScalar_unit k E (coefficient R (E.data k) (scalar_bijective k E) a)).symm.trans
    (congrArg ev (scalar_coefficient R (E.data k) (scalar_bijective k E) a))

theorem boothWordRowColCoefficient (y : M R (E.data k)) (x : N R (E.data k)) :
    coefficient R (E.data k) (scalar_bijective k E) (boothWordRowColProduct k E y x) =
      boothWordRowDual k E y x := by
  rw [boothWordCoefficient_read, boothWordRowDual_apply]
  rfl

#print axioms boothWordRowDual
#print axioms boothWordRowDual_apply
#print axioms boothWordRowColCoefficient
end HigherReconstruction.FiniteQuotient.Recognition
end
