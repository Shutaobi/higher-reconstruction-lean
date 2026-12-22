import HigherReconstruction.HHCellCohom

/-!
# Left R-module structure on dg-module cohomology

Lifts of scalars differ by boundaries; degree-zero multiplication by
them is independent of the lift. This construction is used for the
Noetherian subquotient argument after each attachment.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite
variable (V : Target (oppositeSide P) X)

theorem left_add (i : ℤ) (a b : P.weight 0) (x : H V i) :
    leftH V i (a+b) x = leftH V i a x + leftH V i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [left_apply,left_apply,left_apply,← map_add]
  apply congrArg (cls V i)
  apply Subtype.ext
  change left V (a+b) z.val = left V a z.val + left V b z.val
  rw [left,Submodule.coe_add,map_add,map_add,LinearMap.add_apply]
  rfl

theorem left_sub (i : ℤ) (a b : P.weight 0) (x : H V i) :
    leftH V i (a-b) x = leftH V i a x - leftH V i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [left_apply,left_apply,left_apply,← map_sub]
  apply congrArg (cls V i)
  apply Subtype.ext
  change left V (a-b) z.val = left V a z.val - left V b z.val
  rw [left,Submodule.coe_sub,map_sub,map_sub,LinearMap.sub_apply]
  rfl

theorem left_mul (i : ℤ) (a b : P.weight 0) (x : H V i) :
    leftH V i ⟨a.val*b.val,HHSemi.mul_weight_zero P a.property b.property⟩ x =
      leftH V i a (leftH V i b x) := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [left_apply,left_apply,left_apply]
  apply congrArg (cls V i)
  apply Subtype.ext
  change V.action.act (toOpposite P (a.val*b.val)) z.val = _
  rw [op_mul0 P a.property b.property,V.action.mul]
  rfl

theorem left_one (i : ℤ) (x : H V i) : leftH V i ⟨1,P.one_weight⟩ x = x := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [left_apply]
  apply congrArg (cls V i)
  apply Subtype.ext
  change V.action.act (toOpposite P 1) z.val = z.val
  rw [toOpposite_one,V.action.one]

theorem left_zero (i : ℤ) (x : H V i) : leftH V i 0 x = 0 :=
  left_exact V i 0 (P.weight (-1)).zero_mem (map_zero P.dQ) x

variable (q : HHSemi.Presents P)

include q in
theorem left_congr (i : ℤ) {a b : P.weight 0} (h : P.π a.val = P.π b.val) (x : H V i) :
    leftH V i a x = leftH V i b x := by
  apply sub_eq_zero.mp
  rw [← left_sub]
  obtain ⟨y,hy,e⟩ := q.ker (a-b) (by rw [Submodule.coe_sub,map_sub,h,sub_self])
  exact left_exact V i (a-b) hy e x

abbrev CH (_q : HHSemi.Presents P) (i : ℤ) := H V i

instance leftModule (i : ℤ) : Module R (CH V q i) where
  smul r x := leftH V i (q.rep r) x
  one_smul x := (left_congr V q i (a:=q.rep 1) (b:=⟨1,P.one_weight⟩)
    ((q.π_rep _).trans (map_one P.π).symm) x).trans (left_one V i x)
  mul_smul r s x := by
    let a : P.weight 0 := ⟨(q.rep r).val*(q.rep s).val,
      HHSemi.mul_weight_zero P (q.rep r).property (q.rep s).property⟩
    have h : P.π (q.rep (r*s)).val = P.π a.val := by
      change _ = P.π ((q.rep r).val*(q.rep s).val)
      rw [q.π_rep,map_mul,q.π_rep,q.π_rep]
    exact (left_congr V q i h x).trans (left_mul V i (q.rep r) (q.rep s) x)
  smul_add r x y := map_add (leftH V i (q.rep r)) x y
  smul_zero r := map_zero (leftH V i (q.rep r))
  add_smul r s x := by
    have h : P.π (q.rep (r+s)).val = P.π (q.rep r + q.rep s).val := by
      rw [q.π_rep,Submodule.coe_add,map_add,q.π_rep,q.π_rep]
    exact (left_congr V q i h x).trans (left_add V i (q.rep r) (q.rep s) x)
  zero_smul x := (left_congr V q i (a:=q.rep 0) (b:=0)
    ((q.π_rep _).trans (map_zero P.π).symm) x).trans (left_zero V i x)

theorem action (i : ℤ) (a : P.weight 0) (z : Z V i) :
    letI := leftModule V q i
    P.π a.val • (cls V i z) = cls V i (leftZ V i a z) :=
  (left_congr V q i (a:=q.rep _) (b:=a) (q.π_rep _) _).trans (left_apply V i a z)

instance tower (i : ℤ) : IsScalarTower k R (CH V q i) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  let u : P.weight 0 := ⟨c • (1:Q), (P.weight 0).smul_mem _ P.one_weight⟩
  have h : P.π u.val = algebraMap k R c := by
    change P.π (c • (1:Q)) = _
    rw [map_smul, map_one, Algebra.smul_def, mul_one]
  rw [← h, action V q, ← map_smul]
  apply congrArg (cls V i)
  apply Subtype.ext
  change V.action.act (toOpposite P (c • (1:Q))) z.val = _
  rw [map_smul,toOpposite_one,map_smul,LinearMap.smul_apply,V.action.one]
  rfl

end
end HigherReconstruction.HHCells
