import HigherReconstruction.PaperJoins.Sec081D5LiteralFreeCorner
import Mathlib.Tactic.Abel

set_option autoImplicit false

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
universe u

private theorem cartanWordReduction22
    {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) :
    let b : Weyl.Vec (Cartan K) := MvPolynomial.X
    let a := -(b 0 + b 1)
    let l := b 0 - b 1
    let v := b 1 - b 2
    let f := b 2 - b 3
    let s := a + v
    let t := l + v + s + f
    let k := s*s + f*s
    let L := T.X .v₁ * T.X .u₁
    let Dp := (T.X .u₂ * (T.X .plus * T.X .qplus)) * T.X .v₂
    let H := (T.U*L)*T.Z
    let J := (T.U*Dp)*T.Z
    let C := T.X .u₂ * T.X .v₂
    let D := (T.X .u₂ * (T.X .plus*T.X .qplus - T.X .minus*T.X .qminus)) * T.X .v₂
    let Y := H + (s*a) • T.E none
    freeNumerator22 T .y = Y ∧
    freeNumerator22 T .z = J+J-(t+a) • H-(k*a) • T.E none ∧
    L*L=l • L ∧ T.U*C=T.U*L+s • T.U ∧
    ∀ W : Γ, (W*D)*T.Z = (W*Dp)*T.Z+(W*Dp)*T.Z-
      t • ((W*L)*T.Z)-(W*T.Z)*H-k • (W*T.Z) := by
  let b : Weyl.Vec (Cartan K) := MvPolynomial.X
  let a := -(b 0 + b 1)
  let l := b 0 - b 1
  let v := b 1 - b 2
  let f := b 2 - b 3
  let s := a + v
  let t := l + v + s + f
  let k := s*s + f*s
  let e := T.E none
  let eb := T.E (some (1 : Moment.V))
  let ef := T.E (some (2 : Moment.V))
  let x := T.X .u₂
  let y := T.X .v₂
  let P := T.X .plus * T.X .qplus
  let N := T.X .minus * T.X .qminus
  let L := T.X .v₁ * T.X .u₁
  let C := x*y
  let Dp := (x*P)*y
  let D := (x*(P-N))*y
  let H := (T.U*L)*T.Z
  let J := (T.U*Dp)*T.Z
  let Y := H + (s*a) • e
  change (T.U*C)*T.Z=Y ∧ (T.U*D)*T.Z=J+J-(t+a) • H-(k*a) • e ∧
    L*L=l • L ∧ T.U*C=T.U*L+s • T.U ∧
    ∀ W : Γ, (W*D)*T.Z=(W*Dp)*T.Z+(W*Dp)*T.Z-
      t • ((W*L)*T.Z)-(W*T.Z)*H-k • (W*T.Z)
  have eqC : C = v • eb + T.Z*T.U + L :=
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp T.second)
  have extra : T.U*T.Z = a • e := T.extra
  have leftU : T.U*(T.Z*T.U)=a • T.U := calc
    _ = (T.U*T.Z)*T.U := (mul_assoc _ _ _).symm
    _ = (a • e)*T.U := congrArg (fun w : Γ => w*T.U) extra
    _ = a • (e*T.U) := Algebra.smul_mul_assoc _ _ _
    _ = _ := congrArg (fun w : Γ => a • w) T.sourceU
  have rightZ : (T.Z*T.U)*T.Z=a • T.Z := calc
    _ = T.Z*(T.U*T.Z) := mul_assoc _ _ _
    _ = T.Z*(a • e) := congrArg (fun w : Γ => T.Z*w) extra
    _ = a • (T.Z*e) := Algebra.mul_smul_comm _ _ _
    _ = _ := congrArg (fun w : Γ => a • w) T.targetZ
  have uc : T.U*C=T.U*L+s • T.U := calc
    _ = T.U*(v • eb + T.Z*T.U + L) := congrArg (fun w : Γ => T.U*w) eqC
    _ = v • T.U+a • T.U+T.U*L := by
      rw [mul_add, mul_add, Algebra.mul_smul_comm, T.targetU, leftU]
    _ = T.U*L+(a+v) • T.U := by rw [add_smul a v T.U]; abel
  have cz : C*T.Z=L*T.Z+s • T.Z := calc
    _ = (v • eb + T.Z*T.U + L)*T.Z := congrArg (fun w : Γ => w*T.Z) eqC
    _ = v • T.Z+a • T.Z+L*T.Z := by
      rw [add_mul, add_mul, Algebra.smul_mul_assoc, T.sourceZ, rightZ]
    _ = L*T.Z+(a+v) • T.Z := by rw [add_smul a v T.Z]; abel
  have ll : L*L=l • L := calc
    _ = (T.X .v₁*(T.X .u₁*T.X .v₁))*T.X .u₁ := by
      simp only [L, mul_assoc]
    _ = (T.X .v₁*(l • T.E (some 0)))*T.X .u₁ :=
      congrArg (fun w : Γ => (T.X .v₁*w)*T.X .u₁) T.first
    _ = (l • (T.X .v₁*T.E (some 0)))*T.X .u₁ :=
      congrArg (fun w : Γ => w*T.X .u₁) (Algebra.mul_smul_comm l _ _)
    _ = (l • T.X .v₁)*T.X .u₁ :=
      congrArg (fun w : Γ => (l • w)*T.X .u₁) (T.target .v₁)
    _ = _ := Algebra.smul_mul_assoc _ _ _
  have el : eb*L=L :=
    (mul_assoc eb (T.X .v₁) (T.X .u₁)).symm.trans
      (congrArg (fun w : Γ => w*T.X .u₁) (T.source .v₁))
  have elz : eb*(L*T.Z)=L*T.Z :=
    (mul_assoc eb L T.Z).symm.trans (congrArg (fun w : Γ => w*T.Z) el)
  have llz : L*(L*T.Z)=l • (L*T.Z) :=
    (mul_assoc L L T.Z).symm.trans
      ((congrArg (fun w : Γ => w*T.Z) ll).trans (Algebra.smul_mul_assoc _ _ _))
  have zulz : (T.Z*T.U)*(L*T.Z)=T.Z*H := by simp only [H, mul_assoc]
  have clz : C*(L*T.Z)=(l+v) • (L*T.Z)+T.Z*H := calc
    _ = (v • eb + T.Z*T.U + L)*(L*T.Z) :=
      congrArg (fun w : Γ => w*(L*T.Z)) eqC
    _ = v • (L*T.Z)+T.Z*H+l • (L*T.Z) := by
      rw [add_mul, add_mul, Algebra.smul_mul_assoc, elz, zulz, llz]
    _ = _ := by rw [add_smul l v (L*T.Z)]; abel
  have pn : P+N=f • ef+y*x := sub_eq_iff_eq_add.mp T.fork
  have diff : P-N=P+P-y*x-f • ef := calc
    _ = P+P-(P+N) := by abel
    _ = P+P-(f • ef+y*x) := congrArg (fun w : Γ => P+P-w) pn
    _ = _ := by abel
  have sandwich : (x*(y*x))*y=C*C := by simp only [C, mul_assoc]
  have scalar : (x*(f • ef))*y=f • C := calc
    _ = (f • (x*ef))*y := congrArg (fun w : Γ => w*y) (Algebra.mul_smul_comm f _ _)
    _ = (f • x)*y := congrArg (fun w : Γ => (f • w)*y) (T.target .u₂)
    _ = _ := Algebra.smul_mul_assoc _ _ _
  have eqD : D=Dp+Dp-C*C-f • C := calc
    _ = (x*(P+P-y*x-f • ef))*y := congrArg (fun w : Γ => (x*w)*y) diff
    _ = (x*P)*y+(x*P)*y-(x*(y*x))*y-(x*(f • ef))*y := by
      simp only [mul_sub, mul_add, sub_mul, add_mul]
    _ = _ := by rw [sandwich, scalar]
  have ccz : (C*C)*T.Z=(l+v) • (L*T.Z)+T.Z*H+s • (L*T.Z+s • T.Z) := calc
    _ = C*(C*T.Z) := mul_assoc _ _ _
    _ = C*(L*T.Z+s • T.Z) := congrArg (fun w : Γ => C*w) cz
    _ = (l+v) • (L*T.Z)+T.Z*H+s • (C*T.Z) := by
      rw [mul_add, clz, Algebra.mul_smul_comm]
    _ = _ := congrArg (fun w : Γ => (l+v) • (L*T.Z)+T.Z*H+s • w) cz
  have dz : D*T.Z=Dp*T.Z+Dp*T.Z-t • (L*T.Z)-T.Z*H-k • T.Z := calc
    _ = (Dp+Dp-C*C-f • C)*T.Z := congrArg (fun w : Γ => w*T.Z) eqD
    _ = Dp*T.Z+Dp*T.Z-((l+v) • (L*T.Z)+T.Z*H+s • (L*T.Z+s • T.Z))-
        f • (L*T.Z+s • T.Z) := by
      rw [sub_mul, sub_mul, add_mul, ccz, Algebra.smul_mul_assoc, cz]
    _ = _ := by
      simp only [t, k, smul_add, add_smul, mul_smul]
      abel
  have row (W : Γ) : (W*D)*T.Z =
      (W*Dp)*T.Z+(W*Dp)*T.Z-t • ((W*L)*T.Z)-(W*T.Z)*H-k • (W*T.Z) := calc
    _ = W*(D*T.Z) := mul_assoc _ _ _
    _ = W*(Dp*T.Z+Dp*T.Z-t • (L*T.Z)-T.Z*H-k • T.Z) :=
      congrArg (fun w : Γ => W*w) dz
    _ = _ := by simp only [mul_sub, mul_add, Algebra.mul_smul_comm, mul_assoc]
  have yread : (T.U*C)*T.Z=Y := calc
    _ = (T.U*L+s • T.U)*T.Z := congrArg (fun w : Γ => w*T.Z) uc
    _ = H+s • (a • e) := by rw [add_mul, Algebra.smul_mul_assoc, extra]
    _ = _ := congrArg (fun w : Γ => H+w) (mul_smul s a e).symm
  have eh : e*H=H := calc
    _ = ((e*T.U)*L)*T.Z := by simp only [H, mul_assoc]
    _ = _ := congrArg (fun w : Γ => (w*L)*T.Z) T.sourceU
  have zread : (T.U*D)*T.Z=J+J-(t+a) • H-(k*a) • e := calc
    _ = J+J-t • H-(T.U*T.Z)*H-k • (T.U*T.Z) := row T.U
    _ = J+J-t • H-a • H-k • (a • e) := by
      rw [extra, Algebra.smul_mul_assoc, eh]
    _ = _ := by rw [add_smul t a H, mul_smul k a e]; abel
  exact ⟨yread, zread, ll, uc, row⟩

/-- The y and z returns in the installed source, over the whole Cartan. -/
theorem originalCartanTriangularYZ22
    {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) :
    let b : Weyl.Vec (Cartan K) := MvPolynomial.X
    let a := -(b 0 + b 1)
    let l := b 0 - b 1
    let v := b 1 - b 2
    let f := b 2 - b 3
    let s := a + v
    let t := l + v + s + f
    let k := s*s + f*s
    let L := T.X .v₁ * T.X .u₁
    let Dp := (T.X .u₂ * (T.X .plus * T.X .qplus)) * T.X .v₂
    let H := (T.U*L)*T.Z
    let J := (T.U*Dp)*T.Z
    let Y := H + (s*a) • T.E none
    freeNumerator22 T .y = Y ∧
    freeNumerator22 T .z = J+J-(t+a) • H-(k*a) • T.E none := by
  have h := cartanWordReduction22 T
  exact ⟨h.1, h.2.1⟩

#print axioms originalCartanTriangularYZ22

/-- The x return has an additional *mixed* coefficient Q = (UL)DplusZ.
No identification with an independently chosen geometric frame is assumed. -/
theorem originalCartanTriangularX22
    {K Γ : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) :
    let b : Weyl.Vec (Cartan K) := MvPolynomial.X
    let a := -(b 0 + b 1)
    let l := b 0 - b 1
    let v := b 1 - b 2
    let f := b 2 - b 3
    let s := a + v
    let t := l + v + s + f
    let k := s*s + f*s
    let L := T.X .v₁ * T.X .u₁
    let Dp := (T.X .u₂ * (T.X .plus * T.X .qplus)) * T.X .v₂
    let H := (T.U*L)*T.Z
    let J := (T.U*Dp)*T.Z
    let Q := ((T.U*L)*Dp)*T.Z
    let Y := H + (s*a) • T.E none
    freeNumerator22 T .x = (Q+s • J)+(Q+s • J) - (t*(l+s)) • H -
      Y*(H+k • T.E none) := by
  let b : Weyl.Vec (Cartan K) := MvPolynomial.X
  let a := -(b 0 + b 1)
  let l := b 0 - b 1
  let v := b 1 - b 2
  let f := b 2 - b 3
  let s := a + v
  let t := l + v + s + f
  let k := s*s + f*s
  let e := T.E none
  let x := T.X .u₂
  let y := T.X .v₂
  let P := T.X .plus * T.X .qplus
  let N := T.X .minus * T.X .qminus
  let L := T.X .v₁ * T.X .u₁
  let C := x*y
  let Dp := (x*P)*y
  let D := (x*(P-N))*y
  let H := (T.U*L)*T.Z
  let J := (T.U*Dp)*T.Z
  let Q := ((T.U*L)*Dp)*T.Z
  let Y := H + (s*a) • e
  change (T.U*(C*D))*T.Z = (Q+s • J)+(Q+s • J)-(t*(l+s)) • H-Y*(H+k • e)
  have h := cartanWordReduction22 T
  have yread : (T.U*C)*T.Z=Y := h.1
  have ll : L*L=l • L := h.2.2.1
  have uc : T.U*C=T.U*L+s • T.U := h.2.2.2.1
  have row (W : Γ) : (W*D)*T.Z =
      (W*Dp)*T.Z+(W*Dp)*T.Z-t • ((W*L)*T.Z)-(W*T.Z)*H-k • (W*T.Z) :=
    h.2.2.2.2 W
  have wj : ((T.U*C)*Dp)*T.Z=Q+s • J := calc
    _ = ((T.U*L+s • T.U)*Dp)*T.Z :=
      congrArg (fun w : Γ => (w*Dp)*T.Z) uc
    _ = ((T.U*L)*Dp)*T.Z+s • ((T.U*Dp)*T.Z) := by
      simp only [add_mul, Algebra.smul_mul_assoc]
  have wh : ((T.U*C)*L)*T.Z=(l+s) • H := calc
    _ = ((T.U*L+s • T.U)*L)*T.Z :=
      congrArg (fun w : Γ => (w*L)*T.Z) uc
    _ = ((T.U*L)*L)*T.Z+s • H := by
      simp only [H, add_mul, Algebra.smul_mul_assoc]
    _ = l • H+s • H := by
      rw [mul_assoc T.U L L, ll, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    _ = _ := (add_smul l s H).symm
  have ye : Y*e=Y := calc
    _ = ((T.U*C)*T.Z)*e := congrArg (fun w : Γ => w*e) yread.symm
    _ = (T.U*C)*(T.Z*e) := mul_assoc _ _ _
    _ = (T.U*C)*T.Z := congrArg (fun w : Γ => (T.U*C)*w) T.targetZ
    _ = Y := yread
  have comb : Y*(H+k • e)=Y*H+k • Y := by
    rw [mul_add, Algebra.mul_smul_comm, ye]
  calc
    (T.U*(C*D))*T.Z = ((T.U*C)*D)*T.Z :=
      congrArg (fun w : Γ => w*T.Z) (mul_assoc T.U C D).symm
    _ = ((T.U*C)*Dp)*T.Z+((T.U*C)*Dp)*T.Z-t • (((T.U*C)*L)*T.Z)-
        ((T.U*C)*T.Z)*H-k • ((T.U*C)*T.Z) := row _
    _ = (Q+s • J)+(Q+s • J)-(t*(l+s)) • H-Y*H-k • Y := by
      rw [wj, wh, yread, mul_smul t (l+s) H]
    _ = _ := by rw [comb]; abel

#print axioms originalCartanTriangularX22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
