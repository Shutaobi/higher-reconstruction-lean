import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31

/-! The literal native parity range of an actual cochain with one
possibly nonzero summand in this parity is canonically that summand.
All maps use the original direct-sum inclusion/coordinate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldSinglePiece31 (m i : ℤ) : A.base.cochain.X i →ₗ[P k I] A.base.cochain.X m :=
  if e : i=m then castComponent A.base e else 0

def foldSingle31 (m : ℤ) : foldTotalCarrier31 A →ₗ[P k I] A.base.cochain.X m :=
  DirectSum.toModule (P k I) ℤ _ (foldSinglePiece31 A m)

theorem foldSingle_on31 (m i : ℤ) (x : A.base.cochain.X i) :
    foldSingle31 A m (foldTotalIn31 A i x) = foldSinglePiece31 A m i x :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=foldSinglePiece31 A m) i x

theorem foldSingle_id31 (m : ℤ) (x : A.base.cochain.X m) :
    foldSingle31 A m (foldTotalIn31 A m x) = x := by
  rw [foldSingle_on31,foldSinglePiece31,dif_pos rfl]

theorem foldSingle_recoverParity31 (m p : ℤ) (hp : m%2=p%2)
    (h : ∀ i, i≠m → i%2=p%2 → Subsingleton (A.base.cochain.X i)) :
    (foldTotalIn31 A m).comp (foldSingle31 A m) = foldParityProject31 A p := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalIn31 A m (foldSingle31 A m (foldTotalIn31 A i x)) =
    foldParityProject31 A p (foldTotalIn31 A i x)
  by_cases e : i=m
  · subst i
    rw [foldSingle_id31,foldParityProject_on31,if_pos hp]
  · rw [foldSingle_on31,foldSinglePiece31,dif_neg e,LinearMap.zero_apply,map_zero,
      foldParityProject_on31]
    by_cases hi : i%2=p%2
    · letI := h i e hi
      rw [if_pos hi,(Subsingleton.elim x 0 : x=0),map_zero]
    · rw [if_neg hi]

def foldSingleIn31 (m p : ℤ) (hp : m%2=p%2) :
    A.base.cochain.X m →ₗ[P k I] foldParityRange31 A p :=
  (foldTotalIn31 A m).codRestrict _ fun x =>
    ⟨foldTotalIn31 A m x,(foldParityProject_on31 A p m x).trans (if_pos hp)⟩

theorem foldParityRange_fixed31 (p : ℤ) (z : foldParityRange31 A p) :
    foldParityProject31 A p z.val = z.val :=
  congrArg Subtype.val (LinearMap.congr_fun (foldParityRange_retract31 A p) z)

def foldSingleIso31 (m p : ℤ) (hp : m%2=p%2)
    (h : ∀ i, i≠m → i%2=p%2 → Subsingleton (A.base.cochain.X i)) :
    foldParityRange31 A p ≃ₗ[P k I] A.base.cochain.X m where
  toFun z := foldSingle31 A m z.val
  invFun := foldSingleIn31 A m p hp
  left_inv z := Subtype.ext
    ((LinearMap.congr_fun (foldSingle_recoverParity31 A m p hp h) z.val).trans
      (foldParityRange_fixed31 A p z))
  right_inv := foldSingle_id31 A m
  map_add' := ((foldSingle31 A m).domRestrict (foldParityRange31 A p)).map_add
  map_smul' := ((foldSingle31 A m).domRestrict (foldParityRange31 A p)).map_smul

#print axioms foldSingle_id31
#print axioms foldSingle_recoverParity31
#print axioms foldSingleIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
