import HigherReconstruction.DiagonalBRTVCWOmegaCor93OrdinaryApproxLimit31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreStage

/-! The actual (9.1) iteration on the ordinary Θ arrow has one row:
at stage t the only possible source arity is t, with transported
value 1 ⊗ f. Here all tensors, normalized letters, output degree
casts and the cochain class are the existing native ones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx displaced_eq stageCast transition_index transitionStage transition_read)
open BoundedSingularStageComplex (stageChain)
open BoundedSingularInternal (move move_refl move_comp)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem nativeCW93OrdinaryApprox_zero31 (f : A ⟶ B) :
    (nativeCW93OrdinaryApprox31 k f 0).val = BoundedTheta.thetaChain k (A:=A) (B:=B) f := by
  rw [nativeCW93OrdinaryApprox_val31]
  exact GenericDiagram.along_self k (fun n => (stageChain k A B n).app 0) 0
    (BoundedTheta.thetaChain k (A:=A) (B:=B) f)

theorem nativeCW93OrdinaryApprox_succ31 (f : A ⟶ B) (t : ℕ) :
    (nativeCW93OrdinaryApprox31 k f (t+1)).val =
      transitionStage k (A:=A) (B:=B) 0 t (nativeCW93OrdinaryApprox31 k f t).val := by
  rw [nativeCW93OrdinaryApprox_val31,nativeCW93OrdinaryApprox_val31]
  exact GenericDiagram.along_succ k (fun n => (stageChain k A B n).app 0) (Nat.zero_le t)
    (BoundedTheta.thetaChain k (A:=A) (B:=B) f)

theorem nativeCW93OrdinaryApprox_off_diagonal31 (f : A ⟶ B) (t p : ℕ) (h : p ≠ t) (i : ℤ) :
    (nativeCW93OrdinaryApprox31 k f t).val p i = 0 := by
  induction t generalizing p with
  | zero =>
      rw [nativeCW93OrdinaryApprox_zero31]
      cases p with
      | zero => exact False.elim (h rfl)
      | succ p => rfl
  | succ t ih =>
      rw [nativeCW93OrdinaryApprox_succ31]
      cases p with
      | zero => rfl
      | succ p =>
          change exteriorSign k 0 • (stageCast k B 0 p t i).comp
            (GenericRaw.prepend k p t ((nativeCW93OrdinaryApprox31 k f t).val p i)) = 0
          rw [ih p (fun e => h (congrArg Nat.succ e)),map_zero,LinearMap.comp_zero,smul_zero]

theorem nativeCW93OrdinaryApprox_diagonalIndex31 (t : ℕ) (i : ℤ) : idx 0 t t i = i := by
  simp only [idx,target_eq,displaced_eq]
  omega

private theorem ordinaryApprox_move_insert31 (B : BoundedCoh R) (t : ℕ) {i j : ℤ} (e : i=j)
    (r : R) (x : stage k (B.term i) t) :
    move k B (t+1) e (GenericRaw.insert k (B.term i) t r x) =
      GenericRaw.insert k (B.term j) t r (move k B t e x) := by
  cases e
  simp only [move_refl,LinearMap.id_apply]

theorem nativeCW93OrdinaryApprox_diagonal_packed31 (f : A ⟶ B) (t : ℕ) (i : ℤ)
    (w : Fin t → R) (x : stage k (A.term i) 0) :
    move k B t (nativeCW93OrdinaryApprox_diagonalIndex31 t i)
      ((nativeCW93OrdinaryApprox31 k f t).val t i (GenericRaw.pack k (A.term i) t w x)) =
    GenericRaw.pack k (B.term i) t w (BoundedTheta.thetaChain k (A:=A) (B:=B) f 0 i x) := by
  induction t with
  | zero =>
      rw [nativeCW93OrdinaryApprox_zero31]
      change move k B 0 (rfl : i=i) (BoundedTheta.thetaChain k (A:=A) (B:=B) f 0 i x) =
        BoundedTheta.thetaChain k (A:=A) (B:=B) f 0 i x
      rw [move_refl,LinearMap.id_apply]
  | succ t ih =>
      rw [nativeCW93OrdinaryApprox_succ31,
        GenericRaw.pack_succ k (A.term i) t w x,
        GenericRaw.pack_succ k (B.term i) t w (BoundedTheta.thetaChain k (A:=A) (B:=B) f 0 i x),
        transition_read]
      have hsign : exteriorSign k 0 = 1 := rfl
      rw [hsign,one_smul]
      let y := (nativeCW93OrdinaryApprox31 k f t).val t i (GenericRaw.pack k (A.term i) t (Fin.tail w) x)
      let e := transition_index 0 t t i
      let d := nativeCW93OrdinaryApprox_diagonalIndex31 (t+1) i
      change move k B (t+1) d (move k B (t+1) e
          (GenericRaw.insert k (B.term (idx 0 t t i)) t (w 0) y)) =
        GenericRaw.insert k (B.term i) t (w 0)
          (GenericRaw.pack k (B.term i) t (Fin.tail w) (BoundedTheta.thetaChain k (A:=A) (B:=B) f 0 i x))
      rw [move_comp,ordinaryApprox_move_insert31]
      exact congrArg (GenericRaw.insert k (B.term i) t (w 0)) (ih (Fin.tail w))

theorem nativeCW93OrdinaryApprox_diagonal_linear31 (f : A ⟶ B) (t : ℕ) (i : ℤ) :
    (move k B t (nativeCW93OrdinaryApprox_diagonalIndex31 t i)).comp
      ((nativeCW93OrdinaryApprox31 k f t).val t i) = atStage k (M:=A.term i) (N:=B.term i) t (f.app i) := by
  apply GenericTensorDescend.ext_packed k R (A.term i) (stage k (B.term i) t) t
  intro w x
  change move k B t (nativeCW93OrdinaryApprox_diagonalIndex31 t i)
      ((nativeCW93OrdinaryApprox31 k f t).val t i (GenericRaw.pack k (A.term i) t w x)) =
    atStage k (M:=A.term i) (N:=B.term i) t (f.app i) (GenericRaw.pack k (A.term i) t w x)
  rw [CofaceNaturality.atStage_pack]
  exact nativeCW93OrdinaryApprox_diagonal_packed31 k f t i w x

#print axioms nativeCW93OrdinaryApprox_succ31
#print axioms nativeCW93OrdinaryApprox_off_diagonal31
#print axioms nativeCW93OrdinaryApprox_diagonal_packed31
#print axioms nativeCW93OrdinaryApprox_diagonal_linear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
