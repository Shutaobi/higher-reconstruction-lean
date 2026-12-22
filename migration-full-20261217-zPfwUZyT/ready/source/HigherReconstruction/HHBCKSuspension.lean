import HigherReconstruction.HHBCKQuasi

/-! A genuine suspension on the homotopy category of dg right modules.
The sign on its differential is exactly compensated on homotopies. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory BarMarked BarCoderivation BarDesuspension
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {P : DGSide M Q} (n : ℤ)

def shiftedDG (X : Obj P) : Target P X.V where
  action := X.dg.action
  δ := koszulSign k n • X.dg.δ
  weight i := X.dg.weight (i+n)
  square x := by simp [X.dg.square]
  δ_grade i x hx := by
    rw [show i+1+n = i+n+1 by omega]
    exact Submodule.smul_mem _ _ (X.dg.δ_grade (i+n) x hx)
  act_grade i x hx a := by
    rw [show i+(M.g a+1)+n = i+n+(M.g a+1) by omega]
    exact X.dg.act_grade (i+n) x hx a
  leibniz i x hx q := by
    simp only [LinearMap.smul_apply,X.dg.leibniz (i+n) x hx q,smul_add,map_smul,
      smul_smul,← koszulSign_add,show n+(i+n) = i+2*n by omega,sign_even]

def shifted (X : Obj P) : Obj P where
  V := X.V
  dg := shiftedDG n X
  spans := by
    change (⨆ i : ℤ, X.dg.weight (i+n)) = ⊤
    rw [← X.spans]
    apply le_antisymm
    · exact iSup_le (fun i => le_iSup _ (i+n))
    · exact iSup_le fun i => by simpa only [sub_add_cancel] using
        (le_iSup (fun j : ℤ => X.dg.weight (j+n)) (i-n))
  independent := by
    intro i
    refine (X.independent (i+n)).mono_right ?_
    exact iSup_le fun j => iSup_le fun ne =>
      le_iSup_of_le (j+n) (le_iSup_of_le (by omega : j+n ≠ i+n) le_rfl)

variable {X Y Z : Obj P}

def shiftClosed (f : Closed X Y) : Closed (shifted n X) (shifted n Y) where
  f := f.f
  graded := ⟨f.graded.1, fun i x hx => by
    change f.f x ∈ Y.dg.weight (i+0+n)
    simpa only [add_zero] using f.graded.2 (i+n) x hx⟩
  chain x := by
    change koszulSign k n • Y.dg.δ (f.f x) = f.f (koszulSign k n • X.dg.δ x)
    rw [map_smul,f.chain]

theorem shift_homotopic {f g : Closed X Y} (h : Closed.Homotopic f g) :
    Closed.Homotopic (shiftClosed n f) (shiftClosed n g) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨koszulSign k n • a,⟨fun x q => ?_,fun i x hx => ?_⟩,fun x => ?_⟩
  · change koszulSign k n • a (X.dg.action.act q x) =
      Y.dg.action.act q (koszulSign k n • a x)
    rw [map_smul,ha.1]
  · change koszulSign k n • a x ∈ Y.dg.weight (i+(-1)+n)
    rw [show i+(-1)+n=i+n+(-1) by omega]
    exact Submodule.smul_mem _ _ (ha.2 (i+n) x hx)
  · change f.f x - g.f x =
      koszulSign k n • Y.dg.δ (koszulSign k n • a x) +
      koszulSign k n • a (koszulSign k n • X.dg.δ x)
    rw [map_smul,map_smul,sign_smul_involutive,sign_smul_involutive,ea]

def suspend (P : DGSide M Q) : Obj P ⥤ Obj P where
  obj := shifted n
  map := Quotient.map (shiftClosed n) (fun _ _ e => shift_homotopic n e)
  map_id _ := rfl
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g => rfl

#print axioms shifted
#print axioms shift_homotopic
#print axioms suspend
end HigherReconstruction.HHBarMap.LiteralK
end
