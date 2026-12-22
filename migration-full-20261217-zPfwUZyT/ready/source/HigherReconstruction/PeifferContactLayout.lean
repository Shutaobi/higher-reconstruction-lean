import HigherReconstruction.PeifferContactExt

/-! # Coordinates on a split disk, specified one block at a time -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200


theorem cases_axis (P : I → Prop) (l : ∀ j, P (A.y j)) (r : ∀ j, P (A.w j))
    (o : ∀ i, some i = A.o → P i) (t : ∀ i : A.residual, P i.val) (i : I) :
    P i := by
  by_cases h : i ∈ axes A.y A.w A.o
  · rcases mem_axes.mp h with ⟨a,rfl⟩|⟨a,rfl⟩|e
    · exact l _
    · exact r _
    · exact o _ e
  · exact t ⟨i,h⟩

abbrev inc := inlineP k (axes A.y A.w A.o)

theorem inc_var (i : A.residual) : A.inc (X i) = X i.val := substAlgHom_X _ _

omit [Fintype U] [DecidableEq U]
variable (l r : J → MvPowerSeries U k) (d : MvPowerSeries U k)
  (z : MvPowerSeries A.residual k →ₐ[k] MvPowerSeries U k)

def assignment (i : I) : MvPowerSeries U k :=
  if hl : ∃ j, i = A.y j then l (Classical.choose hl)
  else if hr : ∃ j, i = A.w j then r (Classical.choose hr)
  else if ho : some i = A.o then d
  else z (X (⟨i,fun h => (mem_axes.mp h).elim hl (fun u => u.elim hr ho)⟩ : A.residual))

theorem place_y (j : J) : A.assignment l r d z (A.y j) = l j := by
  have h : ∃ p, A.y j = A.y p := ⟨j,rfl⟩
  rw [assignment,dif_pos h,A.coord.left (Classical.choose_spec h).symm]

theorem place_w (j : J) : A.assignment l r d z (A.w j) = r j := by
  have h : ∃ p, A.w j = A.w p := ⟨j,rfl⟩
  rw [assignment,dif_neg (fun ⟨p,t⟩ => A.coord.apart p j t.symm),
    dif_pos h,A.coord.right (Classical.choose_spec h).symm]

theorem place_o {i : I} (h : some i=A.o) : A.assignment l r d z i = d := by
  rw [assignment,dif_neg (fun ⟨p,t⟩ => A.coord.noLeft p ((congrArg some t.symm).trans h)),
    dif_neg (fun ⟨p,t⟩ => A.coord.noRight p ((congrArg some t.symm).trans h)),dif_pos h]

theorem place_residual (i : A.residual) : A.assignment l r d z i.val = z (X i) := by
  have m := i.property
  rw [mem_axes] at m
  rw [assignment,dif_neg (fun h => m (.inl h)),dif_neg (fun h => m (.inr (.inl h))),
    dif_neg (fun h => m (.inr (.inr h)))]

variable (hl : ∀ j, constantCoeff (l j) = 0) (hr : ∀ j, constantCoeff (r j) = 0)
  (hd : constantCoeff d = 0)
include hl hr hd in
theorem safe : HasSubst (A.assignment l r d z) := by
  apply hasSubst_of_constantCoeff_zero
  refine A.cases_axis _ ?_ ?_ ?_ ?_
  · intro j; rw [place_y,hl]
  · intro j; rw [place_w,hr]
  · intro i h; rw [place_o _ _ _ _ _ h,hd]
  · intro i; rw [place_residual,constant_map,constantCoeff_X]

def blockMap : MvPowerSeries I k →ₐ[k] MvPowerSeries U k := substAlgHom (A.safe l r d z hl hr hd)

theorem block_X (i : I) : A.blockMap l r d z hl hr hd (X i) = A.assignment l r d z i :=
  substAlgHom_X _ _

theorem block_residual (f : MvPowerSeries A.residual k) :
    A.blockMap l r d z hl hr hd (A.inc f) = z f := by
  have e : (A.blockMap l r d z hl hr hd).comp A.inc = z := by
    apply disk_ext
    intro i
    rw [AlgHom.comp_apply,inc_var,block_X,place_residual]
  exact DFunLike.congr_fun e f

#print axioms block_residual
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

