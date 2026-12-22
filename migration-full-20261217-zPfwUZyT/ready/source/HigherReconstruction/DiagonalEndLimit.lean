import HigherReconstruction.DiagonalEndCochain

/-!
# §2: the actual End(Δ) → holimᵣ End(Δ) ⊗ Tᵣ map

Zero-based r represents the manuscript's r+1. Powers are taken separately
in the paired variables z and y, not in the ratio 1−s. The last comparison
in the displayed holim computation is proved here. Identifying
RHom_L(ΦΔᵣ,ΦΔ) with these source complexes by Yoneda, and building the
stable Čech comparison, are distinct steps and are NOT inputs to this proof.
-/

namespace HigherReconstruction.DiagonalEnd

noncomputable section
open DiagonalTower DiagonalPowerBoxes FormalDiagonalHessian CompletedDiagonalFormal
open FormalDiagonalSubstitution
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]

def axes (I : Type v) [Fintype I] : List (I ⊕ I) := (Finset.univ : Finset (I ⊕ I)).toList

omit [DecidableEq I] in
theorem axes_nodup : (axes I).Nodup := Finset.nodup_toList _
theorem axes_full : (axes I).toFinset = Finset.univ := Finset.toList_toFinset _

theorem axes_ideal (k : Type u) (I : Type v) [Field k] [Fintype I] [DecidableEq I] (r : ℕ) :
    powers (Periodic k) (axes I).toFinset r =
    Ideal.span ((Set.range fun i : I => (z i : Coeff k I)^(r+1)) ∪
      (Set.range fun i : I => (y i : Coeff k I)^(r+1))) := by
  rw [axes_full, powers, Finset.coe_univ, Set.image_univ]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl j => exact Or.inl ⟨j, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl j, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

variable (F : MvPowerSeries I (Periodic k))

abbrev KT := KTower (endComplex F) (axes I)
abbrev QT := quotients (endComplex F) (axes I).toFinset
abbrev projection : Ladder (KT F) (QT F) := KToQ (endComplex F) (axes I)
abbrev unitK : Aug (endComplex F) (KT F) := entries (endComplex F) (axes I)
abbrev unitQ : Aug (endComplex F) (QT F) := reductions (endComplex F) (axes I).toFinset

theorem transition (r : ℕ) (n : ℤ) (x : ((KT F).stage (r+1)).X n) :
    ((QT F).down r).app n (((projection F).leg (r+1)).app n x) =
      ((projection F).leg r).app n (((KT F).down r).app n x) :=
  (projection F).comm r n x

theorem unit_reduces (r : ℕ) (n : ℤ) (x : (endComplex F).X n) :
    ((projection F).leg r).app n (((unitK F).leg r).app n x) =
      (idealPiece (endComplex F) (axes I).toFinset r n).mkQ x :=
  toBox_entry (endComplex F) r n (axes I) x

theorem stage_cover (r : ℕ) : Cover ((projection F).leg r) :=
  toBox_cover (endComplex F) (endBasis F) r (axes I) axes_nodup

theorem quot_shift_surj (n : ℤ) : Function.Surjective ((QT F).oneSub.app n) :=
  quotients_oneSub_surj (endComplex F) (axes I).toFinset n

theorem quot_holim_quasi : Quasi (unitQ F).toHolim := by
  change Quasi (reductions (endComplex F) (axes I).toFinset).toHolim
  rw [axes_full]
  exact reductions_quasi (endComplex F) (endBasis F)

theorem projection_holim_cover : Cover (projection F).holim :=
  (projection F).holim_cover (stage_cover F)

/-- This is the specified map, not the existence of some quasi-isomorphism. -/
theorem end_holim_quasi : Quasi (unitK F).toHolim :=
  entries_quasi (endComplex F) (endBasis F) (axes I) axes_nodup axes_full

#print axioms axes_ideal
#print axioms transition
#print axioms unit_reduces
#print axioms stage_cover
#print axioms quot_shift_surj
#print axioms quot_holim_quasi
#print axioms projection_holim_cover
#print axioms end_holim_quasi

end
end HigherReconstruction.DiagonalEnd

