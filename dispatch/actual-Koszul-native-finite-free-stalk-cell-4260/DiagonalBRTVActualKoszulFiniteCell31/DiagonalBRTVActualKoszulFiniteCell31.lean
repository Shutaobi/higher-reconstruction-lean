import HigherReconstruction.DiagonalBRTVActualKoszulReductionFreeCover31

/-! Cells for the finite strict replacement use actual P^{r} in
the chosen ordinary degree, with zero differential. Its original
two-column K-free extension has the verified Cartier reduction
quasi, with no appeal to derived equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

abbrev nativeKoszulCellRank31 (q : ℤ) (r : ℕ) (i : ℤ) : ℕ :=
  if i=q then r else 0

def nativeKoszulPlainCell31 (q : ℤ) (r : ℕ) : BoundedCoh (P k I) where
  cochain := {
    X := fun i => Fin (nativeKoszulCellRank31 q r i) → P k I
    d := fun _ => 0
    dd := fun _ _ => rfl }
  finiteTerm _ := inferInstance
  lower := q
  upper := q
  outside i h := by
    have hi : i ≠ q := by omega
    change Subsingleton (Fin (nativeKoszulCellRank31 q r i) → P k I)
    rw [nativeKoszulCellRank31,if_neg hi]
    exact ⟨fun x y => funext fun j => Fin.elim0 j⟩

private def nativeKoszulFunCast31 {m n : ℕ} (h : m=n) :
    (Fin m → P k I) ≃ₗ[P k I] (Fin n → P k I) := by
  cases h
  exact LinearEquiv.refl _ _

def nativeKoszulPlainCellTop31 (q : ℤ) (r : ℕ) :
    (nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain.X q ≃ₗ[P k I] (Fin r → P k I) :=
  nativeKoszulFunCast31 (show nativeKoszulCellRank31 q r q = r by simp [nativeKoszulCellRank31])

def nativeKoszulCell31 (q : ℤ) (r : ℕ) : KoszulBounded31 F :=
  literalKFreeCone31 F (nativeKoszulPlainCell31 q r)

def nativeKoszulCellTopCycle31 (q : ℤ) (r : ℕ) (a : Fin r → P k I) :
    (nativeKoszulCell31 (F:=F) q r).base.cochain.X q :=
  ((nativeKoszulPlainCellTop31 q r).symm a,0)

theorem nativeKoszulCellTopCycle_closed31 (q : ℤ) (r : ℕ) (a : Fin r → P k I) :
    (nativeKoszulCell31 (F:=F) q r).base.cochain.d q (nativeKoszulCellTopCycle31 q r a) = 0 := by
  change (literalKFreeConeBase31 F (nativeKoszulPlainCell31 q r)).cochain.d q
      (nativeKoszulCellTopCycle31 q r a) = 0
  rw [literalKFreeCone_d31]
  apply Prod.ext
  · change (0 : (nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain.X (q+1)) + F • 0 = 0
    rw [smul_zero,zero_add]
  · change -(0 : (nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain.X (q+1+1)) = 0
    exact neg_zero

theorem nativeKoszulCell_reductionCover31 [IsDomain (P k I)] (hF : F ≠ 0) (q : ℤ) (r : ℕ) :
    Cover (nativeKoszulReductionProjectionP31 (nativeKoszulCell31 (F:=F) q r)) := by
  apply nativeKoszulReductionFreeCover31
  intro i x hx
  funext j
  have hj : F * x j = 0 := congrFun hx j
  rcases mul_eq_zero.mp hj with h | h
  · exact (hF h).elim
  · exact h

#print axioms nativeKoszulPlainCell31
#print axioms nativeKoszulCellTopCycle_closed31
#print axioms nativeKoszulCell_reductionCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
