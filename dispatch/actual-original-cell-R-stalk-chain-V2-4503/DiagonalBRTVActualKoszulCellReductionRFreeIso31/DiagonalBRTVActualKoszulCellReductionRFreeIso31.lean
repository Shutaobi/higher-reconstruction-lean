import HigherReconstruction.DiagonalBRTVActualKoszulCellReductionCoords31

/-! The same R-coordinates in the actual reduced K cell assemble to a
true chain isomorphism with the native free module concentrated in
degree q. Its old quotient differential really is zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (q : ℤ) (r : ℕ)
set_option maxRecDepth 4300

def nativeRFreeCell31 (R : Type u) [CommRing R] (q : ℤ) (r : ℕ) : BoundedCoh R where
  cochain := {
    X := fun i => Fin (nativeKoszulCellRank31 q r i) → R
    d := fun _ => 0
    dd := fun _ _ => rfl }
  finiteTerm _ := inferInstance
  lower := q
  upper := q
  outside i h := by
    have hi : i ≠ q := by omega
    change Subsingleton (Fin (nativeKoszulCellRank31 q r i) → R)
    rw [nativeKoszulCellRank31,if_neg hi]
    exact ⟨fun x y => funext fun j => Fin.elim0 j⟩

local notation "W" => nativeKoszulCell31 (F:=F) q r

theorem nativeKoszulCellReduction_d_zero31 (i : ℤ)
    (x : (nativeKoszulReductionBoundedR31 s (W)).cochain.X i) :
    (nativeKoszulReductionBoundedR31 s (W)).cochain.d i x = 0 := by
  obtain ⟨z,rfl⟩ := (nativeKoszulReductionRel31 (W) i).mkQ_surjective x
  change (nativeKoszulReductionRel31 (W) (i+1)).mkQ
    ((literalKFreeConeBase31 F (nativeKoszulPlainCell31 q r)).cochain.d i z) = 0
  apply (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 (W) (i+1))).2
  apply (nativeKoszulReductionRel_free_iff31 F (nativeKoszulPlainCell31 q r) (i+1) _).2
  refine ⟨z.2,?_⟩
  rw [literalKFreeCone_d31]
  change F • z.2 = (0:(nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain.X (i+1)) + F • z.2
  exact (zero_add _).symm

def nativeKoszulCellReductionToRFree31 :
    nativeKoszulReductionBoundedR31 s (W) ⟶ nativeRFreeCell31 R q r where
  app i := (nativeKoszulCellReductionCoordR31 s q r i).toLinearMap
  comm i x := by
    change 0 = nativeKoszulCellReductionCoordR31 s q r (i+1)
      ((nativeKoszulReductionBoundedR31 s (W)).cochain.d i x)
    rw [nativeKoszulCellReduction_d_zero31,map_zero]

def nativeKoszulCellReductionFromRFree31 :
    nativeRFreeCell31 R q r ⟶ nativeKoszulReductionBoundedR31 s (W) where
  app i := (nativeKoszulCellReductionCoordR31 s q r i).symm.toLinearMap
  comm i x := by
    change (nativeKoszulReductionBoundedR31 s (W)).cochain.d i
      ((nativeKoszulCellReductionCoordR31 s q r i).symm x) =
      (nativeKoszulCellReductionCoordR31 s q r (i+1)).symm 0
    rw [nativeKoszulCellReduction_d_zero31,map_zero]

private theorem nativeKoszulCellChainExt31 {A B : BoundedCoh R} {f g : A ⟶ B}
    (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have hh : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f
  cases g
  cases hh
  rfl

def nativeKoszulCellReductionRFreeIso31 :
    nativeKoszulReductionBoundedR31 s (W) ≅ nativeRFreeCell31 R q r where
  hom := nativeKoszulCellReductionToRFree31 s q r
  inv := nativeKoszulCellReductionFromRFree31 s q r
  hom_inv_id := nativeKoszulCellChainExt31 fun i x => (nativeKoszulCellReductionCoordR31 s q r i).symm_apply_apply x
  inv_hom_id := nativeKoszulCellChainExt31 fun i x => (nativeKoszulCellReductionCoordR31 s q r i).apply_symm_apply x

#print axioms nativeKoszulCellReduction_d_zero31
#print axioms nativeKoszulCellReductionRFreeIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
