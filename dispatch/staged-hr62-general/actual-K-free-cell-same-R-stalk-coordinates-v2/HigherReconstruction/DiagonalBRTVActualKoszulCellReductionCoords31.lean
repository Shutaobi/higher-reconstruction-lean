import HigherReconstruction.DiagonalBRTVActualFibreFreeCoordsPi31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionR31
import HigherReconstruction.DiagonalBRTVActualKoszulFiniteCell31

/-! Reduce the actual finite K cell to the original R-free coordinates,
in each actual degree and along the very same scalar π. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (q : ℤ) (r : ℕ)
set_option maxRecDepth 4300

private abbrev nativeCellRFree31 (R : Type u) (q : ℤ) (r : ℕ) (i : ℤ) :=
  Fin (nativeKoszulCellRank31 q r i) → R
local notation "W" => nativeKoszulCell31 (F:=F) q r

def nativeKoszulCellReductionCoordP31 (i : ℤ) :
    letI : Module (P k I) (nativeCellRFree31 R q r i) := Module.compHom _ s.π.toRingHom
    nativeKoszulReductionTerm31 (W) i →ₗ[P k I] nativeCellRFree31 R q r i := by
  letI : Module (P k I) (nativeCellRFree31 R q r i) := Module.compHom _ s.π.toRingHom
  let p : (W).base.cochain.X i →ₗ[P k I] nativeCellRFree31 R q r i :=
    (nativeFibreFreeCoordsPi31 s (Fin (nativeKoszulCellRank31 q r i))).comp (LinearMap.fst _ _ _)
  apply (nativeKoszulReductionRel31 (W) i).liftQ p
  intro x hx
  change nativeFibreFreeCoordsPi31 s (Fin (nativeKoszulCellRank31 q r i)) x.1 = 0
  obtain ⟨a,ha⟩ := (nativeKoszulReductionRel_free_iff31 F (nativeKoszulPlainCell31 q r) i x).1 hx
  exact (nativeFibreFreeCoordsPi_eqZero31 s x.1).2 ⟨a,ha⟩

theorem nativeKoszulCellReductionCoordP_read31 (i : ℤ) (x : (W).base.cochain.X i) :
    nativeKoszulCellReductionCoordP31 s q r i ((nativeKoszulReductionRel31 (W) i).mkQ x) =
      nativeFibreFreeCoordsPi31 s (Fin (nativeKoszulCellRank31 q r i)) x.1 := rfl

theorem nativeKoszulCellReductionCoordP_bijective31 (i : ℤ) :
    Function.Bijective (nativeKoszulCellReductionCoordP31 s q r i) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    have hxy : nativeKoszulCellReductionCoordP31 s q r i (x-y) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨z,hz⟩ := (nativeKoszulReductionRel31 (W) i).mkQ_surjective (x-y)
    rw [← hz,nativeKoszulCellReductionCoordP_read31] at hxy
    have hm := (nativeKoszulReductionRel_free_iff31 F (nativeKoszulPlainCell31 q r) i z).2
      ((nativeFibreFreeCoordsPi_eqZero31 s z.1).1 hxy)
    exact hz.symm.trans ((Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 (W) i)).2 hm)
  · intro y
    have hs : Function.Surjective (nativeFibreFreeCoordsPi31 s (Fin (nativeKoszulCellRank31 q r i))) :=
      nativeFibreFreeCoordsPi_surj31 (k:=k) (I:=I) (R:=R) s (J:=Fin (nativeKoszulCellRank31 q r i))
    obtain ⟨x,hx⟩ := hs y
    let z : (W).base.cochain.X i := (x,0)
    exact ⟨(nativeKoszulReductionRel31 (W) i).mkQ z,(nativeKoszulCellReductionCoordP_read31 s q r i z).trans hx⟩

def nativeKoszulCellReductionCoordR31 (i : ℤ) :
    (nativeKoszulReductionBoundedR31 s (W)).cochain.X i ≃ₗ[R] nativeCellRFree31 R q r i :=
  LinearEquiv.ofBijective (nativeFibreAnnihilatedOut31 s (nativeKoszulReductionP_Fzero31 (W) i)
      (nativeKoszulCellReductionCoordP31 s q r i))
    (nativeKoszulCellReductionCoordP_bijective31 s q r i)

#print axioms nativeKoszulCellReductionCoordP_read31
#print axioms nativeKoszulCellReductionCoordP_bijective31
#print axioms nativeKoszulCellReductionCoordR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
