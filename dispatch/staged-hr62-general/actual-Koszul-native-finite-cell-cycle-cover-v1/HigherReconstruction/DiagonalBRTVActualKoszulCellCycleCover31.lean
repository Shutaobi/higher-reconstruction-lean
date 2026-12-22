import HigherReconstruction.DiagonalBRTVActualKoszulCellCycleMap31
import Mathlib.RingTheory.Noetherian.Basic

/-! The chosen finite free cell covers all actual cycles in its
chosen degree, using finite generation of the literal kernel.
Outside that degree the same cell has no cohomology, checked using
its literal Cartier reduction kernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

def NativeKoszulCohZeroAt31 (A : KoszulBounded31 F) (n : ℤ) : Prop :=
  ∀ x : A.base.cochain.X (n+1), A.base.cochain.d (n+1) x = 0 →
    ∃ y : A.base.cochain.X n, A.base.cochain.d n y = x

theorem nativeKoszulCellCycleCover31 [IsNoetherianRing (P k I)] (A : KoszulBounded31 F) (q : ℤ) :
    ∃ r : ℕ, ∃ f : nativeKoszulCell31 (F:=F) q r ⟶ A,
      ∀ x : A.base.cochain.X q, A.base.cochain.d q x = 0 →
        ∃ y : (nativeKoszulCell31 (F:=F) q r).base.cochain.X q,
          (nativeKoszulCell31 (F:=F) q r).base.cochain.d q y = 0 ∧ f.val.app q y = x := by
  let Q := LinearMap.ker (A.base.cochain.d q)
  letI : Module.Finite (P k I) (A.base.cochain.X q) := A.base.finiteTerm q
  letI : IsNoetherian (P k I) (A.base.cochain.X q) := inferInstance
  letI : Module.Finite (P k I) Q := Module.Finite.of_injective Q.subtype Subtype.val_injective
  obtain ⟨r,z,hz⟩ := Module.Finite.exists_fin' (P k I) Q
  refine ⟨r,nativeKoszulCellCycleMap31 A q r z,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := hz (⟨x,hx⟩ : Q)
  exact ⟨nativeKoszulCellTopCycle31 q r a,nativeKoszulCellTopCycle_closed31 q r a,
    (nativeKoszulCellCycleMap_top31 A q r z a).trans (congrArg Subtype.val ha)⟩

theorem nativeKoszulCell_cohZeroAway31 [IsDomain (P k I)] (hF : F ≠ 0)
    (q : ℤ) (r : ℕ) (n : ℤ) (hn : n+1 ≠ q) :
    NativeKoszulCohZeroAt31 (nativeKoszulCell31 (F:=F) q r) n := by
  intro x hx
  let C := nativeKoszulPlainCell31 (k:=k) (I:=I) q r
  have hC : Subsingleton (C.cochain.X (n+1)) :=
    C.outside (n+1) (show n+1 < q ∨ q < n+1 by omega)
  have hfst : x.1 = (0 : C.cochain.X (n+1)) := @Subsingleton.elim _ hC _ _
  have hk : x ∈ nativeKoszulReductionRel31 (nativeKoszulCell31 (F:=F) q r) (n+1) :=
    (nativeKoszulReductionRel_free_iff31 F C (n+1) x).2
      ⟨0,(smul_zero F).trans hfst.symm⟩
  have hproj :
      (nativeKoszulReductionProjectionP31 (nativeKoszulCell31 (F:=F) q r)).app (n+1) x = 0 :=
    (Submodule.Quotient.mk_eq_zero
      (nativeKoszulReductionRel31 (nativeKoszulCell31 (F:=F) q r) (n+1))).2 hk
  exact (nativeKoszulCell_reductionCover31 hF q r).quasi.detect n x hx
    ⟨0,(map_zero _).trans hproj.symm⟩

#print axioms nativeKoszulCellCycleCover31
#print axioms nativeKoszulCell_cohZeroAway31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
