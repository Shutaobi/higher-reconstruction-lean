import HigherReconstruction.DiagonalBRTVNativeSizedRightSuspendMap31
import HigherReconstruction.DiagonalBRTVNativeSizedRightMatchOfHomotopies31

/-! An actual right-module H⁰ Match remains a Match under the
same signed suspension on both endpoints. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31 Table
open DiagonalClasses (cls_eq)
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {M N : ModuleR Q}

private theorem suspendMap_dAt_lift31 {D : Cochain.{u,u+1} k}
    {i j : ℤ} (e : i+1=j) (x : D.X j) (h : x ∈ DiagonalEnriched.boundaries D j) :
    ∃ b : D.X i, twoCellDAt31 D e b = x := by
  subst j
  exact (DiagonalEnriched.boundary_at x).mp h

private theorem suspendMap_closed31 {U V : ModuleR Q} (f : (maps U V).X 0)
    (h : (maps U V).d 0 f = 0) :
    (maps (suspend U) (suspend V)).d 0 (suspendMap31 f) = 0 := by
  have h0 : suspendMap31 (0 : (maps U V).X (0+1)) = 0 := by
    apply graded_ext
    intro W q t e x
    rfl
  rw [suspendMap_d31,h,h0,neg_zero]

private theorem suspendMap_homotopy31 {U V : ModuleR Q}
    (f : (maps U V).X 0) (g : (maps V U).X 0)
    (h : ∃ b : (maps U U).X (-1), twoCellDAt31 (maps U U) (show (-1:ℤ)+1=0 by decide) b =
      times (zero_add (0:ℤ)) g f - one U) :
    ∃ H : (maps (suspend U) (suspend U)).X (-1),
      (maps (suspend U) (suspend U)).d (-1) H =
        times (zero_add (0:ℤ)) (suspendMap31 g) (suspendMap31 f) - one (suspend U) := by
  obtain ⟨b,hb⟩ := h
  let e : (-1:ℤ)+1=0 := by decide
  have ht := suspendMap_d31 b
  change twoCellDAt31 (maps (suspend U) (suspend U)) e (suspendMap31 b) =
    -suspendMap31 (twoCellDAt31 (maps U U) e b) at ht
  refine ⟨-suspendMap31 b,?_⟩
  change twoCellDAt31 (maps (suspend U) (suspend U)) e (-suspendMap31 b) = _
  rw [map_neg,ht,neg_neg,hb,suspendMap_sub31,suspendMap_times31,suspendMap_one31]

theorem sizedRightSuspend_preservesMatch31
    (m : (sizedRightAllTable31 Q).Match M N) :
    Nonempty ((sizedRightAllTable31 Q).Match (suspend M) (suspend N)) := by
  let e : (-1:ℤ)+1=0 := by decide
  let f : (maps M N).X 0 := m.f.val
  let g : (maps N M).X 0 := m.g.val
  have hf : (maps M N).d 0 f = 0 := m.f.property
  have hg : (maps N M).d 0 g = 0 := m.g.property
  have hx := m.gf
  have hy := m.fg
  simp only [degreeZero,comp_cls,ident] at hx hy
  have hX : times (zero_add (0:ℤ)) g f - one M ∈ DiagonalEnriched.boundaries (maps M M) 0 :=
    (cls_eq _ _).mp hx
  have hY : times (zero_add (0:ℤ)) f g - one N ∈ DiagonalEnriched.boundaries (maps N N) 0 :=
    (cls_eq _ _).mp hy
  exact ⟨sizedRightMatchOfHomotopies31 (suspendMap31 f) (suspendMap_closed31 f hf)
    (suspendMap31 g) (suspendMap_closed31 g hg)
    (suspendMap_homotopy31 f g (suspendMap_dAt_lift31 e _ hX))
    (suspendMap_homotopy31 g f (suspendMap_dAt_lift31 e _ hY))⟩

#print axioms sizedRightSuspend_preservesMatch31
end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
