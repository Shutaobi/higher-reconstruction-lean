import HigherReconstruction.DiagonalBRTVLiteral
import HigherReconstruction.DiagonalBRTVComplete

/-! A fixed native Hom grade has a common total-degree jet bound once
powers of each original variable are actual boundaries on finitely many
specified cycle generators. No annihilation premise on all classes is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian DiagonalTower DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq)
open scoped Pointwise
universe u v w
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
variable {G : Type w} [Fintype G]

private abbrev literalFiniteCycleMaxExponent21 (e : I → G → ℕ) : ℕ :=
  (Finset.univ : Finset (I × G)).sup (fun p => e p.1 p.2)

def literalFiniteCycleJetOrder21 (e : I → G → ℕ) : ℕ :=
  Projector.step (Finset.univ : Finset I) (literalFiniteCycleMaxExponent21 e)

theorem finiteCyclePowerUniform21 (D : Cochain (P k I)) (n : ℤ)
    (z : G → cycles D (n+1)) (e : I → G → ℕ)
    (hspan : Submodule.span (P k I) (Set.range (fun j => cls D (n+1) (z j))) = ⊤)
    (h : ∀ i j, ∃ y : D.X n, D.d n y = ((MvPowerSeries.X i : P k I) ^ e i j) • (z j).val) :
    ∀ i (x : DiagonalClasses.H D (n+1)),
      ((MvPowerSeries.X i : P k I) ^ (literalFiniteCycleMaxExponent21 e + 1)) • x = 0 := by
  have killed (i : I) (j : G) : ((MvPowerSeries.X i : P k I) ^ e i j) •
      cls D (n+1) (z j) = 0 := by
    obtain ⟨y,hy⟩ := h i j
    have z0 : cls D (n+1) (0 : cycles D (n+1)) = 0 := map_zero _
    rw [← map_smul,← z0]
    apply (cls_eq _ _).mpr
    change ((MvPowerSeries.X i : P k I) ^ e i j) • (z j).val - (0 : D.X (n+1)) ∈
      boundaries D (n+1)
    rw [sub_zero]
    exact (boundary_at _).mpr ⟨y,hy⟩
  intro i x
  let N := literalFiniteCycleMaxExponent21 e + 1
  let a : P k I := (MvPowerSeries.X i : P k I) ^ N
  have bigger (j : G) : a • cls D (n+1) (z j) = 0 := by
    have hN : e i j ≤ N :=
      (Finset.le_sup (s:=(Finset.univ : Finset (I × G)))
        (f:=fun p => e p.1 p.2) (Finset.mem_univ (i,j))).trans (Nat.le_succ _)
    change ((MvPowerSeries.X i : P k I) ^ N) • cls D (n+1) (z j) = 0
    calc
      _ = ((MvPowerSeries.X i : P k I) ^ ((N - e i j) + e i j)) • cls D (n+1) (z j) := by
        rw [Nat.sub_add_cancel hN]
      _ = 0 := by rw [pow_add,mul_smul,killed i j,smul_zero]
  let L : DiagonalClasses.H D (n+1) →ₗ[P k I] DiagonalClasses.H D (n+1) := a • LinearMap.id
  have hker :
      Submodule.span (P k I) (Set.range (fun j => cls D (n+1) (z j))) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change a • cls D (n+1) (z j) = 0
    exact bigger j
  have hx : x ∈ Submodule.span (P k I) (Set.range (fun j => cls D (n+1) (z j))) := by
    rw [hspan]
    exact Submodule.mem_top
  have hx' : x ∈ LinearMap.ker L := hker hx
  change a • x = 0 at hx'
  exact hx'

theorem finiteCycleMaximalPower21 (D : Cochain (P k I)) (n : ℤ)
    (z : G → cycles D (n+1)) (e : I → G → ℕ)
    (hspan : Submodule.span (P k I) (Set.range (fun j => cls D (n+1) (z j))) = ⊤)
    (h : ∀ i j, ∃ y : D.X n, D.d n y = ((MvPowerSeries.X i : P k I) ^ e i j) • (z j).val) :
    (IsLocalRing.maximalIdeal (P k I)) ^ literalFiniteCycleJetOrder21 e •
      (⊤ : Submodule (P k I) (DiagonalClasses.H D (n+1))) = ⊥ := by
  let r := literalFiniteCycleMaxExponent21 e
  have hp : DiagonalPowerBoxes.powers k (Finset.univ : Finset I) r ≤
      (⊤ : Submodule (P k I) (DiagonalClasses.H D (n+1))).annihilator := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact Submodule.mem_annihilator.mpr (fun x _ => finiteCyclePowerUniform21 D n z e hspan h i x)
  have hstep : (IsLocalRing.maximalIdeal (P k I)) ^ literalFiniteCycleJetOrder21 e ≤
      DiagonalPowerBoxes.powers k (Finset.univ : Finset I) r := by
    rw [← Projector.maximal (k:=k) (I:=I)]
    exact Projector.small (k:=k) (Finset.univ : Finset I) r
  exact Submodule.le_annihilator_iff.mp (hstep.trans hp)

variable {F : P k I} (Q T : Label F)
local notation "D₀" => Characteristic.Upper.H (castProbe Q) (castProbe T)

theorem literalFiniteCycleJetBound21 (n : ℤ)
    (z : G → cycles D₀ (n+1)) (e : I → G → ℕ)
    (hspan : Submodule.span (P k I) (Set.range (fun j => cls D₀ (n+1) (z j))) = ⊤)
    (h : ∀ i j, ∃ y : (D₀).X n, (D₀).d n y = ((MvPowerSeries.X i : P k I) ^ e i j) • (z j).val) :
    (IsLocalRing.maximalIdeal (P k I)) ^ literalFiniteCycleJetOrder21 e •
      (⊤ : Submodule (P k I) (DiagonalClasses.H D₀ (n+1))) = ⊥ :=
  finiteCycleMaximalPower21 D₀ n z e hspan h

#print axioms finiteCyclePowerUniform21
#print axioms finiteCycleMaximalPower21
#print axioms literalFiniteCycleJetBound21

end HigherReconstruction.PointRecovery.Morita.Z2
end
