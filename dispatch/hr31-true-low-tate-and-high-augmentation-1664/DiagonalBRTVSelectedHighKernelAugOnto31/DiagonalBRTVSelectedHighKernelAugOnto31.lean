import HigherReconstruction.DiagonalBRTVSelectedHighKernelAug31

/-! The actual high-tail augmentation is surjective onto the kernel
of the specified residue map. A class with zero augmentation is first
lifted to the original even Fold part; its vacuum is removed by one
actual odd Fold boundary coming from a coordinate splitting. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalMixed ExteriorFiniteBasis DiagonalWeights DiagonalRect KoszulExteriorCone
open DiagonalTower PointRecovery PointRecovery.Morita DiagonalRight
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

private theorem weight_nonneg_local31 (n : ℕ) (i : Idx n) : 0 ≤ weight n i := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    change Idx n ⊕ Idx n at i
    rcases i with i | i
    · exact ih i
    · change 0 ≤ weight n i + 1
      have hh := ih i
      omega

private theorem vacuum_of_weight_zero31 (n : ℕ) (i : Idx n) (hi : weight n i = 0) :
    i = DiagonalExterior.vacuum n := by
  induction n with
  | zero =>
    change PUnit at i
    cases i
    rfl
  | succ n ih =>
    change Idx n ⊕ Idx n at i
    rcases i with i | i
    · change weight n i = 0 at hi
      exact congrArg Sum.inl (ih i hi)
    · change weight n i + 1 = 0 at hi
      have hn := weight_nonneg_local31 n i
      omega

def pointFoldVacuumCorrection31 (c : I → P k I) : (point hb).obj.part (-1) := by
  let a : I → Target k I := fun i => AddMonoidAlgebra.single 0 (c i)
  have ha : ∀ i, Mono 0 (a i) := fun i => Mono.single _ _ (by decide)
  have hv : (1 : Space k I) ∈ (point hb).obj.part 0 := DiagonalExterior.one_mem
  exact ⟨wedge a 1, degree_on_vectors _ _ (wedge_wt a ha) 0 1 hv⟩

theorem pointFoldVacuumCorrection31_read (c : I → P k I) :
    PV.vacuum k I (Fold.d₁ (point hb) (pointFoldVacuumCorrection31 hb c)).val = ∑ i, X i * c i := by
  let a : I → Target k I := fun i => AddMonoidAlgebra.single 0 (c i)
  let p : Module.Dual (Target k I) (I → Target k I) :=
    rowAll (fun i : I => AddMonoidAlgebra.single 0 (X i : P k I))
  change PV.vacuum k I (DiagonalOrdinary.D b (wedge a 1)) = _
  rw [DiagonalOrdinary.D, factorization, LinearMap.add_apply, map_add, PV.vacuum_ι, add_zero]
  have hc := DFunLike.congr_fun (basicCAR p a) (1 : Space k I)
  change contract p (wedge a 1) + wedge a (contract p 1) = scalar (p a) (1 : Space k I) at hc
  have hzero : contract p (1 : Space k I) = 0 := CliffordAlgebra.contractLeft_one 0 p
  rw [hzero, map_zero, add_zero, scalar_apply] at hc
  change PV.vacuum k I (contract p (wedge a 1)) = _
  rw [hc]
  change aug (p a • (1 : Space k I)) 0 = _
  rw [map_smul, map_one, smul_eq_mul, mul_one]
  unfold p a
  rw [rowAll_apply, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_apply, if_pos rfl]

private theorem foldPointHigh31_of_vacuum_zero (x : (point hb).obj.part 0)
    (hx : PV.vacuum k I x.val = 0) : pointHighSlots31 1 x.val := by
  intro i hi
  change weight (Fintype.card I) i < 1 at hi
  have hnon : 0 ≤ weight (Fintype.card I) i := weight_nonneg_local31 (Fintype.card I) i
  have hv : i = DiagonalExterior.vacuum (Fintype.card I) :=
    vacuum_of_weight_zero31 (Fintype.card I) i (by omega)
  subst i
  let v := DiagonalExterior.vacuum (Fintype.card I)
  have hw := Fold.weight (point hb) 0 x v
  change Mono (0+len I v) ((exteriorPiBasis (Target k I) I).repr x.val v) at hw
  have hlen : len I v = 0 := vacuum_weight _
  rw [hlen, zero_add] at hw
  change (exteriorPiBasis (Target k I) I).repr x.val v = 0
  have hc : (exteriorPiBasis (Target k I) I).repr x.val v 0 = 0 := by
    rw [show v = DiagonalExterior.vacuum (Fintype.card I) from rfl, aug_coord]
    exact hx
  rw [hw.pack, show (0:ℤ)/2=0 by decide, hc, AddMonoidAlgebra.single_zero]

theorem selectedHighKernelAug31_onto : Function.Surjective (selectedHighKernelAug31 s h hb) := by
  intro z
  obtain ⟨x,hx⟩ := (LinearMap.range (Fold.d₁ (point hb))).mkQ_surjective z.val
  have hz : s.comparison h hb ((LinearMap.range (Fold.d₁ (point hb))).mkQ x) = 0 :=
    (congrArg (s.comparison h hb) hx).trans (LinearMap.mem_ker.mp z.property)
  have hv : constantCoeff (PV.vacuum k I x.val) = 0 := by
    change constantCoeff ((aug x.val) 0) = 0
    rw [← s.closed_point h hb x, hz, map_zero]
  obtain ⟨c,hc⟩ := DiagonalMixed.exists_splitting _ hv
  let w := pointFoldVacuumCorrection31 hb c
  let y : (point hb).obj.part 0 := x - Fold.d₁ (point hb) w
  have hyv : PV.vacuum k I y.val = 0 := by
    change PV.vacuum k I (x.val - (Fold.d₁ (point hb) w).val) = 0
    rw [map_sub, pointFoldVacuumCorrection31_read hb c, ← hc, sub_self]
  have hhigh := foldPointHigh31_of_vacuum_zero hb y hyv
  let a : Fold.Row (point hb) 0 → R := foldPartReduce31 s (point hb) 0 y
  have ha : ∀ i : Fold.Row (point hb) 0, len I i.val < 1 → a i = 0 := by
    intro i hi
    change s.π (Fold.read (point hb) 0 y i) = 0
    rw [(foldPointHigh31_iff hb 0 1 y).mp hhigh i hi, map_zero]
  let v : (pointHighTailComplex31 s hb).cochain.X 0 := ⟨Sum.elim a 0, by
    intro i hi
    cases i with
    | inl j =>
      change a j = 0
      exact ha j (lt_of_not_ge (fun hj => hi ⟨le_rfl, by decide, hj⟩))
    | inr j => rfl⟩
  refine ⟨v, Subtype.ext ?_⟩
  change foldCokerRead31 s (point hb) a = z.val
  change foldCokerRead31 s (point hb) (foldPartReduce31 s (point hb) 0 y) = z.val
  rw [foldCokerRead31_read]
  change (LinearMap.range (Fold.d₁ (point hb))).mkQ (x - Fold.d₁ (point hb) w) = _
  rw [map_sub, hx]
  have hzero : (LinearMap.range (Fold.d₁ (point hb))).mkQ (Fold.d₁ (point hb) w) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩
  rw [hzero, sub_zero]

#print axioms pointFoldVacuumCorrection31
#print axioms pointFoldVacuumCorrection31_read
#print axioms selectedHighKernelAug31_onto
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
