import HigherReconstruction.PaperJoins.Sec081D5OriginalResidueKoszulFourWedges
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! All columns of the original residue factorization and its actual even
cokernel over R = P/(H_c). Nothing here passes a kernel through a nonflat
tensor product, chooses a geometric marking, or asserts that coker = k. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HigherReconstruction.CompletedDiagonalOperators
open scoped TensorProduct Pointwise
attribute [local instance] Moment.Transfer.local_ring

/-- Elaborate the ideal multiple before specializing to a tensor of Clifford parity parts. -/
abbrev originalPVTopMultiple22 (A W : Type) [CommRing A] [AddCommGroup W] [Module A W]
    (I : Ideal A) : Submodule A W := I • (⊤ : Submodule A W)

private theorem pvMultiplePure22 {A W : Type} [CommRing A] [AddCommGroup W] [Module A W]
    (I : Ideal A) {a : A} (ha : a ∈ I) (w : W) : a • w ∈ originalPVTopMultiple22 A W I :=
  Submodule.smul_mem_smul ha Submodule.mem_top

private theorem pvMultipleRead22 {A W : Type} [CommRing A] [AddCommGroup W] [Module A W]
    (I : Ideal A) (f : W →ₗ[A] A) :
    originalPVTopMultiple22 A W I ≤ Submodule.comap f (I : Submodule A A) := by
  apply Submodule.smul_le.mpr
  intro a ha w _
  change f (a • w) ∈ I
  rw [f.map_smul]
  exact I.mul_mem_right (f w) ha

variable {K : Type} [Field K]

private theorem pvFourCoordinates22 (q : Formal.V → S K) :
    q = q .t • originalResidueUnitVector22 K .t + q .y • originalResidueUnitVector22 K .y +
      q .z • originalResidueUnitVector22 K .z + q .x • originalResidueUnitVector22 K .x := by
  funext j
  cases j <;> simp [originalResidueUnitVector22]

/-- The genuine differential takes every exterior vector, not merely the
four degree-one vectors, into the ordinary maximal-ideal multiple. -/
theorem originalHcPVEveryColumn22 [CharZero K] (c : K)
    (w : Ext (S K) (Formal.V → S K)) :
    originalHcKoszulDifferential22 c w ∈ Singular.ordinary K •
      (⊤ : Submodule (S K) (Ext (S K) (Formal.V → S K))) := by
  let m := Singular.ordinary K
  let j := m • (⊤ : Submodule (S K) (Ext (S K) (Formal.V → S K)))
  let q := fun i => OrdinaryFamilyJet.divideTail i (H_c c)
  have small {r : S K} (hr : r ∈ m) (v : Ext (S K) (Formal.V → S K)) :
      r • v ∈ j := Submodule.smul_mem_smul hr Submodule.mem_top
  have hz (i : Formal.V) : (MvPowerSeries.X i : S K) ∈ m :=
    Ideal.subset_span ⟨i,rfl⟩
  have hq (i : Formal.V) : q i ∈ m := (originalHcKoszulFourWedges22 c).2.2 i
  change contract (originalResidueCoordinateDual22 K) w + wedge q w ∈ j
  apply j.add_mem
  · unfold originalResidueCoordinateDual22
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact j.add_mem (j.add_mem (j.add_mem (small (hz .t) _) (small (hz .y) _))
      (small (hz .z) _)) (small (hz .x) _)
  · rw [pvFourCoordinates22 q]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact j.add_mem (j.add_mem (j.add_mem (small (hq .t) _) (small (hq .y) _))
      (small (hq .z) _)) (small (hq .x) _)

abbrev originalPVPart22 (K : Type) [Field K] (i : ZMod 2) :
    Submodule (S K) (Ext (S K) (Formal.V → S K)) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm (S K) (Formal.V → S K)) i

def originalPVEvenProj22 (K : Type) [Field K] :=
  (originalPVPart22 K 0).linearProjOfIsCompl (originalPVPart22 K 1)
    (CliffordAlgebra.evenOdd_isCompl _)

abbrev OriginalPVReducedPart22 (c : K) (i : ZMod 2) :=
  Local.BaseRing c ⊗[S K] ↥(originalPVPart22 K i)

/-- Actual odd-to-even block: tensor the composite of the native inclusion,
the very same D, and the native graded projection. -/
def originalHcPVOddBlock22 (c : K) :
    OriginalPVReducedPart22 c 1 →ₗ[Local.BaseRing c] OriginalPVReducedPart22 c 0 :=
  ((originalPVEvenProj22 K).comp
    ((originalHcKoszulDifferential22 c).comp (originalPVPart22 K 1).subtype)).baseChange
      (Local.BaseRing c)

/-- Minimality in the even target itself, not just in the whole exterior algebra. -/
theorem originalHcPVOddBlockMinimal22 [CharZero K] (c : K) :
    LinearMap.range (originalHcPVOddBlock22 c) ≤
      originalPVTopMultiple22 (Local.BaseRing c) (OriginalPVReducedPart22 c 0)
        (IsLocalRing.maximalIdeal (Local.BaseRing c)) := by
  let R := Local.BaseRing c
  let m := IsLocalRing.maximalIdeal R
  let J : Submodule R (OriginalPVReducedPart22 c 0) :=
    originalPVTopMultiple22 R (OriginalPVReducedPart22 c 0) m
  have scal {a : S K} (ha : a ∈ Singular.ordinary K) : algebraMap (S K) R a ∈ m := by
    change algebraMap (S K) (Local.BaseRing c) a ∈ IsLocalRing.maximalIdeal (Local.BaseRing c)
    rw [← IsLocalRing.eq_maximalIdeal (Affine.germ_maximal c)]
    exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (Local.equation c)) ha
  rintro _ ⟨x,rfl⟩
  change originalHcPVOddBlock22 c x ∈ J
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact J.zero_mem
  | add x y hx hy => rw [map_add]; exact J.add_mem hx hy
  | tmul r v =>
    let F := (TensorProduct.mk (S K) R ↥(originalPVPart22 K 0) r).comp
      (originalPVEvenProj22 K)
    have hmap : Singular.ordinary K •
        (⊤ : Submodule (S K) (Ext (S K) (Formal.V → S K))) ≤
        (J.restrictScalars (S K)).comap F := by
      apply Submodule.smul_le.mpr
      intro a ha w _
      change F (a • w) ∈ J
      rw [F.map_smul, ← IsScalarTower.algebraMap_smul R a (F w)]
      exact pvMultiplePure22 m (scal ha) (F w)
    exact hmap (originalHcPVEveryColumn22 c v.val)

abbrev OriginalHcPVCoker22 (c : K) :=
  OriginalPVReducedPart22 c 0 ⧸ LinearMap.range (originalHcPVOddBlock22 c)

def originalPVEvenEmpty22 (K : Type) [Field K] :
    ↥(originalPVPart22 K 0) →ₗ[S K] S K :=
  (ExteriorAlgebra.algebraMapInv (R := S K) (M := Formal.V → S K)).toLinearMap.comp
    (originalPVPart22 K 0).subtype

private def pvEvenEmptyR22 (c : K) :
    OriginalPVReducedPart22 c 0 →ₗ[Local.BaseRing c] Local.BaseRing c :=
  (TensorProduct.AlgebraTensorModule.rid (S K) (Local.BaseRing c) (Local.BaseRing c)).toLinearMap.comp
    ((originalPVEvenEmpty22 K).baseChange (Local.BaseRing c))

/-- The PV map (2.19) on the actual even cokernel: empty coefficient modulo m. -/
def originalHcPVCokerToResidue22 [CharZero K] (c : K) :
    OriginalHcPVCoker22 c →ₗ[Local.BaseRing c]
      Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c) := by
  let m := IsLocalRing.maximalIdeal (Local.BaseRing c)
  let r : OriginalPVReducedPart22 c 0 →ₗ[Local.BaseRing c] Local.BaseRing c := pvEvenEmptyR22 c
  exact (LinearMap.range (originalHcPVOddBlock22 c)).liftQ (m.mkQ.comp r) (by
    have h := pvMultipleRead22 m r
    intro y hy
    exact (Submodule.Quotient.mk_eq_zero m).mpr (h (originalHcPVOddBlockMinimal22 c hy)))

def originalPVVacuum22 (K : Type) [Field K] : ↥(originalPVPart22 K 0) :=
  ⟨1, Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero _)⟩

theorem originalHcPVCokerVacuum22 [CharZero K] (c : K) :
    originalHcPVCokerToResidue22 c
      ((LinearMap.range (originalHcPVOddBlock22 c)).mkQ
        ((1 : Local.BaseRing c) ⊗ₜ[S K] originalPVVacuum22 K)) = 1 := by
  have h : originalPVEvenEmpty22 K (originalPVVacuum22 K) = 1 :=
    map_one (ExteriorAlgebra.algebraMapInv (R := S K) (M := Formal.V → S K))
  change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Local.BaseRing c)))
    (originalPVEvenEmpty22 K (originalPVVacuum22 K) • (1 : Local.BaseRing c)) = 1
  rw [h, one_smul, map_one]

end HigherReconstruction.D5Contact.Formal.Geometry.First
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVEveryColumn22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVOddBlockMinimal22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVCokerToResidue22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVCokerVacuum22
