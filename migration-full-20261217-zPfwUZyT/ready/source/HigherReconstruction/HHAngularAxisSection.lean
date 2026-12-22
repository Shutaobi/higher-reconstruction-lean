import HigherReconstruction.HHAngularAxisCocycle
import HigherReconstruction.ContactHKRCellSection
import HigherReconstruction.DiagonalNormalRestrictOne
import HigherReconstruction.DiagonalNormalHKRHom
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The signed operator in finite length, on actual graded cells.
On divided words it agrees *exactly* with the elementary section; on
arbitrary normalized tensors its sign is essential. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
variable (P : Palette k I)

theorem upper_cell (m : Cell I n) : upper m.word = (m.count none : ℤ) := by
  have z (i : Fin n) : periodFlag (m.word i) = if m.word i = none then (1:ℤ) else 0 := by
    cases m.word i <;> simp [periodFlag]
  rw [upper,← m.card none,countColor]
  simp only [z,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem period_grade (j : ℤ) : coordU k I j ∈ piece k I (2*j) :=
  piece_laurent (HigherReconstruction.DiagonalWeights.Mono.single 1 j rfl)

def cellLift (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d) (m : Cell I n) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  termWith P (a.val m * coordU k I (-(m.count none:ℤ))) m.word

theorem cellLift_coeff (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d)
    (m : Cell I n) :
    a.val m * coordU k I (-(m.count none:ℤ)) ∈ piece k I (d-upper m.word) := by
  rw [upper_cell,
    show d - (m.count none:ℤ) = d + (m.count none:ℤ) + 2*(-(m.count none:ℤ)) by omega]
  exact piece_mul (show a.val m ∈ piece k I (d+(m.count none:ℤ)) from a.property m)
    (period_grade _)

theorem cellLift_grade (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d)
    (m : Cell I n) :
    cellLift P d a m ∈ wordFunction (regular (evenBar k I)) n d := by
  simpa only [cellLift,sub_add_cancel] using termWith_grade P (cellLift_coeff d a m) m.word

theorem cellLift_test (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d)
    (m : Cell I n) (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I)
    (hv : ∀ i, v i ∈ piece k I (e i)) :
    faceTest d (cellLift P d a m) e v = 0 := by
  have h := (termWith_cocycle P (cellLift_coeff d a m) m.word).2
  rw [sub_add_cancel] at h
  exact (closed_iff_faceTest (cellLift_grade P d a m)).mp h e v hv

def signedSection (d : ℤ) :
    cellFunction (regular (evenBar k I)) I n d →ₗ[k]
      wordFunction (regular (evenBar k I)) n d :=
  letI := cellFintype I n
  { toFun := fun a => ⟨∑ m : Cell I n, cellLift P d a m,
      Submodule.sum_mem _ (fun m _ => cellLift_grade P d a m)⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      change (∑ m : Cell I n, cellLift P d (a+b) m) w =
        (∑ m : Cell I n, cellLift P d a m) w + (∑ m : Cell I n, cellLift P d b m) w
      simp only [cellLift,LinearMap.sum_apply,termWith_apply,Submodule.coe_add,
        Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      change (∑ m : Cell I n, cellLift P d (r • a) m) w =
        r • (∑ m : Cell I n, cellLift P d a m) w
      simp only [cellLift,LinearMap.sum_apply,termWith_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_mul_assoc,Finset.smul_sum] }

theorem signedSection_test (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d)
    (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I)
    (hv : ∀ i, v i ∈ piece k I (e i)) :
    faceTest d (signedSection P d a).val e v = 0 := by
  letI := cellFintype I n
  change faceFunctional d e v (∑ m : Cell I n, cellLift P d a m) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun m _ => cellLift_test P d a m e v hv)

theorem signedSection_at (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d)
    (t : Cell I n) :
    (signedSection P d a).val (divided t.word (axis k)) = a.val t := by
  classical
  letI := cellFintype I n
  rw [← cell_axis_section_at P a.val t,cellAxisSection]
  change (∑ m : Cell I n, cellLift P d a m) (divided t.word (axis k)) = _
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [cellLift,termWith_apply,agreement P m.word t.word m.unique,
    LinearMap.comp_apply,LinearMap.mulLeft_apply]

theorem section_exact (d : ℤ) (a : cellFunction (regular (evenBar k I)) I n d) :
    restrictOne (regular (evenBar k I)) d n (signedSection P d a) = a := by
  apply Subtype.ext
  funext t
  rw [restrictOne_at,signedSection_at]

#print axioms upper_cell
#print axioms cellLift_grade
#print axioms signedSection_test
#print axioms section_exact
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Join the finite-length CF representatives in the full product of
bimodule Hom spaces. There is no eventual-zero constraint in length. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalClasses
open HigherReconstruction.DiagonalEnriched

abbrev Cells (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (d : ℤ) := CellArray (regular (evenBar k I)) I d

variable (P : Palette k I)

def totalOperator (d : ℤ) :
    Cells k I d →ₗ[k] WordArray (regular (evenBar k I)) d where
  toFun a n := signedSection P d (a n)
  map_add' a b := funext (fun n => map_add (signedSection P d) (a n) (b n))
  map_smul' r a := funext (fun n => map_smul (signedSection P d) r (a n))

theorem totalClosed (d : ℤ) (a : Cells k I d) (n : ℕ) (e : Fin (n+1) → ℤ)
    (v : Fin (n+1) → Exterior k I) (hv : ∀ i, v i ∈ (evenBar k I).G (e i)) :
    faceTest d (totalOperator P d a n).val e v = 0 :=
  signedSection_test P d (a n) e v hv

def totalCycle (d : ℤ) : Cells k I d →ₗ[k] cycles (ordinaryHH k I) d where
  toFun a := representative (totalOperator P d a) (totalClosed P d a)
  map_add' a b := Subtype.ext (map_add (((readLarge (regular (evenBar k I)) d).symm.toLinearMap).comp
    (totalOperator P d)) a b)
  map_smul' r a := Subtype.ext (map_smul (((readLarge (regular (evenBar k I)) d).symm.toLinearMap).comp
    (totalOperator P d)) r a)

def firstClass (d : ℤ) : Cells k I d →ₗ[k] H (ordinaryHH k I) d :=
  (cls _ d).comp (totalCycle P d)

theorem readTotal (d : ℤ) (a : Cells k I d) :
    coordinates k I d (firstClass P d a) = a := by
  funext n
  apply Subtype.ext
  funext m
  change (coordinates k I d (cls (ordinaryHH k I) d
    (representative (totalOperator P d a) (totalClosed P d a))) n).val m = _
  rw [coordinates_word]
  exact signedSection_at P d (a n) m

theorem actualHKR (d : ℤ) :
    firstClass P d = (coordinates k I d).symm.toLinearMap := by
  apply LinearMap.ext
  intro a
  change firstClass P d a = (coordinates k I d).symm a
  exact (coordinates k I d).eq_symm_apply.mpr (readTotal P d a)

theorem first_bijective (d : ℤ) : Function.Bijective (firstClass P d) := by
  rw [actualHKR]
  exact (coordinates k I d).symm.bijective

theorem first_canonical (P' : Palette k I) (d : ℤ) : firstClass P d = firstClass P' d := by
  rw [actualHKR,actualHKR]

#print axioms totalClosed
#print axioms readTotal
#print axioms actualHKR
#print axioms first_bijective
#print axioms first_canonical
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Pure scalar monomial cells: matching all occurrences without an
ordering convention on I, including repeated coordinates. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open scoped Classical

def indexOf (m : Cell I n) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m.count (some i))

theorem index_apply (m : Cell I n) (i : I) : indexOf m i = m.count (some i) := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => m.count (some j))) i

theorem index_size (m : Cell I n) : (indexOf m).degree + m.count none = n := by
  have a := m.size
  rw [Fintype.sum_option] at a
  rw [Finsupp.degree_eq_sum]
  simp only [index_apply]
  omega

theorem count_some (v : Fin n → I) (i : I) :
    countColor (some ∘ v) (some i) = Smith.ind v i := by
  rw [countColor,Smith.ind,Finsupp.finset_sum_apply]
  simp only [Function.comp_apply,Option.some.injEq,Finsupp.single_apply]
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem pure_matches (m : Cell I n) (α : ↥(Smith.layer I n)) :
    countColor (some ∘ Smith.representative α) = m.count ↔
      m.count none=0 ∧ indexOf m = α.val := by
  have z : countColor (some ∘ Smith.representative α) none = 0 := by
    simp [countColor]
  constructor
  · intro h
    refine ⟨(congrFun h none).symm.trans z,?_⟩
    ext i
    rw [index_apply,← h,count_some,Smith.represents]
  · rintro ⟨h,t⟩
    funext i
    cases i with
    | none => exact z.trans h.symm
    | some i => rw [count_some,Smith.represents,← t,index_apply]

variable (P : Palette k I)

theorem average_reorder (w : Fin n → Option I) (π : Equiv.Perm (Fin n)) :
    average P (w ∘ π) = average P w := by
  rw [average,average]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => signedOrder P (w ∘ σ))

theorem pure_pair (m : Cell I n) (α : ↥(Smith.layer I n)) :
    average P (some ∘ Smith.representative α) (divided m.word (axis k)) =
      if m.count none = 0 ∧ indexOf m = α.val then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨e,r⟩ := m.permutes _ ((pure_matches m α).mpr h)
    rw [r,average_reorder,signed_self _ _ m.unique,cell_axis_product,h.1,pow_zero]
  · refine signed_other _ _ _ (fun i j t => by cases t) ?_
    intro e r
    apply h
    rw [← pure_matches,r,countColor_rename]
    exact funext m.card

theorem average_h_pair (h : MvPowerSeries I k) (m : Cell I n) :
    averagedH P h n (divided m.word (axis k)) =
      if m.count none = 0 then (-MvPowerSeries.coeff (indexOf m) h) • (1 : Exterior k I)
      else 0 := by
  classical
  rw [averagedH,LinearMap.sum_apply]
  by_cases a : m.count none = 0
  · let α : ↥(Smith.layer I n) := ⟨indexOf m,Smith.in_layer.mpr (by have := index_size m;omega)⟩
    rw [if_pos a, Finset.sum_eq_single α]
    · rw [LinearMap.smul_apply,pure_pair,if_pos ⟨a,rfl⟩]
    · intro β _ ne
      rw [LinearMap.smul_apply,pure_pair,
        if_neg (fun h => ne (Subtype.ext (Eq.symm h.2))),smul_zero]
    · simp
  · rw [if_neg a]
    refine Finset.sum_eq_zero ?_
    intro β _
    rw [LinearMap.smul_apply,pure_pair,if_neg (fun h => a h.1),smul_zero]

#print axioms index_size
#print axioms pure_matches
#print axioms pure_pair
#print axioms average_h_pair
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The homogeneous scalar polyvector −u·h. Its image as an actual
representative is exactly the one-vertex graph, not just cohomologous to it. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open scoped Classical

def pureCell (α : ↥(Smith.layer I n)) : Cell I n :=
  ⟨fun i => i.elim 0 α.val, by exact Nat.zero_le 1, by
    rw [Fintype.sum_option]
    change 0 + ∑ i, α.val i = n
    rw [zero_add,← Finsupp.degree_eq_sum]
    exact Smith.in_layer.mp α.property⟩

theorem pure_zero (α : ↥(Smith.layer I n)) : (pureCell α).count none = 0 := rfl

theorem pure_index (α : ↥(Smith.layer I n)) : indexOf (pureCell α) = α.val := by
  ext i
  rw [index_apply]
  rfl

theorem pure_inj : Function.Injective (pureCell (I:=I) (n:=n)) := by
  intro α β h
  exact Subtype.ext ((pure_index α).symm.trans ((congrArg indexOf h).trans (pure_index β)))

theorem pure_range (m : Cell I n) (h : m.count none=0) :
    m ∈ Set.range pureCell := by
  let α : ↥(Smith.layer I n) := ⟨indexOf m,Smith.in_layer.mpr (by have := index_size m;omega)⟩
  refine ⟨α,Cell.ext ?_⟩
  funext j
  cases j with
  | none => exact h.symm
  | some i => exact index_apply m i

def scalarCells (h : MvPowerSeries I k) : Cells k I 2 := fun n =>
  ⟨fun m => if m.count none = 0 then
    (-MvPowerSeries.coeff (indexOf m) h) • coordU k I 1 else 0, by
    intro m
    dsimp only
    split
    · rename_i e
      rw [e,Nat.cast_zero,add_zero]
      exact Submodule.smul_mem _ _ (period_grade 1)
    · exact Submodule.zero_mem _⟩

variable (P : Palette k I)

theorem pure_operator (h : MvPowerSeries I k) (n : ℕ)
    (w : Word k (Exterior k I) n) :
    (totalOperator P 2 (scalarCells h) n).val w = period k 1 • averagedH P h n w := by
  classical
  letI := cellFintype I n
  change (∑ m : Cell I n,cellLift P 2 (scalarCells h n) m) w = _
  rw [averagedH,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  symm
  apply Fintype.sum_of_injective pureCell pure_inj
  · intro m hm
    have e : m.count none ≠ 0 := fun h => hm (pure_range m h)
    rw [cellLift,termWith_apply]
    simp [scalarCells,e]
  · intro α
    obtain ⟨π,r⟩ := (pureCell α).permutes _
      ((pure_matches (pureCell α) α).mpr ⟨rfl,pure_index α⟩)
    rw [LinearMap.smul_apply,cellLift,termWith_apply,r,average_reorder]
    have v : (scalarCells h n).val (pureCell α) =
        (-MvPowerSeries.coeff α.val h) • coordU k I 1 := by
      simp [scalarCells,pure_zero,pure_index]
    rw [v,pure_zero,Nat.cast_zero,neg_zero,coordU_zero,mul_one,smul_mul_assoc,
      smul_comm (period k 1),Algebra.smul_def (period k 1)]

theorem quantization_scalar (h : MvPowerSeries I k) (b : 3 ≤ n) (w : Fin n → P.S × ℤ) :
    P.basic.repr.symm (HigherReconstruction.Characteristic.Unfold.lift false P.g P.g 1
      (firstRow P h) (List.ofFn w)) =
      (totalOperator P 2 (scalarCells h) n).val (letterTensor (P.basic ∘ w)) := by
  rw [pure_operator,quantization_first P h b]

#print axioms pure_range
#print axioms pure_operator
#print axioms quantization_scalar
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Exterior degree survives the signed mixed order even when the inputs
are homogeneous in exterior degree but *not* in the Laurent exponent. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small

def part (k I : Type) [Field k] [DecidableEq I] (p : ℤ) :
    Submodule k (Exterior k I) :=
  if 0 ≤ p then exactX k I p.toNat else ⊥

theorem part_nat (i : ℕ) : part k I i = exactX k I i := by
  rw [part,if_pos (Int.natCast_nonneg i),Int.toNat_natCast]

theorem part_over (r : Periodic k) {x : Exterior k I} {p : ℤ} (hx : x ∈ part k I p) :
    r • x ∈ part k I p := by
  unfold part at *
  split_ifs at *
  · exact over r hx
  · rw [Submodule.mem_bot] at hx
    rw [hx,smul_zero];exact Submodule.zero_mem _

theorem of_layer {x : Exterior k I} {p : ℤ} (hx : x ∈ Graph.layer k I p) :
    x ∈ part k I p := by
  unfold part
  split
  · exact Graph.layer_exact hx
  · rename_i a
    rw [Graph.negative hx (lt_of_not_ge a)]
    exact Submodule.zero_mem _

theorem part_product {x y : Exterior k I} {p q : ℤ} (hx : x ∈ part k I p)
    (hy : y ∈ part k I q) : x*y ∈ part k I (p+q) := by
  by_cases a : 0 ≤ p
  · by_cases b : 0 ≤ q
    · rw [part,if_pos a] at hx
      rw [part,if_pos b] at hy
      rw [part,if_pos (add_nonneg a b),Int.toNat_add a b]
      exact exact_mul hx hy
    · rw [part,if_neg b,Submodule.mem_bot] at hy
      rw [hy,mul_zero];exact Submodule.zero_mem _
  · rw [part,if_neg a,Submodule.mem_bot] at hx
    rw [hx,zero_mul];exact Submodule.zero_mem _

variable (P : Palette k I)
theorem basic_exterior {x : Exterior k I} {p : ℕ} (hx : x ∈ exactX k I p)
    (z : P.S × ℤ) (hz : z ∈ (P.basic.repr x).support) :
    P.size z.1 = p := by
  let T := P.evenFrame
  have h : x ∈ (evenLayers k I).slice p := hx
  by_contra ne
  apply Finsupp.mem_support_iff.mp hz
  change T.e z ≠ p at ne
  change T.basis.coord z x = 0
  rw [← T.coord z,LinearMap.comp_apply,Layers.project_slice _ _ h,if_neg (Ne.symm ne),map_zero]

theorem op_exterior (c : Option I) (z : P.S × ℤ) :
    op P c (P.basic z) ∈ part k I ((P.size z.1:ℤ)+periodFlag c-1) := by
  cases c with
  | none =>
    rw [periodFlag,add_sub_cancel_right,part_nat,Euler_op,euler_basis,P.basic_eq]
    exact Submodule.smul_mem _ _ (P.even_order z)
  | some i =>
    rw [theta_op,P.basic_eq,periodFlag,add_zero]
    change Graph.diff k i (period k z.2 • z.1.val) ∈ _
    rw [map_smul,← P.word_eq z.1]
    exact part_over _ (of_layer (Graph.diff_wedge i _))

theorem read_exterior (c : Option I) (r : ℤ) {p : ℕ} {x : Exterior k I}
    (hx : x ∈ exactX k I p) :
    signedRead P r c (norm x) ∈ part k I ((p:ℤ)+periodFlag c-1) := by
  have a := P.basic.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at a
  rw [← a,map_sum,map_sum]
  apply Submodule.sum_mem
  intro z hz
  rw [map_smul,map_smul,signedRead_raw _ _ _ _ _ (grade_basic P z),← basic_exterior P hx z hz]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (op_exterior P c z))

theorem order_exterior (c : Fin n → Option I) (e : Fin n → ℕ) (v : Fin n → Exterior k I)
    (hv : ∀ i, v i ∈ exactX k I (e i)) :
    signedOrder P c (letterTensor v) ∈ part k I ((∑ i, (e i:ℤ)) + upper c - n) := by
  induction n with
  | zero =>
    rw [order_nil]
    simp only [upper,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Nat.cast_zero,sub_zero]
    exact of_layer Graph.layer_one
  | succ n ih =>
    rw [ordered_apply,List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ,upper_next,Nat.cast_succ]
    have t := ih (rest c) (rest e) (rest v) (fun i => hv i.succ)
    rw [ordered_apply] at t
    have r := part_product (read_exterior P (c 0) (later c 0) (hv 0)) t
    simp only [later_succ]
    rw [show (e 0:ℤ) + (∑ i : Fin n, (e i.succ:ℤ)) +
        (periodFlag (c 0) + upper (rest c)) - ((n:ℤ)+1) =
        ((e 0:ℤ)+periodFlag (c 0)-1) +
          ((∑ i : Fin n, (e i.succ:ℤ)) + upper (rest c) - n) by omega]
    exact r

theorem average_exterior (c : Fin n → Option I) (e : Fin n → ℕ) (v : Fin n → Exterior k I)
    (hv : ∀ i, v i ∈ exactX k I (e i)) :
    average P c (letterTensor v) ∈ part k I ((∑ i, (e i:ℤ)) + upper c - n) := by
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro σ _
  simpa only [upper_reorder] using order_exterior P (c ∘ σ) e v hv

#print axioms basic_exterior
#print axioms op_exterior
#print axioms order_exterior
#print axioms average_exterior
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The signed representative preserves exterior change on the nose,
coordinate by coordinate, with both the period and no-period cells. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
variable (P : Palette k I)

theorem signedSection_exterior (d : ℤ)
    (a : cellFunction (regular (evenBar k I)) I n d) (α : ℤ)
    (ha : ∀ m, a.val m ∈ part k I (α + (n:ℤ) - m.count none))
    (e : Fin n → ℕ) (v : Fin n → Exterior k I)
    (hv : ∀ i, v i ∈ exactX k I (e i)) :
    (signedSection P d a).val (letterTensor v) ∈ part k I (α + ∑ i, (e i:ℤ)) := by
  letI := cellFintype I n
  change (∑ m : Cell I n, cellLift P d a m) (letterTensor v) ∈ _
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro m _
  rw [cellLift,termWith_apply]
  have z : coordU k I (-(m.count none:ℤ)) ∈ part k I 0 := by
    rw [coordU,Algebra.algebraMap_eq_smul_one]
    exact part_over _ (of_layer Graph.layer_one)
  have r := part_product (part_product (ha m) z) (average_exterior P m.word e v hv)
  rw [upper_cell,show α + (n:ℤ) - m.count none + 0 +
      ((∑ i, (e i:ℤ)) + m.count none - n) = α + ∑ i, (e i:ℤ) by omega] at r
  exact r

theorem totalExterior (d : ℤ) (a : Cells k I d) (α : ℤ)
    (ha : ∀ (n : ℕ) (m : Cell I n), (a n).val m ∈ part k I (α + (n:ℤ) - m.count none))
    (n : ℕ) (e : Fin n → ℕ) (v : Fin n → Exterior k I)
    (hv : ∀ i, v i ∈ exactX k I (e i)) :
    (totalOperator P d a n).val (letterTensor v) ∈ part k I (α + ∑ i, (e i:ℤ)) :=
  signedSection_exterior P d (a n) α (ha n) e v hv

#print axioms signedSection_exterior
#print axioms totalExterior
end HigherReconstruction.ContactFormal.HKR.CF
