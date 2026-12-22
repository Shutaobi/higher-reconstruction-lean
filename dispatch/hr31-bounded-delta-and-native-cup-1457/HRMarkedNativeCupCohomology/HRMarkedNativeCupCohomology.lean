import HigherReconstruction.HRMarkedNativeCupBoundary
import HigherReconstruction.HHBarCharSpliceMono

/-!
# The actual Taylor cup on the existing Hochschild quotient

The inputs are cycles of this very RawDG.bar, not marks from an
unrelated panel. The closed cup has the actual signed Taylor symbol.
Its class factors through both existing boundary submodules.
Suspended index -1 is ordinary Hochschild H⁰.

This alone gives no marked-graph quasi-isomorphism, no multiplication
on the old P₀ abstract Values, and no comparison with the manuscript's
original global endpoints. The raw Walk restriction and its comparison
with this exact quotient are separate obligations.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.NativeCup
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open Ordered
variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)
variable {p q : ℤ}

private theorem cupInputWeight (x : D.bar.cycles p) : Weight g p (symbol x) :=
  fun w => symbol_grade x (word_grade g w)

private theorem nativeCupClosed (x : D.bar.cycles p) (y : D.bar.cycles q) :
    defect D (p+q+1) (auditTensorCup D (q+1) (symbol x) (symbol y)) = 0 := by
  rw [audit_ordered_defect_cup D (cupInputWeight D x) (cupInputWeight D y),
    symbol_closed x,symbol_closed y]
  simp only [auditTensorCup,LinearMap.zero_comp,conv_zero_left,conv_zero_right,smul_zero,add_zero]

private theorem nativeCupCycleExists (x : D.bar.cycles p) (y : D.bar.cycles q) :
    ∃ z : D.bar.cycles (p+q+1), symbol z = auditTensorCup D (q+1) (symbol x) (symbol y) :=
  Splice.cycle_of_defect (D:=D)
    (audit_tensor_cup_weight D (cupInputWeight D x) (cupInputWeight D y))
    (nativeCupClosed D x y)

def auditNativeCupCycle (x : D.bar.cycles p) (y : D.bar.cycles q) :
    D.bar.cycles (p+q+1) := (nativeCupCycleExists D x y).choose

theorem audit_native_cup_cycle_symbol (x : D.bar.cycles p) (y : D.bar.cycles q) :
    symbol (auditNativeCupCycle D x y) = auditTensorCup D (q+1) (symbol x) (symbol y) :=
  (nativeCupCycleExists D x y).choose_spec

private theorem nativeSymbolSub (x y : D.bar.cycles p) :
    symbol (x-y) = symbol x - symbol y := by
  change corestrict.comp (x.val-y.val) = corestrict.comp x.val - corestrict.comp y.val
  rw [LinearMap.comp_sub]

private theorem nativeDifferenceExact (x x' : D.bar.cycles p)
    (h : D.bar.cls p x = D.bar.cls p x') : symbol x - symbol x' ∈ exacts D p := by
  rw [← nativeSymbolSub D]
  apply (symbol_exact (D:=D) (x-x')).mpr
  exact (map_sub (D.bar.cls p) x x').trans (sub_eq_zero.mpr h)

theorem audit_native_cup_class_eq (x x' : D.bar.cycles p) (y y' : D.bar.cycles q)
    (hx : D.bar.cls p x = D.bar.cls p x') (hy : D.bar.cls q y = D.bar.cls q y') :
    D.bar.cls (p+q+1) (auditNativeCupCycle D x y) =
      D.bar.cls (p+q+1) (auditNativeCupCycle D x' y') := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (symbol_exact (D:=D) _).mp
  rw [nativeSymbolSub D,audit_native_cup_cycle_symbol D,audit_native_cup_cycle_symbol D]
  exact audit_cup_exact_difference D (nativeDifferenceExact D x x' hx)
    (nativeDifferenceExact D y y' hy) (cupInputWeight D x') (symbol_closed x')
    (cupInputWeight D y) (symbol_closed y)

def auditNativeHHCup (p q : ℤ) :
    D.bar.HH p → D.bar.HH q → D.bar.HH (p+q+1) :=
  Quotient.lift₂ (fun x y => D.bar.cls (p+q+1) (auditNativeCupCycle D x y)) (by
    intro x y u v e f
    exact audit_native_cup_class_eq D x u y v (Quotient.sound e) (Quotient.sound f))

theorem audit_native_hh_cup_mk (x : D.bar.cycles p) (y : D.bar.cycles q) :
    auditNativeHHCup D p q (D.bar.cls p x) (D.bar.cls q y) =
      D.bar.cls (p+q+1) (auditNativeCupCycle D x y) := rfl

private theorem cupHZeroIndex : (-1 : ℤ) + (-1) + 1 = -1 := by decide

def auditNativeHZeroCup (x y : D.bar.HH (-1)) : D.bar.HH (-1) :=
  cast (congrArg (fun j : ℤ => D.bar.HH j) cupHZeroIndex)
    (auditNativeHHCup D (-1) (-1) x y)

def auditNativeHZeroCycle (x y : D.bar.cycles (-1)) : D.bar.cycles (-1) :=
  cast (congrArg (fun j : ℤ => ↥(D.bar.cycles j)) cupHZeroIndex)
    (auditNativeCupCycle D (p:=(-1)) (q:=(-1)) x y)

private theorem nativeClassIndex {i j : ℤ} (e : i=j) (x : D.bar.cycles i) :
    cast (congrArg (fun n : ℤ => D.bar.HH n) e) (D.bar.cls i x) =
      D.bar.cls j (cast (congrArg (fun n : ℤ => ↥(D.bar.cycles n)) e) x) := by
  subst j
  rfl

theorem audit_native_hzero_cup_mk (x y : D.bar.cycles (-1)) :
    auditNativeHZeroCup D (D.bar.cls (-1) x) (D.bar.cls (-1) y) =
      D.bar.cls (-1) (auditNativeHZeroCycle D x y) := by
  let toZero : D.bar.HH ((-1 : ℤ) + (-1) + 1) → D.bar.HH (-1) :=
    cast (congrArg (fun j : ℤ => D.bar.HH j) cupHZeroIndex)
  exact (congrArg toZero (audit_native_hh_cup_mk D (p:=(-1)) (q:=(-1)) x y)).trans
    (nativeClassIndex D cupHZeroIndex (auditNativeCupCycle D (p:=(-1)) (q:=(-1)) x y))

/-- Equality of products is determined by the same true representatives.
This proves uniqueness, not that another panel maps these classes. -/
theorem audit_native_hzero_cup_unique
    (μ : D.bar.HH (-1) → D.bar.HH (-1) → D.bar.HH (-1))
    (hμ : ∀ x y : D.bar.cycles (-1),
      μ (D.bar.cls (-1) x) (D.bar.cls (-1) y) =
        D.bar.cls (-1) (auditNativeHZeroCycle D x y)) :
    μ = auditNativeHZeroCup D := by
  funext x y
  obtain ⟨a,rfl⟩ := D.bar.cls_surjective (-1) x
  obtain ⟨b,rfl⟩ := D.bar.cls_surjective (-1) y
  exact (hμ a b).trans (audit_native_hzero_cup_mk D a b).symm

#print axioms auditNativeCupCycle
#print axioms audit_native_cup_cycle_symbol
#print axioms audit_native_cup_class_eq
#print axioms auditNativeHHCup
#print axioms audit_native_hh_cup_mk
#print axioms audit_native_hzero_cup_mk
#print axioms audit_native_hzero_cup_unique
end HigherReconstruction.Characteristic.DiagonalBar.NativeCup
end
