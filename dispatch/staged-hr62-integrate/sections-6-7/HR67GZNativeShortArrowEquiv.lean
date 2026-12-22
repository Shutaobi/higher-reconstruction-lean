import HigherReconstruction.HR67GZOriginalNativeShortSpan

/-! Before deleting a vertex, explicitly read and reconstruct the
positive part of the original degree-zero first path jet. The empty
coordinates vanish and every original forward label is retained. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedQuotient CompletedGinzburg
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

local notation "J₁" => (JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1)

def originalNativeShortEmptyRead : J₁ →ₗ[k] (I → k) :=
  LinearMap.pi fun i => LinearMap.proj (originalNativeShortEmpty q i)

def originalNativeShortForwardRead : J₁ →ₗ[k] (J → k) :=
  LinearMap.pi fun j => LinearMap.proj (originalNativeShortForward q j)

variable [Fintype J]

def originalNativeShortArrowFill : (J → k) →ₗ[k] J₁ where
  toFun f := ∑ j : J, f j • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)
  map_add' f g := by
    change (∑ j : J, (f j + g j) • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)) =
      (∑ j : J, f j • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)) +
        ∑ j : J, g j • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ j : J, (c * f j) • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)) =
      c • ∑ j : J, f j • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _

theorem originalNativeShortArrowFill_empty (f : J → k) (i : I) :
    originalNativeShortArrowFill q f (originalNativeShortEmpty q i) = 0 := by
  change (∑ j : J, f j • (Pi.single (originalNativeShortForward q j) (1 : k) : J₁))
    (originalNativeShortEmpty q i) = 0
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp [originalNativeShortEmpty_ne_forward q i j]

theorem originalNativeShortArrowFill_forward (f : J → k) (j : J) :
    originalNativeShortArrowFill q f (originalNativeShortForward q j) = f j := by
  change (∑ b : J, f b • (Pi.single (originalNativeShortForward q b) (1 : k) : J₁))
    (originalNativeShortForward q j) = f j
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp [smul_eq_mul]
  · intro b _ hb
    have hne : originalNativeShortForward q j ≠ originalNativeShortForward q b :=
      fun h => hb ((originalNativeShortForward_injective q) h).symm
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem originalNativeShortArrowFill_single (j : J) :
    originalNativeShortArrowFill q (Pi.single j (1 : k)) =
      (Pi.single (originalNativeShortForward q j) (1 : k) : J₁) := by
  change (∑ b : J, (Pi.single j (1 : k) : J → k) b •
    (Pi.single (originalNativeShortForward q b) (1 : k) : J₁)) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Pi.single_eq_same, one_smul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]

def originalNativeShortArrowEquiv :
    ↥(LinearMap.ker (originalNativeShortEmptyRead (k:=k) q)) ≃ₗ[k] (J → k) where
  toFun z := originalNativeShortForwardRead q z.val
  invFun f := ⟨originalNativeShortArrowFill q f, LinearMap.mem_ker.mpr
    (funext fun i => originalNativeShortArrowFill_empty q f i)⟩
  left_inv z := by
    apply Subtype.ext
    exact (originalNativeShort_positive_span q z.val
      (fun i => congrFun (LinearMap.mem_ker.mp z.property) i)).symm
  right_inv f := funext fun j => originalNativeShortArrowFill_forward q f j
  map_add' z w := map_add (originalNativeShortForwardRead q) z.val w.val
  map_smul' c z := map_smul (originalNativeShortForwardRead q) c z.val

theorem originalNativeShortArrowEquiv_read
    (z : ↥(LinearMap.ker (originalNativeShortEmptyRead (k:=k) q))) (j : J) :
    originalNativeShortArrowEquiv q z j = z.val (originalNativeShortForward q j) := rfl

theorem originalNativeShortArrowEquiv_inverse (f : J → k) :
    ((originalNativeShortArrowEquiv q).symm f).val = originalNativeShortArrowFill q f := rfl

#print axioms originalNativeShortArrowFill_single
#print axioms originalNativeShortArrowEquiv_read
#print axioms originalNativeShortArrowEquiv_inverse
end HigherReconstruction.PCDual.GZ.Literal
end
