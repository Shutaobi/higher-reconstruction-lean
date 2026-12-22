import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

/-! Read the actual ordered ARRTW doubled interior back into the
original positive-affine configuration. These are the same labels
and the same chamber, not a complex-affine or permutation quotient.
The inverse discards only the lower conjugate labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def CF31ARRTWOriginalOpenDouble31 (b n : ℕ) :=
  {z : CFDoubleLabels31 b n → ℝ × ℝ //
    Function.Injective z ∧
    (∀ i : Fin (b+1), 0 < (z (.inl i)).2) ∧
    (∀ i : Fin (b+1), z (.inr (.inl i)) = bar (z (.inl i))) ∧
    (∀ j : Fin n, (z (.inr (.inr j))).2 = 0) ∧
    StrictMono (fun j : Fin n => (z (.inr (.inr j))).1)}

def cf31ARRTWOriginalOpenDouble_toConfig31 (z : CF31ARRTWOriginalOpenDouble31 b n) :
    CFConfPlus31 ℝ b n where
  air i := z.val (.inl i)
  real j := (z.val (.inr (.inr j))).1
  positive := z.property.2.1
  distinct := fun _ _ e => Sum.inl.inj (z.property.1 e)
  ordered := z.property.2.2.2.2

theorem cf31ARRTWOriginalOpenDouble_fromConfig31 (U : CFConfPlus31 ℝ b n) :
    ∃ z : CF31ARRTWOriginalOpenDouble31 b n, z.val = cf31DoubleOpenPoint U := by
  exact ⟨⟨cf31DoubleOpenPoint U,cf31DoubleOpenPoint_injective U,U.positive,
    fun _ => rfl,fun _ => rfl,U.ordered⟩,rfl⟩

theorem cf31ARRTWOriginalOpenDouble_roundtrip31 (z : CF31ARRTWOriginalOpenDouble31 b n) :
    cf31DoubleOpenPoint (cf31ARRTWOriginalOpenDouble_toConfig31 z) = z.val := by
  funext i
  rcases i with i | (i | i)
  · rfl
  · exact (z.property.2.2.1 i).symm
  · apply Prod.ext
    · rfl
    · exact (z.property.2.2.2.1 i).symm

/-- The actual raw representative used in the nested-graft
coordinates has a native original orbit. Its orbit class never
remembers an extra reflected, rotated, or permuted label. -/
theorem cf31ARRTWOriginalOpenDouble_configUnique31 (z : CF31ARRTWOriginalOpenDouble31 b n)
    (U : CFConfPlus31 ℝ b n) (e : cf31DoubleOpenPoint U = z.val) :
    U = cf31ARRTWOriginalOpenDouble_toConfig31 z := by
  apply CFConfPlus31.ext
  · funext i
    exact congrFun e (.inl i)
  · funext j
    exact congrArg (fun p : ℝ × ℝ => p.1) (congrFun e (.inr (.inr j)))

#print axioms cf31ARRTWOriginalOpenDouble_fromConfig31
#print axioms cf31ARRTWOriginalOpenDouble_roundtrip31
#print axioms cf31ARRTWOriginalOpenDouble_configUnique31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
