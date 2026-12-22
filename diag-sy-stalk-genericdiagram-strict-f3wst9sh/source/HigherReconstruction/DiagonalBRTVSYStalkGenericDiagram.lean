import HigherReconstruction.DiagonalBRTVSYStalkGenericTransition

/-!
# The actual signed stalk diagrams in degrees -1, 0, and 1

The rows and successor maps are exactly the verified normalized
transition objects. Iteration gives the actual naturality data
needed by module direct limits, without assuming any injectivity.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericDiagram

universe u
variable (k : Type u) [Field k]

section Iterate

variable {U V : ℕ → Type u}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

def along (step : ∀ i, U i →ₗ[k] U (i+1)) {i j : ℕ} (h : i ≤ j) (x : U i) : U j :=
  Nat.leRecOn (C:=U) h (fun {n} y => step n y) x

theorem along_self (step : ∀ i, U i →ₗ[k] U (i+1)) (i : ℕ) (x : U i) :
    along k step (Nat.le_refl i) x = x :=
  Nat.leRecOn_self (C:=U) x

theorem along_succ (step : ∀ i, U i →ₗ[k] U (i+1)) {i j : ℕ} (h : i ≤ j) (x : U i) :
    along k step (Nat.le.step h) x = step j (along k step h x) :=
  Nat.leRecOn_succ (C:=U) h x

/-- The actual iterates of the chosen successor transition. -/
def rise (step : ∀ i, U i →ₗ[k] U (i+1)) (i j : ℕ) (h : i ≤ j) : U i →ₗ[k] U j where
  toFun := along k step h
  map_add' x y := by
    induction h with
    | refl => simp only [along_self]
    | step h ih => simp only [along_succ k step h, ih, map_add]
  map_smul' a x := by
    change along k step h (a • x) = a • along k step h x
    induction h with
    | refl => simp only [along_self]
    | step h ih => simp only [along_succ k step h, ih, map_smul]

theorem rise_apply (step : ∀ i, U i →ₗ[k] U (i+1)) {i j : ℕ} (h : i ≤ j) (x : U i) :
    rise k step i j h x = along k step h x := rfl

theorem rise_comp (step : ∀ i, U i →ₗ[k] U (i+1)) {i j l : ℕ}
    (h : i ≤ j) (s : j ≤ l) (x : U i) :
    rise k step j l s (rise k step i j h x) = rise k step i l (h.trans s) x :=
  (Nat.leRecOn_trans (C:=U) h s (next:=fun {n} y => step n y) x).symm

theorem natural_iterates (stepU : ∀ i, U i →ₗ[k] U (i+1))
    (stepV : ∀ i, V i →ₗ[k] V (i+1)) (d : ∀ i, U i →ₗ[k] V i)
    (hStep : ∀ i, (d (i+1)).comp (stepU i) = (stepV i).comp (d i))
    (i j : ℕ) (h : i ≤ j) :
    (d j).comp (rise k stepU i j h) = (rise k stepV i j h).comp (d i) := by
  apply LinearMap.ext
  intro x
  change d j (along k stepU h x) = along k stepV h (d i x)
  induction h with
  | refl => simp only [along_self]
  | step h ih =>
      rw [along_succ k stepU h, along_succ k stepV h, ← ih]
      exact LinearMap.congr_fun (hStep _) (along k stepU h x)

end Iterate

variable {R : Type u} [CommRing R] [Algebra k R]
variable (M N : Coh R)

abbrev MinusRows : ℕ → Type u
  | 0 => GenericTransition.MinusStart k
  | p+1 => GenericRaw.RowAt k M N p (p+1)

instance minusRowsGroup (p : ℕ) : AddCommGroup (MinusRows k M N p) := by
  cases p with
  | zero => exact inferInstanceAs (AddCommGroup (GenericTransition.MinusStart k))
  | succ p => exact inferInstanceAs (AddCommGroup (GenericRaw.RowAt k M N p (p+1)))

instance minusRowsModule (p : ℕ) : Module k (MinusRows k M N p) := by
  cases p with
  | zero => exact inferInstanceAs (Module k (GenericTransition.MinusStart k))
  | succ p => exact inferInstanceAs (Module k (GenericRaw.RowAt k M N p (p+1)))

abbrev ZeroRows (p : ℕ) := GenericRaw.RowAt k M N p p
abbrev PlusRows (p : ℕ) := GenericRaw.RowAt k M N (p+1) p

def shiftMinus : ∀ p, MinusRows k M N p →ₗ[k] MinusRows k M N (p+1)
  | 0 => GenericTransition.shiftMinusStart k M
  | p+1 => GenericTransition.shiftMinus k M p

def shiftZero (p : ℕ) : ZeroRows k M N p →ₗ[k] ZeroRows k M N (p+1) :=
  GenericTransition.shiftZero k M p

def shiftPlus (p : ℕ) : PlusRows k M N p →ₗ[k] PlusRows k M N (p+1) :=
  GenericTransition.shiftPlus k M p

def incoming : ∀ p, MinusRows k M N p →ₗ[k] ZeroRows k M N p
  | 0 => GenericTransition.dMinusStart k M
  | p+1 => GenericTransition.dMinus k M p

def outgoing (p : ℕ) : ZeroRows k M N p →ₗ[k] PlusRows k M N p :=
  GenericTransition.dZero k M p

/-- The negative-degree edge includes the literal zero start. -/
theorem incoming_natural (i j : ℕ) (h : i ≤ j) :
    (incoming k M N j).comp (rise k (shiftMinus k M N) i j h) =
      (rise k (shiftZero k M N) i j h).comp (incoming k M N i) := by
  apply natural_iterates
  intro p
  cases p with
  | zero => exact GenericTransition.degree_minus_start_square k M
  | succ p => exact GenericTransition.degree_minus_square k M p

theorem outgoing_natural (i j : ℕ) (h : i ≤ j) :
    (outgoing k M N j).comp (rise k (shiftZero k M N) i j h) =
      (rise k (shiftPlus k M N) i j h).comp (outgoing k M N i) := by
  apply natural_iterates
  exact GenericTransition.degree_zero_square k M

#print axioms rise_comp
#print axioms natural_iterates
#print axioms incoming_natural
#print axioms outgoing_natural

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericDiagram
end
