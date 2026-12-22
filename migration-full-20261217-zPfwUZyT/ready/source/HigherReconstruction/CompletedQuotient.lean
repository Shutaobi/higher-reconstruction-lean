import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel

/-!
# Completed deletion: the first-visit homotopy and its infinite correction

Section 6, Lemma `lem:completed-deletion`.  A skeleton is a path with the h's
erased, and with each visit to the deleted vertex marked. At each visit,
record the multiplicity of h, *including zero*. We work with coefficients
of the resulting words, not with the free finite-support span. Thus no
extension from polynomials by an unstated continuity argument is needed.

Indices use *negative* cohomological degree as a natural number.
-/

namespace HigherReconstruction.CompletedQuotient

universe u v

variable {R : Type u} [CommRing R]
variable {B : Type v}

section FirstBlock

/-- Koszul sign of a prefix of cohomological degree −r. -/
def signAct {M : Type*} [Neg M] (r : ℕ) (x : M) : M :=
  if r % 2 = 0 then x else -x

def row (x : ℕ × B → R) (m : ℕ) : B → R := fun b => x (m,b)

@[simp] theorem row_zero (m : ℕ) : row (0 : ℕ × B → R) m = 0 := rfl
@[simp] theorem row_add (x y : ℕ × B → R) (m : ℕ) :
    row (x + y) m = row x m + row y m := rfl
@[simp] theorem row_smul (x : ℕ × B → R) (c : R) (m : ℕ) :
    row (c • x) m = c • row x m := rfl

omit [CommRing R] in
theorem by_rows {x y : ℕ × B → R} (h : ∀ m, row x m = row y m) : x = y := by
  funext ⟨m,b⟩
  exact congrFun (h m) b

/-- At *output* multiplicity m the incoming first-block term comes from
m+1 copies of h and is present exactly when m is even. The suffix
differential t acquires the additional sign (−1)^m. -/
def firstD (r : ℕ) (t : Module.End R (B → R)) : Module.End R (ℕ × B → R) where
  toFun x := fun ⟨m,b⟩ =>
    (signAct r (if m % 2 = 0 then row x (m+1) + t (row x m) else -t (row x m))) b
  map_add' x y := by
    apply by_rows
    intro m
    change signAct r (if m % 2 = 0 then row (x+y) (m+1) + t (row (x+y) m)
      else -t (row (x+y) m)) = signAct r (if m % 2 = 0 then row x (m+1) + t (row x m)
      else -t (row x m)) + signAct r (if m % 2 = 0 then row y (m+1) + t (row y m)
      else -t (row y m))
    by_cases hm : m % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp [signAct, hm, hr] <;> abel
  map_smul' c x := by
    apply by_rows
    intro m
    change signAct r (if m % 2 = 0 then row (c • x) (m+1) + t (row (c • x) m)
      else -t (row (c • x) m)) = c • signAct r (if m % 2 = 0
      then row x (m+1) + t (row x m) else -t (row x m))
    by_cases hm : m % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp [signAct, hm, hr, smul_add]

/-- The manuscript's H₀, written in output coordinates. -/
def firstH (r : ℕ) : Module.End R (ℕ × B → R) where
  toFun x := fun ⟨m,b⟩ =>
    (if m % 2 = 0 then 0 else signAct r (row x (m-1))) b
  map_add' x y := by
    funext ⟨m,b⟩
    by_cases hm : m % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp [signAct, hm, hr, row, add_comm]
  map_smul' c x := by
    funext ⟨m,b⟩
    by_cases hm : m % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp [signAct, hm, hr, row]

theorem row_firstD (r : ℕ) (t : Module.End R (B → R)) (x : ℕ × B → R) (m : ℕ) :
    row (firstD r t x) m =
      signAct r (if m % 2 = 0 then row x (m+1) + t (row x m) else -t (row x m)) :=
  rfl

theorem row_firstH (r : ℕ) (x : ℕ × B → R) (m : ℕ) :
    row (firstH r x) m = if m % 2 = 0 then 0 else signAct r (row x (m-1)) :=
  rfl

theorem firstD_sq (r : ℕ) (t : Module.End R (B → R)) (sq : ∀ x, t (t x) = 0)
    (x : ℕ × B → R) : firstD r t (firstD r t x) = 0 := by
  apply by_rows
  intro m
  by_cases hm : m % 2 = 0
  · have hp : (m+1) % 2 ≠ 0 := by omega
    by_cases hr : r % 2 = 0 <;> simp [row_firstD, signAct, hm, hp, hr, sq]
  · by_cases hr : r % 2 = 0 <;> simp [row_firstD, signAct, hm, hr, sq]

theorem firstH_sq (r : ℕ) (x : ℕ × B → R) : firstH r (firstH r x) = 0 := by
  apply by_rows
  intro m
  by_cases hm : m % 2 = 0
  · simp [row_firstH, hm]
  · have hp : (m-1) % 2 = 0 := by omega
    simp [row_firstH, hm, hp, signAct]

/-- No assumption on t is needed for the cancellation of the two suffix
terms. In particular this proof still holds for arbitrary formal sums. -/
theorem first_contract (r : ℕ) (t : Module.End R (B → R)) (x : ℕ × B → R) :
    firstD r t (firstH r x) + firstH r (firstD r t x) = x := by
  apply by_rows
  intro m
  by_cases hm : m % 2 = 0
  · have hp : (m+1) % 2 ≠ 0 := by omega
    by_cases hr : r % 2 = 0 <;> simp [row_firstD, row_firstH, signAct, hm, hp, hr]
  · have hp : (m-1) % 2 = 0 := by omega
    have back : m-1+1 = m := by omega
    by_cases hr : r % 2 = 0 <;>
      simp [row_firstD, row_firstH, signAct, hm, hp, hr, back]

end FirstBlock

section Words

/-- Alternating contribution of all positions dh=e in a block of length m. -/
def alternating (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => x - alternating x n

theorem alternating_eq (x : R) (m : ℕ) :
    alternating x m = if m % 2 = 0 then 0 else x := by
  induction m with
  | zero => simp [alternating]
  | succ m ih =>
    by_cases hm : m % 2 = 0
    · have hp : (m+1) % 2 ≠ 0 := by omega
      simp [alternating, ih, hm, hp]
    · have hp : (m+1) % 2 = 0 := by omega
      simp [alternating, ih, hm, hp]

/-- A degree +1 differential only depends, at i, on input degree deg i + 1
(negative grading convention). This local formulation also covers degree 0. -/
def LocalD (deg : B → ℕ) (d : Module.End R (B → R)) : Prop :=
  ∀ (x : B → R) (i : B), (∀ j, deg j = deg i + 1 → x j = 0) → d x i = 0

/-- A homogeneous family, in cohomological degree −n. -/
def Pure (deg : B → ℕ) (n : ℕ) (x : B → R) : Prop :=
  ∀ i, deg i ≠ n → x i = 0

theorem LocalD.pure (deg : B → ℕ) {d : Module.End R (B → R)}
    (hd : LocalD deg d) {x : B → R} {n : ℕ} (hx : Pure deg (n+1) x) :
    Pure deg n (d x) := by
  intro i hi
  exact hd x i fun j hj => hx j (by omega)

theorem LocalD.ground (deg : B → ℕ) {d : Module.End R (B → R)}
    (hd : LocalD deg d) {x : B → R} (hx : Pure deg 0 x) : d x = 0 := by
  funext i
  exact hd x i fun j hj => hx j (by omega)

/-- Each entry is the negative degree of the original-arrow segment
immediately preceding a visit to e. The slot counts all h at that visit. -/
def Slots : List ℕ → Type
  | [] => Unit
  | _ :: ds => ℕ × Slots ds

def countH : (ds : List ℕ) → Slots ds → ℕ
  | [], _ => 0
  | _ :: ds, (m,j) => m + countH ds j

/-- Differential on the full product of coefficients for one skeleton,
iterating the signed first-block rule over every visit to e. -/
def blocksD : (ds : List ℕ) → Module.End R (Slots ds → R)
  | [] => 0
  | r :: ds => firstD r (blocksD ds)

theorem blocksD_sq (ds : List ℕ) (x : Slots ds → R) : blocksD ds (blocksD ds x) = 0 := by
  induction ds with
  | nil => rfl
  | cons r ds ih => exact firstD_sq r (blocksD ds) ih x

theorem blocksD_local (ds : List ℕ) : LocalD (countH ds) (blocksD (R:=R) ds) := by
  induction ds with
  | nil => intro _ _ _; rfl
  | cons r ds ih =>
    change LocalD (fun p : ℕ × Slots ds => p.1 + countH ds p.2)
      (firstD (R:=R) r (blocksD ds))
    intro x p hx
    obtain ⟨m,i⟩ := p
    have lead : row x (m+1) i = 0 := hx (m+1,i) (by dsimp; omega)
    have later : blocksD ds (row x m) i = 0 :=
      ih (row x m) i fun j hj => hx (m,j) (by dsimp; omega)
    change row (firstD r (blocksD ds) x) m i = 0
    by_cases hm : m % 2 = 0 <;> by_cases hr : r % 2 = 0 <;>
      simp [row_firstD, signAct, hm, hr, lead, later]

/-- Every index i labels an h-erased path visiting e. Prefix, inter-visit
and terminal degrees are those of the *original* arrows only. Length is
the number of those arrows, independent of all h multiplicities. -/
structure Skeletons (I : Type v) where
  pre : I → ℕ
  rest : I → List ℕ
  finalDeg : I → ℕ
  len : I → ℕ

namespace Skeletons

variable {I : Type v} (s : Skeletons I)

abbrev Word := (i : I) × (ℕ × Slots (s.rest i))
abbrev Series (R : Type u) := s.Word → R

def weight (p : s.Word) : ℕ := s.len p.1

def origDeg (i : I) : ℕ := s.pre i + (s.rest i).sum + s.finalDeg i

def degree (p : s.Word) : ℕ := s.origDeg p.1 + countH (s.pre p.1 :: s.rest p.1) p.2

def coeff (i : I) (x : s.Series R) : ℕ × Slots (s.rest i) → R := fun b => x ⟨i,b⟩

def perPath (f : ∀ i, Module.End R (ℕ × Slots (s.rest i) → R)) :
    Module.End R (s.Series R) where
  toFun x := fun ⟨i,b⟩ => f i (s.coeff i x) b
  map_add' x y := by
    funext ⟨i,b⟩
    exact congrFun (map_add (f i) (s.coeff i x) (s.coeff i y)) b
  map_smul' c x := by
    funext ⟨i,b⟩
    exact congrFun (map_smul (f i) c (s.coeff i x)) b

def D₀ : Module.End R (s.Series R) :=
  s.perPath fun i => firstD (s.pre i) (blocksD (s.rest i))

def H₀ : Module.End R (s.Series R) := s.perPath fun i => firstH (s.pre i)

theorem D₀_sq (x : s.Series R) : s.D₀ (s.D₀ x) = 0 := by
  funext ⟨i,b⟩
  exact congrFun (blocksD_sq (s.pre i :: s.rest i) (s.coeff i x)) b

theorem H₀_sq (x : s.Series R) : s.H₀ (s.H₀ x) = 0 := by
  funext ⟨i,b⟩
  exact congrFun (firstH_sq (s.pre i) (s.coeff i x)) b

theorem contract₀ (x : s.Series R) :
    s.D₀ (s.H₀ x) + s.H₀ (s.D₀ x) = x := by
  funext ⟨i,b⟩
  exact congrFun (first_contract (s.pre i) (blocksD (s.rest i)) (s.coeff i x)) b

theorem D₀_local : LocalD s.degree (s.D₀ (R:=R)) := by
  intro x p hx
  obtain ⟨i,b⟩ := p
  apply blocksD_local (s.pre i :: s.rest i) (s.coeff i x) b
  intro c hc
  apply hx ⟨i,c⟩
  change s.origDeg i + countH (s.pre i :: s.rest i) c =
      s.origDeg i + countH (s.pre i :: s.rest i) b + 1
  rw [hc, Nat.add_assoc]

theorem H₀_pure {x : s.Series R} {n : ℕ} (hx : Pure s.degree n x) :
    Pure s.degree (n+1) (s.H₀ x) := by
  intro p hp
  obtain ⟨i,m,b⟩ := p
  change row (firstH (s.pre i) (s.coeff i x)) m b = 0
  by_cases hm : m % 2 = 0
  · simp [row_firstH, hm]
  · have e : row (s.coeff i x) (m-1) b = 0 := by
      apply hx ⟨i,m-1,b⟩
      change s.origDeg i + (m + countH (s.rest i) b) ≠ n+1 at hp
      change s.origDeg i + (m-1 + countH (s.rest i) b) ≠ n
      omega
    by_cases hr : s.pre i % 2 = 0 <;> simp [row_firstH, hm, signAct, hr, e]

end Skeletons
end Words

section InfiniteInverse

/-- Equality in the truncation retaining lengths strictly below n. -/
def Agree (wt : B → ℕ) (n : ℕ) (x y : B → R) : Prop :=
  ∀ i, wt i < n → x i = y i

/-- A strictly length-increasing map: agreement through length n−1
implies agreement of outputs through length n. -/
def Raises (wt : B → ℕ) (A : Module.End R (B → R)) : Prop :=
  ∀ n x y, Agree wt n x y → Agree wt (n+1) (A x) (A y)

variable (wt : B → ℕ) (A : Module.End R (B → R))

/-- Partial sums of 1 − A + A² − ... with exactly n terms. -/
def partialSum (b : B → R) : ℕ → B → R
  | 0 => 0
  | n + 1 => b - A (partialSum b n)

theorem consistent (hA : Raises wt A) (b : B → R) {n m : ℕ} (hn : n ≤ m) :
    Agree wt n (partialSum A b n) (partialSum A b m) := by
  induction n generalizing m with
  | zero => intro i hi; omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro i hi
      have he := hA n _ _ (ih (m:=m) (by omega)) i hi
      simp only [partialSum, Pi.sub_apply, he]

/-- Inverse limit of the partial sums, computed at each word separately.
Weight can be arbitrarily large even in one fixed cohomological degree. -/
def fullSum (b : B → R) : B → R := fun i => partialSum A b (wt i+1) i

theorem agrees (hA : Raises wt A) (b : B → R) (n : ℕ) :
    Agree wt n (fullSum wt A b) (partialSum A b n) := by
  intro i hi
  exact consistent wt A hA b (n:=wt i+1) (m:=n) (by omega) i (by omega)

theorem solves (hA : Raises wt A) (b : B → R) :
    fullSum wt A b + A (fullSum wt A b) = b := by
  funext i
  have h := hA (wt i) _ _ (agrees wt A hA b (wt i)) i (Nat.lt_succ_self _)
  rw [Pi.add_apply, h]
  change partialSum A b (wt i+1) i + A (partialSum A b (wt i)) i = b i
  rw [partialSum, Pi.sub_apply, sub_add_cancel]

theorem unique (hA : Raises wt A) {x y : B → R} (h : x + A x = y + A y) : x = y := by
  have agree : ∀ n, Agree wt n x y := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      have he := congrFun h i
      rw [Pi.add_apply, Pi.add_apply, hA n _ _ ih i hi] at he
      exact add_right_cancel he
  funext i
  exact agree (wt i+1) i (Nat.lt_succ_self _)

def inverse (hA : Raises wt A) : Module.End R (B → R) where
  toFun := fullSum wt A
  map_add' x y := by
    apply unique wt A hA
    rw [map_add, add_add_add_comm (fullSum wt A x) (fullSum wt A y),
        solves wt A hA, solves wt A hA, solves wt A hA]
  map_smul' c x := by
    apply unique wt A hA
    change fullSum wt A (c • x) + A (fullSum wt A (c • x)) =
      c • fullSum wt A x + A (c • fullSum wt A x)
    rw [solves wt A hA, map_smul, ← smul_add, solves wt A hA]

theorem right_inverse (hA : Raises wt A) (b : B → R) :
    inverse wt A hA b + A (inverse wt A hA b) = b := solves wt A hA b

theorem left_inverse (hA : Raises wt A) (b : B → R) :
    inverse wt A hA (b + A b) = b := by
  apply unique wt A hA
  exact right_inverse wt A hA _

theorem inverse_pure (hA : Raises wt A) (deg : B → ℕ) {n : ℕ} {b : B → R}
    (hdeg : ∀ x, Pure deg n x → Pure deg n (A x)) (hb : Pure deg n b) :
    Pure deg n (inverse wt A hA b) := by
  have each (m : ℕ) : Pure deg n (partialSum A b m) := by
    induction m with
    | zero => intro i _; rfl
    | succ m ih =>
      intro i hi
      rw [partialSum, Pi.sub_apply, hb i hi, hdeg _ ih i hi, sub_zero]
  intro i hi
  exact each (wt i+1) i hi

/-- The inverse is continuous for the length filtration, not merely a
two-sided inverse on finite words. -/
theorem inverse_preserves (hA : Raises wt A) {n : ℕ} {x y : B → R}
    (hxy : Agree wt n x y) :
    Agree wt n (inverse wt A hA x) (inverse wt A hA y) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have lo : Agree wt n x y := fun i hi => hxy i (by omega)
    intro i hi
    have hh := hA n _ _ (ih lo) i hi
    have ex := congrFun (right_inverse wt A hA x) i
    have ey := congrFun (right_inverse wt A hA y) i
    rw [Pi.add_apply, hh, hxy i hi, ← ey, Pi.add_apply] at ex
    exact add_right_cancel ex

end InfiniteInverse

namespace Skeletons

variable {I : Type v} (s : Skeletons I)
variable (δ : Module.End R (s.Series R))

theorem H₀_preserves {n : ℕ} {x y : s.Series R} (h : Agree s.weight n x y) :
    Agree s.weight n (s.H₀ x) (s.H₀ y) := by
  intro p hp
  obtain ⟨i,b⟩ := p
  have he : s.coeff i x = s.coeff i y := by
    funext c
    exact h ⟨i,c⟩ hp
  exact congrFun (congrArg (firstH (s.pre i)) he) b

def totalD : Module.End R (s.Series R) := s.D₀ + δ
def step : Module.End R (s.Series R) := δ.comp s.H₀

theorem decompose (x : s.Series R) : s.totalD δ x = s.D₀ x + δ x := rfl

theorem step_raises (inc : Raises s.weight δ) : Raises s.weight (s.step δ) :=
  fun n _ _ h => inc n _ _ (s.H₀_preserves h)

/-- U⁻¹ for U = 1 + δH₀. -/
def V (inc : Raises s.weight δ) : Module.End R (s.Series R) :=
  inverse s.weight (s.step δ) (s.step_raises δ inc)

/-- The actual corrected contracting homotopy. -/
def H (inc : Raises s.weight δ) : Module.End R (s.Series R) := s.H₀.comp (s.V δ inc)

theorem UV (inc : Raises s.weight δ) (x : s.Series R) :
    s.V δ inc x + δ (s.H₀ (s.V δ inc x)) = x :=
  right_inverse s.weight (s.step δ) (s.step_raises δ inc) x

theorem VU (inc : Raises s.weight δ) (x : s.Series R) :
    s.V δ inc (x + δ (s.H₀ x)) = x :=
  left_inverse s.weight (s.step δ) (s.step_raises δ inc) x

theorem H_pure (inc : Raises s.weight δ) (localδ : LocalD s.degree δ)
    {n : ℕ} {x : s.Series R} (hx : Pure s.degree n x) :
    Pure s.degree (n+1) (s.H δ inc x) := by
  apply s.H₀_pure
  exact inverse_pure s.weight (s.step δ) (s.step_raises δ inc) s.degree
    (fun _ hy => LocalD.pure s.degree localδ (s.H₀_pure hy)) hx

theorem H_preserves (inc : Raises s.weight δ)
    {n : ℕ} {x y : s.Series R} (h : Agree s.weight n x y) :
    Agree s.weight n (s.H δ inc x) (s.H δ inc y) :=
  s.H₀_preserves (inverse_preserves s.weight (s.step δ) (s.step_raises δ inc) h)

theorem H_sq (inc : Raises s.weight δ) (x : s.Series R) :
    s.H δ inc (s.H δ inc x) = 0 := by
  have h := s.VU δ inc (s.H₀ (s.V δ inc x))
  rw [s.H₀_sq, map_zero, add_zero] at h
  change s.H₀ (s.V δ inc (s.H₀ (s.V δ inc x))) = 0
  rw [h, s.H₀_sq]

/-- dU = Ud₀ follows from d²=0; δ²=0 need not be postulated. -/
theorem intertwines (sq : ∀ x, s.totalD δ (s.totalD δ x) = 0) (x : s.Series R) :
    s.totalD δ (x + δ (s.H₀ x)) = s.D₀ x + δ (s.H₀ (s.D₀ x)) := by
  have ann := sq (s.H₀ x)
  rw [s.decompose δ (s.H₀ x), map_add,
      s.decompose δ (s.D₀ (s.H₀ x)), s.D₀_sq, zero_add] at ann
  have split := congrArg δ (s.contract₀ x)
  rw [map_add] at split
  rw [map_add, s.decompose δ x, ← split, ← add_assoc, add_right_comm,
      add_assoc (s.D₀ x), ann, add_zero]

theorem V_commutes (inc : Raises s.weight δ)
    (sq : ∀ x, s.totalD δ (s.totalD δ x) = 0) (x : s.Series R) :
    s.V δ inc (s.totalD δ x) = s.D₀ (s.V δ inc x) := by
  apply unique s.weight (s.step δ) (s.step_raises δ inc)
  exact (s.UV δ inc (s.totalD δ x)).trans
    ((congrArg (s.totalD δ) (s.UV δ inc x)).symm.trans
      (s.intertwines δ sq (s.V δ inc x)))

/-- Contraction identity on the full product of coefficients. -/
theorem contract (inc : Raises s.weight δ)
    (sq : ∀ x, s.totalD δ (s.totalD δ x) = 0) (x : s.Series R) :
    s.totalD δ (s.H δ inc x) + s.H δ inc (s.totalD δ x) = x := by
  change s.totalD δ (s.H₀ (s.V δ inc x)) + s.H₀ (s.V δ inc (s.totalD δ x)) = x
  rw [s.V_commutes δ inc sq, s.decompose, add_right_comm, s.contract₀, s.UV δ inc]

/-- Every homogeneous cycle is the differential of a homogeneous primitive.
The degreewise statement is not inferred from ungraded acyclicity. -/
theorem acyclic (inc : Raises s.weight δ) (localδ : LocalD s.degree δ)
    (sq : ∀ x, s.totalD δ (s.totalD δ x) = 0)
    {n : ℕ} {x : s.Series R} (hx : Pure s.degree n x) (closed : s.totalD δ x = 0) :
    ∃ y, Pure s.degree (n+1) y ∧ s.totalD δ y = x := by
  have h := s.contract δ inc sq x
  rw [closed, map_zero, add_zero] at h
  exact ⟨_, s.H_pure δ inc localδ hx, h⟩

end Skeletons

/-- In degree −n, nonpositivity of the original arrows bounds the total
number of h's, not the total number of original arrows. -/
theorem h_bound {I : Type v} (s : Skeletons I) (p : s.Word) {n : ℕ}
    (hp : s.degree p = n) :
    countH (s.pre p.1 :: s.rest p.1) p.2 ≤ n := by
  unfold Skeletons.degree at hp
  omega

/-- Individual segment bounds and total-length bounds are cofinal
when there are at most n+1 intervening paths. -/
theorem segment_bounds (L : List ℕ) (n m : ℕ) (hlen : L.length ≤ n+1) :
    (L.sum ≤ m → ∀ z ∈ L, z ≤ m) ∧
    ((∀ z ∈ L, z ≤ m) → L.sum ≤ (n+1)*m) := by
  constructor
  · intro h z hz
    clear hlen
    induction L with
    | nil => simp at hz
    | cons a as ih =>
      simp only [List.sum_cons] at h
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · exact ih (by omega) hz'
  · intro h
    apply le_trans _ (Nat.mul_le_mul_right m hlen)
    clear hlen
    induction L with
    | nil => simp
    | cons a as ih =>
      have ha : a ≤ m := h a (by simp)
      have ht := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      rw [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

#print axioms alternating_eq
#print axioms blocksD_sq
#print axioms Skeletons.contract₀
#print axioms right_inverse
#print axioms left_inverse
#print axioms Skeletons.H_preserves
#print axioms Skeletons.H_sq
#print axioms Skeletons.acyclic
#print axioms segment_bounds

end HigherReconstruction.CompletedQuotient
