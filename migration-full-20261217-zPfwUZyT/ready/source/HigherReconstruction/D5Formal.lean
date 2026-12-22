import HigherReconstruction.D5Contact
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Lifting the D₅ dual certificates to the genuine formal-series ring

The only hand-written partial derivative is the usual coefficient formula
(nᵢ+1)[xⁿ⁺ᵉⁱ]. The contact ideal is an actual ideal of Mathlib's
`MvPowerSeries`, with arbitrary series multipliers. The cutoff is a
second ideal, not an imposed bound on the degree of the multipliers.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal

inductive V where
  | t | y | z | x
  deriving DecidableEq

open V
open MvPowerSeries (monomial C)

abbrev Exp := V →₀ ℕ
abbrev S (K : Type*) := MvPowerSeries V K

def exponent (i : Ix) : Exp :=
  Finsupp.single t i.t + Finsupp.single y i.y + Finsupp.single z i.z + Finsupp.single x i.x

def readExp (n : Exp) : Ix := ⟨n t, n y, n z, n x⟩

@[simp] theorem read_exponent (i : Ix) : readExp (exponent i) = i := by
  simp [readExp, exponent]

@[simp] theorem exponent_read (n : Exp) : exponent (readExp n) = n := by
  ext v; cases v <;> simp [readExp, exponent]

theorem le_exponent (i j : Ix) : exponent i ≤ exponent j ↔ divides i j = true := by
  rw [Finsupp.le_def]
  simp only [divides, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    simpa [exponent] using And.intro (And.intro
      (And.intro (h x) (h z)) (h y)) (h t)
  · rintro ⟨⟨⟨hx,hz⟩,hy⟩,ht⟩ v
    cases v <;> simp [exponent, hx, hy, hz, ht]

theorem exponent_minus (i j : Ix) : exponent (minus i j) = exponent i - exponent j := by
  ext v; cases v <;> simp [minus, exponent, Finsupp.tsub_apply]

theorem exponent_origin (i : Ix) : exponent i = 0 ↔ i = origin := by
  constructor
  · intro h; have hh := congrArg readExp h; rw [read_exponent] at hh; exact hh
  · rintro rfl; simp [origin, exponent]

def wt (n : Exp) : ℕ := weight (readExp n)

theorem wt_add (m n : Exp) : wt (m+n) = wt m + wt n := by
  simp [wt, weight, readExp]
  omega

variable {K : Type*} [Field K]

/-- Formal series of weight at least j. -/
def W (j : ℕ) : Ideal (S K) where
  carrier := {f | ∀ n : Exp, wt n < j → MvPowerSeries.coeff n f = 0}
  add_mem' := by
    intro a b ha hb n hn
    rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' := by intro n _; exact map_zero _
  smul_mem' := by
    intro a b hb n hn
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨m,k⟩ hk
    have he : m+k=n := Finset.mem_antidiagonal.mp hk
    rw [← he, wt_add] at hn
    exact mul_eq_zero_of_right _ (hb k (by omega))

def native : Poly → S K
  | [] => 0
  | (i,a) :: p => monomial (exponent i) (a : K) + native p

def table (f : S K) : Series K := fun i => MvPowerSeries.coeff (exponent i) f

theorem table_mul (p : Poly) (f : S K) (i : Ix) :
    table (native p * f) i = times p (table f) i := by
  induction p with
  | nil => simp [table, native, times]
  | cons q p ih =>
    rcases q with ⟨j,a⟩
    rw [native, add_mul, table, map_add, MvPowerSeries.coeff_monomial_mul, times]
    simp only [table] at ih ⊢
    simp only [le_exponent, ih, exponent_minus]

theorem table_native (p : Poly) : table (native p : S K) = coeff p := by
  have h : table (1 : S K) = unitSeries := by
    funext i
    simp only [table, unitSeries, MvPowerSeries.coeff_one, exponent_origin]
  funext i
  simpa only [mul_one, h, coeff] using table_mul p (1 : S K) i

/-- Formal partial derivative, defined on all series. -/
def deriv (v : V) (f : S K) : S K :=
  fun n => ((n v + 1 : ℕ) : K) *
    MvPowerSeries.coeff (n + Finsupp.single v 1) f

theorem coeff_deriv (v : V) (f : S K) (n : Exp) :
    MvPowerSeries.coeff n (deriv v f) =
    ((n v + 1 : ℕ) : K) * MvPowerSeries.coeff (n + Finsupp.single v 1) f := rfl

theorem deriv_add (v : V) (f g : S K) : deriv v (f + g) = deriv v f + deriv v g := by
  ext n
  rw [coeff_deriv, map_add, map_add, coeff_deriv, coeff_deriv, mul_add]

theorem deriv_scalar (v : V) (c : K) (f : S K) :
    deriv v (C c * f) = C c * deriv v f := by
  ext n
  rw [coeff_deriv, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
    coeff_deriv, mul_left_comm]

theorem deriv_monomial (v : V) (m : Exp) (a : K) :
    deriv v (monomial m a) =
      if Finsupp.single v 1 ≤ m then
        monomial (m - Finsupp.single v 1) ((m v : K) * a)
      else 0 := by
  ext n
  rw [coeff_deriv, MvPowerSeries.coeff_monomial]
  by_cases hm : Finsupp.single v 1 ≤ m
  · simp only [if_pos hm, MvPowerSeries.coeff_monomial, eq_tsub_iff_add_eq_of_le hm]
    split
    · next he =>
      subst m
      simp [Finsupp.add_apply]
    · simp
  · have hne : n + Finsupp.single v 1 ≠ m := by
      rintro rfl; exact hm le_add_self
    rw [if_neg hm, if_neg hne, mul_zero, map_zero]

def dir : V → Ix
  | t => dt
  | y => dy
  | z => dz
  | x => dx

theorem exponent_dir (v : V) : exponent (dir v) = Finsupp.single v 1 := by
  cases v <;> simp [dir, dt, dy, dz, dx, exponent]

theorem dot_dir (v : V) (i : Ix) :
    (dir v).t*i.t + (dir v).y*i.y + (dir v).z*i.z + (dir v).x*i.x = exponent i v := by
  cases v <;> simp [dir, dt, dy, dz, dx, exponent]

theorem deriv_native (v : V) (p : Poly) :
    deriv v (native p : S K) = native (partialD (dir v) p) := by
  induction p with
  | nil =>
    ext n; rw [coeff_deriv]; simp [native, partialD]
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    rw [native, deriv_add, ih, deriv_monomial, ← exponent_dir]
    simp only [le_exponent]
    cases h : divides (dir v) i <;>
      simp only [partialD, List.filterMap_cons, h, dot_dir] <;>
      simp [native, exponent_minus, mul_comm]

def normal (d : ℕ) (p : Poly) : S K :=
  C ((N : K)⁻¹ ^ d) * native p

theorem table_normal (d : ℕ) (p : Poly) : table (normal d p : S K) = scaled d p := by
  funext i
  rw [normal, table, MvPowerSeries.coeff_C_mul]
  change (N : K)⁻¹ ^ d * table (native p) i = _
  rw [table_native]; rfl

def contactIdeal (f : S K) : Ideal (S K) :=
  Ideal.span {f, deriv t f, deriv y f, deriv z f, deriv x f}

theorem form_contact {a f : S K} (ha : a ∈ contactIdeal f) :
    ∃ u b c d e : S K, a = u*f + (b*deriv t f + (c*deriv y f +
      (d*deriv z f + e*deriv x f))) := by
  obtain ⟨u,z₁,h₁,rfl⟩ := Ideal.mem_span_insert.mp ha
  obtain ⟨b,z₂,h₂,rfl⟩ := Ideal.mem_span_insert.mp h₁
  obtain ⟨c,z₃,h₃,rfl⟩ := Ideal.mem_span_insert.mp h₂
  obtain ⟨d,z₄,h₄,rfl⟩ := Ideal.mem_span_insert.mp h₃
  obtain ⟨e,rfl⟩ := Ideal.mem_span_singleton'.mp h₄
  exact ⟨u,b,c,d,e,rfl⟩

theorem coeff_normal_mul (p : Poly) (k : K) (a : S K) (i : Ix) :
    MvPowerSeries.coeff (exponent i) (a * (C k * native p)) =
      k * times p (table a) i := by
  rw [mul_comm a, mul_assoc, MvPowerSeries.coeff_C_mul, ← table_mul]; rfl

theorem to_table {p : Poly} {d : ℕ} {f : S K}
    (hf : f ∈ contactIdeal (normal d p) ⊔ W 23) :
    InContact p ((N : K)⁻¹ ^ d) (table f) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨u,c,e,g,r,rfl⟩ := form_contact ha
  refine ⟨table u,table c,table e,table g,table r,?_⟩
  intro i hi
  have hb' : MvPowerSeries.coeff (exponent i) b = 0 := hb _ (by simpa [wt] using hi)
  simp only [table, map_add, hb', normal, deriv_scalar, deriv_native, coeff_normal_mul, dir]
  ring

def H : S K := normal 8 equation
def Hstar : S K := normal 8 initial
def H₁ : S K := normal 8 nextPart
def δ : S K := normal 11 delta

variable [CharZero K]

theorem delta_not_mem : (δ : S K) ∉ contactIdeal H ⊔ W 23 := by
  intro h
  apply delta_nonmember (K := K)
  simpa only [δ, table_normal] using to_table (p := equation) (d := 8) h

theorem h1_not_mem_mod : (H₁ : S K) ∉ contactIdeal Hstar ⊔ W 23 := by
  intro h
  apply h1_nonmember (K := K)
  simpa only [H₁, table_normal] using to_table (p := initial) (d := 8) h

theorem h1_not_mem : (H₁ : S K) ∉ contactIdeal Hstar := by
  intro h
  exact h1_not_mem_mod (K := K) (Ideal.mem_sup_left h)

theorem obstructions :
    (δ : S K) ∉ contactIdeal H ⊔ W 23 ∧ (H₁ : S K) ∉ contactIdeal Hstar :=
  ⟨delta_not_mem, h1_not_mem⟩

end HigherReconstruction.D5Contact.Formal
