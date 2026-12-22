import HigherReconstruction.OddRoofDiscScalar
/-! The full coefficient grading of the Laurent polyvectors. There is
one Euler label (none); it raises arity but does not raise exterior
degree on the input algebra. A homogeneous cochain only has one Laurent
power in each exterior coordinate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


def deg (s : Finset (Option I)) (r : ℤ) : ℤ := 2*r + (s.card : ℤ) - 1

def Grade (d : ℤ) (p : Poly k I) : Prop :=
  ∀ s r, (p s) r ≠ 0 → deg s r = d

def projection (s : Finset (Option I)) (r : ℤ) : Poly k I →ₗ[k] MvPowerSeries I k :=
  (Finsupp.lapply r).comp (LinearMap.proj s)

@[simp] theorem project_apply (s : Finset (Option I)) (r : ℤ) (p : Poly k I) :
    projection s r p = (p s) r := rfl

abbrev H : Poly k I →ₗ[k] MvPowerSeries I k := projection ∅ 1
abbrev A (j : I) : Poly k I →ₗ[k] MvPowerSeries I k := projection {some j} 0
abbrev B : Poly k I →ₗ[k] MvPowerSeries I k := - projection {none} 0

variable {d : ℤ} {p : Poly k I}

theorem Grade.only (hp : Grade d p) (s : Finset (Option I)) (r : ℤ) (hd : deg s r = d) :
    p s = mon r ((p s) r) := by
  apply Finsupp.ext
  intro i
  change (p s) i = (Finsupp.single r ((p s) r)) i
  by_cases hi : i = r
  · simp [hi]
  rw [Finsupp.single_eq_of_ne hi]
  by_contra h
  have := hp s i h
  unfold deg at this hd
  omega

theorem Grade.parity (hp : Grade d p) (s : Finset (Option I)) (h : p s ≠ 0) :
    (s.card : ℤ) % 2 = (d+1) % 2 := by
  by_contra hbad
  apply h
  apply Finsupp.ext
  intro i
  change (p s) i = 0
  by_contra hi
  have := hp s i hi
  unfold deg at this
  omega

theorem Grade.singleton (hp : Grade 1 p) (j : Option I) : p {j} = 0 := by
  by_contra h
  have := hp.parity {j} h
  simp at this

theorem Grade.head (hp : Grade 1 p) : p ∅ = mon 1 (H p) := hp.only ∅ 1 (by simp [deg])

theorem Grade.vector (hp : Grade 0 p) (j : I) : p {some j} = mon 0 (A j p) :=
  hp.only {some j} 0 (by simp [deg])

theorem Grade.euler (hp : Grade 0 p) : p {none} = -(mon 0 (B p)) := by
  change p {none} = - (Finsupp.lsingle 0 : MvPowerSeries I k →ₗ[k] La k I) (-((p {none}) 0))
  rw [map_neg,neg_neg]
  exact hp.only {none} 0 (by simp [deg])

variable [DecidableEq I]
def eta (s : Finset (Option I)) : ℤ := if none ∈ s then 1 else 0
def theta (s : Finset (Option I)) : ℤ := (s.card : ℤ) - eta s
def arity (s : Finset (Option I)) (n : ℕ) : ℤ := (n : ℤ) + eta s
def exteriorChange (s : Finset (Option I)) (n : ℕ) : ℤ := theta s - n
def weight (W : ℕ) (s : Finset (Option I)) (r : ℤ) (n : ℕ) : ℤ :=
  ((W : ℤ)-1)*((n : ℤ)-theta s) - 2*(W : ℤ)*r

theorem convention (W : ℕ) (s : Finset (Option I)) (r : ℤ) (n : ℕ) :
    weight W s r n = (W : ℤ) * (arity s n - 1 - deg s r) + exteriorChange s n := by
  unfold weight arity deg exteriorChange theta
  ring

def Tail (W : ℕ) (cut : ℤ) (p : Poly k I) : Prop :=
  ∀ s r e, coeff e ((p s) r) ≠ 0 → cut ≤ weight W s r e.degree

variable {W : ℕ} {c : ℤ} {e : I →₀ ℕ}

theorem Tail.scalar (hp : Tail W c p) (h : coeff e (H p) ≠ 0) :
    c ≤ ((W : ℤ)-1)*(e.degree : ℤ)-2*(W : ℤ) := by
  simpa [weight, theta, eta] using hp ∅ 1 e h

theorem Tail.vector (hp : Tail W c p) (j : I) (h : coeff e (A j p) ≠ 0) :
    c ≤ ((W : ℤ)-1)*((e.degree : ℤ)-1) := by
  simpa [weight, theta, eta] using hp {some j} 0 e h

theorem Tail.euler (hp : Tail W c p) (h : coeff e (B p) ≠ 0) :
    c ≤ ((W : ℤ)-1)*(e.degree : ℤ) := by
  change coeff e (-((p {none}) 0)) ≠ 0 at h
  rw [map_neg, neg_ne_zero] at h
  simpa [weight, theta, eta] using hp {none} 0 e h

#print axioms Grade.only
#print axioms Grade.parity
#print axioms Grade.singleton
#print axioms Grade.head
#print axioms Grade.vector
#print axioms Grade.euler
#print axioms convention
#print axioms Tail.scalar
#print axioms Tail.vector
#print axioms Tail.euler
end HigherReconstruction.OddRoof.DiscChart.Weight
