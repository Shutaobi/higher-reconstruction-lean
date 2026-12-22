import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-!
# Signed transitions of the actual normalized cofaces at every stage

The unsigned identity descends the checked raw equality by pure-word
extensionality, not by assuming a compatible differential. Degrees
minus one, zero and one use the actual negative, positive and negative
left-tensor transfers respectively.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericTransition

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

/-- The actual normalized baseline anticommutes with unsigned tensor insertion. -/
theorem unsigned_anti (n t : ℕ) :
    (GenericTensorDescend.coface k R M (N:=N) (n + 1) (t + 1)).comp
      (GenericRaw.prepend k n t) =
      -((GenericRaw.prepend k (n + 1) t).comp (GenericTensorDescend.coface k R M n t)) := by
  apply LinearMap.ext
  intro g
  change GenericTensorDescend.coface k R M (n + 1) (t + 1) (GenericRaw.prepend k n t g) =
    -(GenericRaw.prepend k (n + 1) t (GenericTensorDescend.coface k R M n t g))
  apply GenericTensorDescend.ext_packed k R M (stage k N (t + 1)) (n + 2)
  intro w x
  refine Fin.consCases
    (P := fun v : Fin (n + 2) → R =>
      GenericTensorDescend.coface k R M (n + 1) (t + 1) (GenericRaw.prepend k n t g)
        (GenericRaw.pack k M (n + 2) v x) =
      (-(GenericRaw.prepend k (n + 1) t (GenericTensorDescend.coface k R M n t g)))
        (GenericRaw.pack k M (n + 2) v x)) ?_ w
  intro r v
  rw [GenericTensorDescend.coface_pure, LinearMap.neg_apply, GenericRaw.pack_cons,
    GenericRaw.prepend_pure, GenericTensorDescend.coface_pure]
  exact GenericRaw.raw_prepend k n t g r v x

/-- Degree-zero transfer is the existing unsigned row transfer. -/
def shiftZero (p : ℕ) :
    GenericRaw.RowAt k M N p p →ₗ[k] GenericRaw.RowAt k M N (p + 1) (p + 1) :=
  transition k p

def shiftPlus (p : ℕ) :
    GenericRaw.RowAt k M N (p + 1) p →ₗ[k] GenericRaw.RowAt k M N (p + 2) (p + 1) :=
  -(GenericRaw.prepend k (p + 1) p)

/-- The argument is the predecessor of the positive target stage. -/
def shiftMinus (m : ℕ) :
    GenericRaw.RowAt k M N m (m + 1) →ₗ[k] GenericRaw.RowAt k M N (m + 1) (m + 2) :=
  -(GenericRaw.prepend k m (m + 1))

def dZero (p : ℕ) :
    GenericRaw.RowAt k M N p p →ₗ[k] GenericRaw.RowAt k M N (p + 1) p :=
  GenericTensorDescend.coface k R M p p

/-- The actual degree-minus-one differential at positive target stage m+1. -/
def dMinus (m : ℕ) :
    GenericRaw.RowAt k M N m (m + 1) →ₗ[k] GenericRaw.RowAt k M N (m + 1) (m + 1) :=
  -(GenericTensorDescend.coface k R M m (m + 1))

/-- The whole q=0 transition square at every target stage p. -/
theorem degree_zero_square (p : ℕ) :
    (dZero k M (N:=N) (p + 1)).comp (shiftZero k M p) =
      (shiftPlus k M p).comp (dZero k M p) := by
  change (GenericTensorDescend.coface k R M (p + 1) (p + 1)).comp
        (GenericRaw.prepend k p p) =
    (-(GenericRaw.prepend k (p + 1) p)).comp (GenericTensorDescend.coface k R M p p)
  rw [LinearMap.neg_comp]
  exact unsigned_anti k M p p

/-- The whole q=-1 transition square from each positive target stage m+1. -/
theorem degree_minus_square (m : ℕ) :
    (dMinus k M (N:=N) (m + 1)).comp (shiftMinus k M m) =
      (shiftZero k M (m + 1)).comp (dMinus k M m) := by
  change (-(GenericTensorDescend.coface k R M (m + 1) (m + 2))).comp
        (-(GenericRaw.prepend k m (m + 1))) =
    (GenericRaw.prepend k (m + 1) (m + 1)).comp (-(GenericTensorDescend.coface k R M m (m + 1)))
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.comp_neg]
  exact unsigned_anti k M m (m + 1)

/-- At p=0,q=-1 the source is the zero k-module, not truncated Nat arity. -/
abbrev MinusStart (K : Type u) := Fin 0 → K

def shiftMinusStart : MinusStart k →ₗ[k] GenericRaw.RowAt k M N 0 1 := 0

def dMinusStart : MinusStart k →ₗ[k] GenericRaw.RowAt k M N 0 0 := 0

theorem degree_minus_start_square :
    (dMinus k M (N:=N) 0).comp (shiftMinusStart k M) =
      (shiftZero k M 0).comp (dMinusStart k M) := by
  rw [shiftMinusStart, dMinusStart, LinearMap.comp_zero, LinearMap.comp_zero]

#print axioms unsigned_anti
#print axioms degree_zero_square
#print axioms degree_minus_square
#print axioms degree_minus_start_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericTransition
end
