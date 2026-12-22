import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import HigherReconstruction.DiagonalCohomology

/-! The first (non-singular) Chen--Wang Yoneda carrier on every native
bounded coherent complex. A suspended letter has degree -1, so arity p,
input degree i and total degree q read in target degree i+q-p.
The termwise raw Theta is the literal arity-zero inclusion. This leaf
does not supply the all-arity differential or composition, the H^0
target category, or an identification with a three-degree stalk window. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedTheta
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (boundaries boundary_at)
open DiagonalClasses (cycles cls cls_eq exacts onCycles onH onH_cls onH_bij)
open BoundedCoh (Homogeneous target)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The shift in the output component, definitionally q at arity zero. -/
def effectiveDegree (q : ℤ) : ℕ → ℤ
  | 0 => q
  | p+1 => q - (Int.ofNat (p+1))

abbrev Carrier (A B : BoundedCoh R) (q : ℤ) :=
  ∀ (p : ℕ) (i : ℤ),
    stage k (A.term i) p →ₗ[k] stage k (B.term (target i (effectiveDegree q p))) 0

variable {A B C : BoundedCoh R}

/-- The full degree-q family for an actual R-linear homogeneous map:
forget scalars at arity zero and use zero at every positive arity. -/
def thetaHomogeneous (q : ℤ) (f : Homogeneous A B q) : Carrier k A B q
  | 0, i => atZero k (M:=A.term i) (N:=B.term (target i q)) (f i)
  | _+1, _ => 0

theorem thetaHomogeneous_arity_zero (q : ℤ) (f : Homogeneous A B q) (i : ℤ) :
    thetaHomogeneous k (A:=A) (B:=B) q f 0 i =
      atZero k (M:=A.term i) (N:=B.term (target i q)) (f i) := rfl

theorem thetaHomogeneous_positive (q : ℤ) (f : Homogeneous A B q) (p : ℕ) (i : ℤ) :
    thetaHomogeneous k (A:=A) (B:=B) q f (p+1) i = 0 := rfl

/-- The normalized one-letter commutator vanishes for every native input
degree. The external differential on this row is the signed commutator. -/
theorem thetaHomogeneous_one_face (q : ℤ) (f : Homogeneous A B q) (i : ℤ) :
    face k (M:=A.term i) (N:=B.term (target i q))
        (thetaHomogeneous k (A:=A) (B:=B) q f 0 i) = 0 :=
  first_closed k (M:=A.term i) (N:=B.term (target i q)) (f i)

def thetaChain (f : Chain A.cochain B.cochain) : Carrier k A B 0 :=
  thetaHomogeneous k (A:=A) (B:=B) 0 f.app

theorem thetaChain_internal (f : Chain A.cochain B.cochain) (i : ℤ)
    (x : A.cochain.X i) :
    B.cochain.d i (thetaChain k (A:=A) (B:=B) f 0 i x) =
      thetaChain k (A:=A) (B:=B) f 0 (i+1) (A.cochain.d i x) :=
  f.comm i x

theorem thetaChain_id_zero (A : BoundedCoh R) (i : ℤ) :
    thetaChain k (A:=A) (B:=A) (Chain.id A.cochain) 0 i = LinearMap.id :=
  LinearMap.ext fun _ => rfl

theorem thetaChain_comp_zero (g : Chain B.cochain C.cochain)
    (f : Chain A.cochain B.cochain) (i : ℤ) :
    thetaChain k (A:=A) (B:=C) (Chain.comp g f) 0 i =
      (thetaChain k (A:=B) (B:=C) g 0 i).comp
        (thetaChain k (A:=A) (B:=B) f 0 i) :=
  atZero_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) (f.app i) (g.app i)

theorem thetaChain_stalk_zero {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    thetaChain k (A:=StalkBounded.object M) (B:=StalkBounded.object N)
        (StalkComplex.morphism f) 0 0 =
      StalkComplex.thetaZero k (StalkComplex.morphism f) := rfl

/-- The weak equivalences inverted in the first localization are exactly
the cohomology isomorphisms of the original bounded complexes. -/
theorem quasi_iff_native_cohomology (f : Chain A.cochain B.cochain) :
    Quasi f ↔ ∀ n, Function.Bijective (onH f n) := by
  refine ⟨fun h n => onH_bij f h n, ?_⟩
  intro h
  constructor
  · intro i y hy
    let yy : cycles B.cochain (i+1) := ⟨y, hy⟩
    obtain ⟨c, hc⟩ := (h (i+1)).2 (cls B.cochain (i+1) yy)
    obtain ⟨x, rfl⟩ := (exacts A.cochain (i+1)).mkQ_surjective c
    change onH f (i+1) (cls A.cochain (i+1) x) = cls B.cochain (i+1) yy at hc
    rw [onH_cls] at hc
    have hd : y - f.app (i+1) x.val ∈ boundaries B.cochain (i+1) :=
      (cls_eq yy (onCycles f (i+1) x)).1 hc.symm
    obtain ⟨z, hz⟩ := (boundary_at _).1 hd
    refine ⟨x.val, x.property, z, ?_⟩
    rw [hz]
    abel
  · intro i x hx hz
    let xx : cycles A.cochain (i+1) := ⟨x, hx⟩
    have hm : f.app (i+1) x ∈ boundaries B.cochain (i+1) :=
      (boundary_at _).2 hz
    have he : cls B.cochain (i+1) (onCycles f (i+1) xx) =
        cls B.cochain (i+1) (onCycles f (i+1) 0) := by
      apply (cls_eq _ _).2
      rw [map_zero]
      change f.app (i+1) x - 0 ∈ boundaries B.cochain (i+1)
      simpa only [sub_zero] using hm
    have hc : cls A.cochain (i+1) xx = cls A.cochain (i+1) 0 :=
      (h (i+1)).1 (by simpa only [onH_cls] using he)
    have hb := (cls_eq xx 0).1 hc
    change x - 0 ∈ boundaries A.cochain (i+1) at hb
    exact (boundary_at x).1 (by simpa only [sub_zero] using hb)

#print axioms thetaHomogeneous_one_face
#print axioms thetaChain_internal
#print axioms thetaChain_id_zero
#print axioms thetaChain_comp_zero
#print axioms thetaChain_stalk_zero
#print axioms quasi_iff_native_cohomology
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedTheta
end
