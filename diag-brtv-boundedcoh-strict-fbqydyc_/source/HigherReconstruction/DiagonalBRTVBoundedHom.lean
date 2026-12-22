import HigherReconstruction.DiagonalBRTVBoundedCoh

/-!
# Homogeneous arrows of the literal bounded coherent complexes

The candidate Hom differential is the actual signed commutator, not
an unrelated declared map. Degree-zero cycles recover the existing
native R-linear chain maps, on the same component maps. The graded
square and full Leibniz checks are separate from this first ingress.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open DiagonalTower (Cochain Chain)

universe u
variable {R : Type u} [CommRing R]

/-- Avoid a spurious cast in exact degree zero, retaining the signed
cohomological convention i ↦ i+q in every degree. -/
def target (i : ℤ) : ℤ → ℤ
  | .ofNat 0 => i
  | q => i + q

theorem target_eq (i q : ℤ) : target i q = i + q := by
  cases q with
  | ofNat n =>
      cases n with
      | zero => simp [target]
      | succ n => rfl
  | negSucc n => rfl

def castComponent (A : BoundedCoh R) {i j : ℤ} (h : i = j) :
    A.cochain.X i →ₗ[R] A.cochain.X j := by
  subst j
  exact LinearMap.id

abbrev Homogeneous (A B : BoundedCoh R) (q : ℤ) :=
  ∀ i : ℤ, A.cochain.X i →ₗ[R] B.cochain.X (target i q)

private theorem post_index (i q : ℤ) : target i q + 1 = target i (q+1) := by
  simp only [target_eq, Int.add_assoc]

private theorem pre_index (i q : ℤ) : target (i+1) q = target i (q+1) := by
  simp only [target_eq]
  omega

private theorem comp_index (i p q : ℤ) : target (target i p) q = target i (p+q) := by
  simp only [target_eq, Int.add_assoc]

private def sign (R : Type u) [CommRing R] (q : ℤ) : R :=
  if q % 2 = 0 then 1 else -1

variable {A B C : BoundedCoh R}

/-- The literal Hom commutator, with ordinary unshifted differentials
and degree-dependent sign. -/
def delta (q : ℤ) (g : Homogeneous A B q) : Homogeneous A B (q+1) :=
  fun i =>
    (castComponent B (post_index i q)).comp ((B.cochain.d (target i q)).comp (g i)) -
    sign R q • (castComponent B (pre_index i q)).comp ((g (i+1)).comp (A.cochain.d i))

theorem delta_add (q : ℤ) (g h : Homogeneous A B q) :
    delta q (g+h) = delta q g + delta q h := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [delta, Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_add, smul_add]
  abel

theorem delta_smul (q : ℤ) (c : R) (g : Homogeneous A B q) :
    delta q (c • g) = c • delta q g := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [delta, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_smul, smul_sub, smul_smul]
  rw [mul_comm (sign R q) c]

def differential (q : ℤ) : Homogeneous A B q →ₗ[R] Homogeneous A B (q+1) where
  toFun := delta q
  map_add' := delta_add q
  map_smul' := delta_smul q

/-- Composition is actual component composition at the displaced degree;
the order p then q matches g ∘ f. -/
def compose {p q : ℤ} (g : Homogeneous B C q) (f : Homogeneous A B p) :
    Homogeneous A C (p+q) :=
  fun i => (castComponent C (comp_index i p q)).comp ((g (target i p)).comp (f i))

theorem compose_zero (g : Homogeneous B C 0) (f : Homogeneous A B 0) (i : ℤ) (x : A.cochain.X i) :
    (compose g f) i x = g i (f i x) := rfl

private abbrev zeroRight (g : Homogeneous A B 0) (i : ℤ) (x : A.cochain.X i) :
    B.cochain.X (i+1) :=
  g (i+1) (A.cochain.d i x)

theorem delta_zero_app (g : Homogeneous A B 0) (i : ℤ) (x : A.cochain.X i) :
    delta 0 g i x = B.cochain.d i (g i x) - zeroRight g i x := by
  change B.cochain.d i (g i x) - (1:R) • zeroRight g i x = _
  rw [one_smul]

theorem delta_zero_iff (g : Homogeneous A B 0) :
    delta 0 g = 0 ↔ ∀ i x, B.cochain.d i (g i x) = g (i+1) (A.cochain.d i x) := by
  constructor
  · intro h i x
    have v := congrArg (fun a : Homogeneous A B (0+1) => a i x) h
    change delta 0 g i x = 0 at v
    rw [delta_zero_app] at v
    exact sub_eq_zero.mp v
  · intro h
    funext i
    apply LinearMap.ext
    intro x
    change delta 0 g i x = 0
    rw [delta_zero_app]
    exact sub_eq_zero.mpr (h i x)

def chainFromCycle (g : Homogeneous A B 0) (h : delta 0 g = 0) : Chain A.cochain B.cochain where
  app := g
  comm := (delta_zero_iff g).mp h

theorem chainFromCycle_component (g : Homogeneous A B 0) (h : delta 0 g = 0) (i : ℤ) :
    (chainFromCycle g h).app i = g i := rfl

def ofChain (a : Chain A.cochain B.cochain) : {g : Homogeneous A B 0 // delta 0 g = 0} :=
  ⟨a.app, (delta_zero_iff a.app).mpr a.comm⟩

theorem ofChain_comp (g : Chain B.cochain C.cochain) (f : Chain A.cochain B.cochain) :
    (ofChain (A:=A) (B:=C) (Chain.comp g f)).val =
      compose (ofChain (A:=B) (B:=C) g).val (ofChain (A:=A) (B:=B) f).val := by
  funext i
  apply LinearMap.ext
  intro x
  exact (compose_zero _ _ i x).symm

#print axioms target_eq
#print axioms delta_add
#print axioms delta_smul
#print axioms compose_zero
#print axioms delta_zero_app
#print axioms delta_zero_iff
#print axioms chainFromCycle_component
#print axioms ofChain_comp

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
