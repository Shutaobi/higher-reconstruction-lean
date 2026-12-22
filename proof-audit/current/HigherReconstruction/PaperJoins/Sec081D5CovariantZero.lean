import HigherReconstruction.D5GeoCompletedChartMcKay
import Mathlib.Tactic.Ring

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 5200000

/-- Evaluations on the literal binary cover. The two columns of nat/second
are (f,h f), and the spin coordinates are 2 times the semi-invariant. -/
inductive Slot | free | long | n | nh | s | sh | pos | neg
  deriving DecidableEq

def colour : Slot → Option Moment.V
  | .free => none
  | .long => some 0
  | .n | .nh => some 1
  | .s | .sh => some 2
  | .pos => some 3
  | .neg => some 4

abbrev W (S : Type u) := Slot → S
abbrev Mat (S : Type u) [CommRing S] := Module.End S (W S)
variable {S : Type u} [CommRing S]

private def row (j : Slot) : W S →ₗ[S] S := LinearMap.proj j
private def pack (f : Slot → (W S →ₗ[S] S)) : Mat S := LinearMap.pi f

@[simp] private theorem row_ap (j : Slot) (w : W S) : row j w = w j := rfl
@[simp] private theorem pack_ap (f : Slot → (W S →ₗ[S] S)) (w : W S) (j : Slot) :
    pack f w j = f j w := rfl
@[simp] private theorem mat_mul_ap (p q : Mat S) (w : W S) (j : Slot) :
    (p*q) w j = p (q w) j := rfl
@[simp] private theorem mat_one_ap (w : W S) (j : Slot) : (1 : Mat S) w j = w j := rfl

def mask (i : Option Moment.V) : Mat S :=
  pack (fun j => if colour j = i then row j else 0)

def ZZ (u v : S) : Mat S := pack (fun
  | .n => u • row .free
  | .nh => v • row .free
  | _ => 0)
def UU (u v : S) : Mat S := pack (fun
  | .free => v • row .n - u • row .nh
  | _ => 0)

def arrow (u v ii : S) (a : Moment.Edge) : Mat S := pack (fun j => match a, j with
  | .u₁, .long => v • row .n + u • row .nh
  | .v₁, .n => u • row .long
  | .v₁, .nh => (-v) • row .long
  | .u₂, .n => (2*v) • row .s
  | .u₂, .nh => (-(2*u)) • row .sh
  | .v₂, .s => u • row .n
  | .v₂, .sh => v • row .nh
  | .plus, .s => v • row .pos
  | .plus, .sh => (-(ii*u)) • row .pos
  | .minus, .s => v • row .neg
  | .minus, .sh => (ii*u) • row .neg
  | .qplus, .pos => u • row .s - (ii*v) • row .sh
  | .qminus, .neg => u • row .s + (ii*v) • row .sh
  | _, _ => 0)

attribute [local simp] mask UU ZZ arrow colour Moment.src Moment.rev smul_eq_mul

theorem mask_mul (i j : Option Moment.V) :
    (mask i : Mat S) * mask j = if i=j then mask i else 0 := by
  by_cases e : i = j
  · subst j
    apply LinearMap.ext
    intro w
    funext k
    by_cases t : colour k = i <;> simp_all
  · apply LinearMap.ext
    intro w
    funext k
    by_cases t : colour k = i <;> by_cases r : colour k = j <;> simp_all

variable {K : Type u} [Field K] [Algebra K S]

def zeroCartan (K : Type u) [Field K] : Cartan K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)
@[reducible] local instance coordK : Algebra (Cartan K) K := (zeroCartan K).toAlgebra

/-- Define the pointwise action and its tower on an ABSTRACT K-algebra first.
This avoids elaborating a competing LinearMap scalar action at the End type. -/
@[reducible] private def axisAlg22 (A : Type u) [Ring A] [Algebra K A] :
    Algebra (Cartan K) A := Algebra.compHom A (zeroCartan K)

private theorem axisTower22 (A : Type u) [Ring A] [Algebra K A] :
    letI := axisAlg22 (K:=K) A
    IsScalarTower (Cartan K) K A := by
  letI := axisAlg22 (K:=K) A
  constructor
  intro b k x
  change ((zeroCartan K b) * k) • x = (zeroCartan K b) • (k • x)
  exact mul_smul _ _ _

private theorem axisSmulZero22 (A : Type u) [Ring A] [Algebra K A]
    (b : Cartan K) (hb : zeroCartan K b = 0) (x : A) :
    letI := axisAlg22 (K:=K) A
    b • x = 0 := by
  letI := axisAlg22 (K:=K) A
  change (zeroCartan K b) • x = 0
  rw [hb, zero_smul]

-- The K-action on Mat S is the canonical pointwise one from Module.End.
-- In particular, do NOT also install Algebra.compHom (Mat S) (algebraMap K S).
@[reducible] local instance bmat : Algebra (Cartan K) (Mat S) := axisAlg22 (K:=K) (Mat S)
local instance bktower : IsScalarTower (Cartan K) K (Mat S) := axisTower22 (K:=K) (Mat S)

/-- One proof per actual GKExtended field. No relations are external
inputs; ii²=-1 is the only arithmetic restriction on the cover coordinates. -/
def model (u v ii : S) (hi : ii^2 = -1) :
    Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) (Mat S) where
  E := mask
  X := arrow u v ii
  U := UU u v
  Z := ZZ u v
  ortho := mask_mul
  source := by
    intro a
    apply LinearMap.ext
    intro w
    funext k
    cases a <;> cases k <;> simp (config := { decide := true })
  target := by
    intro a
    apply LinearMap.ext
    intro w
    funext k
    cases a <;> cases k <;> simp (config := { decide := true })
  sourceU := by
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
  targetU := by
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
  sourceZ := by
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
  targetZ := by
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
  extra := by
    rw [axisSmulZero22 (K:=K) (Mat S) (-(MvPolynomial.X 0 + MvPolynomial.X 1)) (by simp [zeroCartan]) (mask none)]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
    ring
  first := by
    rw [axisSmulZero22 (K:=K) (Mat S) (MvPolynomial.X 0 - MvPolynomial.X 1) (by simp [zeroCartan]) (mask (some 0))]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
    ring
  second := by
    rw [axisSmulZero22 (K:=K) (Mat S) (MvPolynomial.X 1 - MvPolynomial.X 2) (by simp [zeroCartan]) (mask (some 1))]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true }) <;> ring
  fork := by
    rw [axisSmulZero22 (K:=K) (Mat S) (MvPolynomial.X 2 - MvPolynomial.X 3) (by simp [zeroCartan]) (mask (some 2))]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true }) <;> ring_nf
    simp_all
  pos := by
    rw [axisSmulZero22 (K:=K) (Mat S) (-(MvPolynomial.X 3 - MvPolynomial.X 4)) (by simp [zeroCartan]) (mask (some 3))]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
    ring_nf
    simp_all
  neg := by
    rw [axisSmulZero22 (K:=K) (Mat S) (-(MvPolynomial.X 3 + MvPolynomial.X 4)) (by simp [zeroCartan]) (mask (some 4))]
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })
    ring_nf
    simp_all
  one := by
    apply LinearMap.ext
    intro w
    funext k
    cases k <;> simp (config := { decide := true })

variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ]
variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

/-- A single read of the actual Cartan algebra and a K-linear extension
across its actual b=0 tensor fibre, not a new free algebra/presentation. -/
theorem originalPhiZero (initial : Extending.Universal T)
    (u v ii : S) (hi : ii^2 = -1) :
    ∃ phi : K ⊗[Cartan K] Γ →ₐ[K] Mat S,
      (∀ i, phi ((1:K) ⊗ₜ[Cartan K] T.E i) = mask i) ∧
      (∀ a, phi ((1:K) ⊗ₜ[Cartan K] T.X a) = arrow u v ii a) ∧
      phi ((1:K) ⊗ₜ[Cartan K] T.U) = UU u v ∧
      phi ((1:K) ⊗ₜ[Cartan K] T.Z) = ZZ u v := by
  let H := model (K:=K) u v ii hi
  obtain ⟨f, hf, _⟩ := initial H
  let lift : K ⊗[Cartan K] Γ →ₐ[K] Mat S :=
    Algebra.TensorProduct.lift (Algebra.ofId K (Mat S)) f (fun k t => Algebra.commutes k (f t))
  have pure (t : Γ) : lift ((1:K) ⊗ₜ[Cartan K] t) = f t := by
    simp [lift, Algebra.TensorProduct.lift_tmul]
  refine ⟨lift, fun j => (pure _).trans (hf.1 j), fun a => (pure _).trans (hf.2.1 a),
    (pure _).trans hf.2.2.1, (pure _).trans hf.2.2.2⟩

/-- The intended polynomial target: not eight unrelated formal variables.
No unspecified geometry, matrix action, or moment-relation witnesses. -/
abbrev Cover (K : Type u) [Field K] := MvPolynomial (Fin 2) K

theorem polynomialOriginalPhiZero (initial : Extending.Universal T)
    (ii : K) (hi : ii^2 = -1) :
    ∃ phi : K ⊗[Cartan K] Γ →ₐ[K] Mat (Cover K),
      (∀ i, phi ((1:K) ⊗ₜ[Cartan K] T.E i) = mask i) ∧
      (∀ a, phi ((1:K) ⊗ₜ[Cartan K] T.X a) =
        arrow (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C ii) a) ∧
      phi ((1:K) ⊗ₜ[Cartan K] T.U) = UU (MvPolynomial.X 0) (MvPolynomial.X 1) ∧
      phi ((1:K) ⊗ₜ[Cartan K] T.Z) = ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  apply originalPhiZero T initial
  simpa using congrArg (MvPolynomial.C : K →+* Cover K) hi

#print axioms model
#print axioms originalPhiZero
#print axioms polynomialOriginalPhiZero

/-! Restrict the *same* matrices to the actual polynomial covariants. -/

def twin : Slot → Slot
  | .n => .nh | .nh => .n | .s => .sh | .sh => .s | j => j

def weight (a : S) : Slot → S
  | .free | .long => 1
  | .n => a | .nh => 1-a
  | .s => a-1 | .sh => -a
  | .pos | .neg => -1

def refWeight (ii : S) : Slot → S
  | .free | .n | .s | .sh => 1
  | .long | .nh => -1
  | .pos => ii | .neg => -ii

@[simp] private theorem colour_twin (j : Slot) : colour (twin j) = colour j := by cases j <;> rfl

def invariants (g h : S →ₐ[K] S) : Subalgebra K S where
  carrier := {r | g r = r ∧ h r = r}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  one_mem' := ⟨map_one _,map_one _⟩
  add_mem' := by rintro x y ⟨gx,hx⟩ ⟨gy,hy⟩; exact ⟨by rw [map_add,gx,gy],by rw [map_add,hx,hy]⟩
  mul_mem' := by rintro x y ⟨gx,hx⟩ ⟨gy,hy⟩; exact ⟨by rw [map_mul,gx,gy],by rw [map_mul,hx,hy]⟩
  algebraMap_mem' k := ⟨g.commutes k,h.commutes k⟩

def Cov (g h : S →ₐ[K] S) (a ii : S) (w : W S) : Prop :=
  ∀ j, g (w j) = weight a j * w j ∧ h (w j) = refWeight ii j * w (twin j)

def covModule (g h : S →ₐ[K] S) (a ii : S) : Submodule (invariants g h) (W S) where
  carrier := Cov g h a ii
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x y hx hy j
    change (g (x j + y j) = weight a j * (x j + y j)) ∧
      (h (x j + y j) = refWeight ii j * (x (twin j) + y (twin j)))
    exact ⟨by rw [map_add,(hx j).1,(hy j).1,mul_add],
      by rw [map_add,(hx j).2,(hy j).2,mul_add]⟩
  smul_mem' := by
    intro r x hx j
    change (g ((r:S) * x j) = weight a j * ((r:S) * x j)) ∧
      (h ((r:S) * x j) = refWeight ii j * ((r:S) * x (twin j)))
    constructor
    · rw [map_mul,r.property.1,(hx j).1]; ring
    · rw [map_mul,r.property.2,(hx j).2]; ring

/-- Canonical K action on the full endomorphism ring, compared on EACH slot
to the invariant K scalar. The second equality is the given Algebra.smul_def
in S, not definitional equality of two actions on W. -/
private theorem invariantScalarMat22 (g h : S →ₐ[K] S) (k : K) (w : W S) :
    (algebraMap K (Mat S) k) w = (algebraMap K (invariants g h) k) • w := by
  rw [Module.algebraMap_end_apply]
  funext j
  change k • w j = (algebraMap K S k) * w j
  exact Algebra.smul_def k (w j)

def keep (g h : S →ₐ[K] S) (a ii : S) : Subalgebra K (Mat S) where
  carrier := {p | ∀ w, Cov g h a ii w → Cov g h a ii (p w)}
  zero_mem' := by intro w _; exact (covModule g h a ii).zero_mem
  one_mem' := by intro w hw; exact hw
  add_mem' := by intro p q hp hq w hw; exact (covModule g h a ii).add_mem (hp w hw) (hq w hw)
  mul_mem' := by intro p q hp hq w hw; exact hp (q w) (hq w hw)
  algebraMap_mem' k := by
    intro w hw
    rw [invariantScalarMat22 g h k w]
    exact (covModule g h a ii).smul_mem (algebraMap K (invariants g h) k) hw

inductive Symbol | ar (a : Moment.Edge) | u | z

def symbol (u v ii : S) : Symbol → Mat S
  | .ar a => arrow u v ii a | .u => UU u v | .z => ZZ u v

private theorem actualMaskSlot22 (i : Option Moment.V) (w : W S) (j : Slot) :
    mask i w j = if colour j = i then w j else 0 := by
  change (if colour j = i then row j else 0) w = _
  split <;> rfl

private theorem projection_keeps (g h : S →ₐ[K] S) (a ii : S) (i : Option Moment.V) :
    mask i ∈ keep g h a ii := by
  change ∀ w, Cov g h a ii w → Cov g h a ii (mask i w)
  intro w hw j


  simp only [actualMaskSlot22,colour_twin]
  by_cases e : colour j = i
  · simpa only [if_pos e] using hw j
  · constructor <;> simp only [if_neg e,map_zero,mul_zero]

attribute [local simp] symbol weight refWeight twin
/-- Two scalar equations test each actual generator on each input slot;
they are proved here, not extra assumptions of the final consumer. -/
private theorem symbols_keep (g h : S →ₐ[K] S) (a ii u v : S)
    (ha : a^2 = a-1) (hii : ii^2 = -1)
    (gu : g u = a*u) (gv : g v = (1-a)*v) (gi : g ii = ii)
    (hu : h u = v) (hv : h v = -u) (hi : h ii = ii) (m : Symbol) :
    symbol u v ii m ∈ keep g h a ii := by
  change ∀ w, Cov g h a ii w → Cov g h a ii (symbol u v ii m w)
  intro w hw j
  have rg (t : Slot) := (hw t).1
  have rh (t : Slot) := (hw t).2
  cases m with
  | ar b =>
    cases b <;> cases j <;> constructor <;> simp_all (config := { decide := true })
    all_goals try rw [show h (2 : S) = (2 : S) from map_ofNat h 2]
    all_goals first | ring1 | (ring_nf; simp only [ha, hii]; ring1) | (rw [map_ofNat g 2]; grind only [])

  | u => cases j <;> constructor <;> simp_all (config := { decide := true }) <;>
      (ring_nf; try simp_all; ring)
  | z => cases j <;> constructor <;> simp_all (config := { decide := true }) <;>
      ring_nf

def restrictMat (g h : S →ₐ[K] S) (a ii : S) (p : keep g h a ii) :
    Module.End (invariants g h) (covModule g h a ii) where
  toFun w := ⟨p.val w.val, p.property w.val w.property⟩
  map_add' x y := Subtype.ext (p.val.map_add x.val y.val)
  map_smul' r w := by
    apply Subtype.ext
    change p.val ((r:S) • w.val) = (r:S) • p.val w.val
    exact p.val.map_smul _ _

abbrev CovEnd (g h : S →ₐ[K] S) (a ii : S) := Module.End (invariants g h) (covModule g h a ii)
local instance invMatK (g h : S →ₐ[K] S) (a ii : S) : Algebra K (CovEnd g h a ii) :=
  Algebra.compHom _ (algebraMap K (invariants g h))

def restrictAlg (g h : S →ₐ[K] S) (a ii : S) : keep g h a ii →ₐ[K] CovEnd g h a ii where
  toFun := restrictMat g h a ii
  map_one' := by apply LinearMap.ext; intro w; apply Subtype.ext; rfl
  map_zero' := by apply LinearMap.ext; intro w; apply Subtype.ext; rfl
  map_add' := by intro p q; apply LinearMap.ext; intro w; apply Subtype.ext; rfl
  map_mul' := by intro p q; apply LinearMap.ext; intro w; apply Subtype.ext; rfl
  commutes' := by
    intro k
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (algebraMap K (Mat S) k) w.val = ((algebraMap K (CovEnd g h a ii) k) w).val
    calc
      _ = (algebraMap K (invariants g h) k) • w.val := invariantScalarMat22 g h k w.val
      _ = _ := by
        change _ = ((algebraMap (invariants g h) (CovEnd g h a ii)
          (algebraMap K (invariants g h) k)) w).val
        rw [Module.algebraMap_end_apply]
        rfl

private theorem restrictionRead22 (g h : S →ₐ[K] S) (a ii : S)
    (q : keep g h a ii) (w : covModule g h a ii) :
    ((restrictAlg g h a ii q) w).val = q.val w.val := rfl

/-- This is an actual End of the original six covariants (eight coordinate
slots), linear over their common invariant ring, not all endomorphisms of S⁸. -/
theorem originalCovariantPhi (initial : Extending.Universal T)
    (g h : S →ₐ[K] S) (a ii u v : S)
    (ha : a^2 = a-1) (hii : ii^2 = -1)
    (gu : g u = a*u) (gv : g v = (1-a)*v) (gi : g ii = ii)
    (hu : h u = v) (hv : h v = -u) (hi : h ii = ii) :
    ∃ phi : K ⊗[Cartan K] Γ →ₐ[K] CovEnd g h a ii,
      (∀ i w, ((phi ((1:K) ⊗ₜ[Cartan K] T.E i)) w).val = mask i w.val) ∧
      (∀ j w, ((phi ((1:K) ⊗ₜ[Cartan K] T.X j)) w).val = arrow u v ii j w.val) ∧
      (∀ w, ((phi ((1:K) ⊗ₜ[Cartan K] T.U)) w).val = UU u v w.val) ∧
      (∀ w, ((phi ((1:K) ⊗ₜ[Cartan K] T.Z)) w).val = ZZ u v w.val) := by
  let A := keep g h a ii
  letI : Algebra (Cartan K) A := axisAlg22 (K:=K) A
  letI : IsScalarTower (Cartan K) K A := axisTower22 (K:=K) A
  let H := model (K:=K) u v ii hii
  have M := symbols_keep g h a ii u v ha hii gu gv gi hu hv hi
  let H' : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) A :=
    { E := fun j => ⟨H.E j,projection_keeps g h a ii j⟩
      X := fun j => ⟨H.X j,M (.ar j)⟩
      U := ⟨H.U,M .u⟩
      Z := ⟨H.Z,M .z⟩
      ortho := by
        intro i j
        apply Subtype.ext
        by_cases p : i = j
        · rw [if_pos p]
          exact (H.ortho i j).trans (if_pos p)
        · rw [if_neg p]
          exact (H.ortho i j).trans (if_neg p)
      source := fun j => Subtype.ext (H.source j)
      target := fun j => Subtype.ext (H.target j)
      sourceU := Subtype.ext H.sourceU
      targetU := Subtype.ext H.targetU
      sourceZ := Subtype.ext H.sourceZ
      targetZ := Subtype.ext H.targetZ
      extra := Subtype.ext H.extra
      first := Subtype.ext H.first
      second := Subtype.ext H.second
      fork := Subtype.ext H.fork
      pos := Subtype.ext H.pos
      neg := Subtype.ext H.neg
      one := Subtype.ext H.one }
  obtain ⟨f, hf, _⟩ := initial H'
  let lift : K ⊗[Cartan K] Γ →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) f (fun k t => Algebra.commutes k (f t))
  have pure (t : Γ) : lift ((1:K) ⊗ₜ[Cartan K] t) = f t := by
    simp [lift, Algebra.TensorProduct.lift_tmul]
  let phi := (restrictAlg g h a ii).comp lift
  have pureRead (t : Γ) (w : covModule g h a ii) :
      ((phi ((1:K) ⊗ₜ[Cartan K] t)) w).val = (f t).val w.val := by
    calc
      _ = (lift ((1:K) ⊗ₜ[Cartan K] t)).val w.val :=
        restrictionRead22 g h a ii (lift _) w
      _ = _ := congrArg (fun p : A => p.val w.val) (pure t)
  have eMat (i) : (H'.E i).val = mask i := rfl
  have xMat (j) : (H'.X j).val = arrow u v ii j := rfl
  have uMat : H'.U.val = UU u v := rfl
  have zMat : H'.Z.val = ZZ u v := rfl
  refine ⟨phi,?_,?_,?_,?_⟩
  · intro i w
    exact (pureRead (T.E i) w).trans ((congrArg (fun p : A => p.val w.val) (hf.1 i)).trans
      (congrArg (fun p : Mat S => p w.val) (eMat i)))
  · intro j w
    exact (pureRead (T.X j) w).trans ((congrArg (fun p : A => p.val w.val) (hf.2.1 j)).trans
      (congrArg (fun p : Mat S => p w.val) (xMat j)))
  · intro w
    exact (pureRead T.U w).trans ((congrArg (fun p : A => p.val w.val) hf.2.2.1).trans
      (congrArg (fun p : Mat S => p w.val) uMat))
  · intro w
    exact (pureRead T.Z w).trans ((congrArg (fun p : A => p.val w.val) hf.2.2.2).trans
      (congrArg (fun p : Mat S => p w.val) zMat))

def binRot (a : K) : Cover K →ₐ[K] Cover K :=
  MvPolynomial.aeval (fun j : Fin 2 => if j=0 then
    MvPolynomial.C a * MvPolynomial.X 0 else MvPolynomial.C (1-a) * MvPolynomial.X 1)
def binRef (K : Type u) [Field K] : Cover K →ₐ[K] Cover K :=
  MvPolynomial.aeval (fun j : Fin 2 => if j=0 then MvPolynomial.X 1 else -MvPolynomial.X 0)

attribute [local simp] binRot binRef

/-- Completely explicit polynomial specialization. Only the two chosen roots
in K are parameters; the eight source-variable/scalar substitutions are derived. -/
theorem polynomialCovariantPhi (initial : Extending.Universal T)
    (a ii : K) (ha : a^2 = a-1) (hii : ii^2 = -1) :
    ∃ phi : K ⊗[Cartan K] Γ →ₐ[K] CovEnd (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii),
      (∀ i w, ((phi ((1:K) ⊗ₜ[Cartan K] T.E i)) w).val = mask i w.val) ∧
      (∀ j w, ((phi ((1:K) ⊗ₜ[Cartan K] T.X j)) w).val =
        arrow (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C ii) j w.val) ∧
      (∀ w, ((phi ((1:K) ⊗ₜ[Cartan K] T.U)) w).val = UU (MvPolynomial.X 0) (MvPolynomial.X 1) w.val) ∧
      (∀ w, ((phi ((1:K) ⊗ₜ[Cartan K] T.Z)) w).val = ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) w.val) := by
  apply originalCovariantPhi T initial
  · simpa using congrArg (MvPolynomial.C : K →+* Cover K) ha
  · simpa using congrArg (MvPolynomial.C : K →+* Cover K) hii
  all_goals simp

#print axioms originalCovariantPhi
#print axioms polynomialCovariantPhi

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
