import HigherReconstruction.PaperJoins.Sec081D5CovariantZero
import HigherReconstruction.PaperJoins.Sec081D5LiteralFreeCorner

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]

attribute [local simp] weight refWeight twin colour UU ZZ arrow smul_eq_mul
variable (g h : S →ₐ[K] S) (a ii : S)

/-- Literal injection into, and projection from, the invariant free summand. -/
def freeIn22 : invariants g h →ₗ[invariants g h] covModule g h a ii where
  toFun r := ⟨fun j => if j = .free then (r : S) else 0, by
    intro j
    have hg := r.property.1
    have hh := r.property.2
    cases j <;> simp_all⟩
  map_add' r s := by
    apply Subtype.ext
    funext j
    change (if j = .free then (r:S)+(s:S) else 0) =
      (if j = .free then (r:S) else 0) + (if j = .free then (s:S) else 0)
    by_cases e : j = .free <;> simp [e]
  map_smul' r s := by
    apply Subtype.ext
    funext j
    change (if j = .free then (r:S)*(s:S) else 0) =
      (r:S) * (if j = .free then (s:S) else 0)
    by_cases e : j = .free <;> simp [e]

def freeOut22 : covModule g h a ii →ₗ[invariants g h] invariants g h where
  toFun w := ⟨w.val .free, by simpa using w.property .free⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem freeOutIn22 (r : invariants g h) :
    freeOut22 g h a ii (freeIn22 g h a ii r) = r := by apply Subtype.ext; rfl

def actualFreeBlock22 : CovEnd g h a ii := (freeIn22 g h a ii).comp (freeOut22 g h a ii)

theorem actualFreeBlock22_val (w : covModule g h a ii) :
    (actualFreeBlock22 g h a ii w).val = mask none w.val := by
  funext j
  cases j <;> rfl

/-- Evaluate the actual invariant-linear endomorphism at the literal free
unit and take its literal free coordinate. No scalar instance on CovEnd. -/
def compress22 (F : CovEnd g h a ii) : invariants g h :=
  freeOut22 g h a ii (F (freeIn22 g h a ii 1))

theorem compress22_val (F : CovEnd g h a ii) :
    ((compress22 g h a ii F : invariants g h) : S) =
      (F (freeIn22 g h a ii 1)).val .free := rfl

/-- The inverse representative acts only on the free coordinate. The only
scalar multiplication built here is multiplication in the invariant ring. -/
def freeTimes22 (r : invariants g h) :
    invariants g h →ₗ[invariants g h] invariants g h where
  toFun x := r*x
  map_add' x y := mul_add r x y
  map_smul' s x := mul_left_comm r s x

def insertScalar22 (r : invariants g h) : CovEnd g h a ii :=
  (freeIn22 g h a ii).comp ((freeTimes22 g h r).comp (freeOut22 g h a ii))

theorem compress22_action (F : CovEnd g h a ii) (r : invariants g h) :
    freeOut22 g h a ii (F (freeIn22 g h a ii r)) = compress22 g h a ii F * r := by
  have hr : freeIn22 g h a ii r = r • freeIn22 g h a ii 1 := by
    rw [← (freeIn22 g h a ii).map_smul]
    exact congrArg (fun z : invariants g h => freeIn22 g h a ii z) (mul_one r).symm
  calc
    _ = r • freeOut22 g h a ii (F (freeIn22 g h a ii 1)) := by
      rw [hr, F.map_smul, (freeOut22 g h a ii).map_smul]
    _ = _ := mul_comm r (compress22 g h a ii F)

theorem fullSandwich22 (F : CovEnd g h a ii) :
    actualFreeBlock22 g h a ii * F * actualFreeBlock22 g h a ii =
      insertScalar22 g h a ii (compress22 g h a ii F) := by
  apply LinearMap.ext
  intro w
  change freeIn22 g h a ii (freeOut22 g h a ii (F (freeIn22 g h a ii
      (freeOut22 g h a ii w)))) =
    freeIn22 g h a ii (compress22 g h a ii F * freeOut22 g h a ii w)
  exact congrArg (fun z : invariants g h => freeIn22 g h a ii z)
    (compress22_action g h a ii F (freeOut22 g h a ii w))

theorem compress22_insert (r : invariants g h) :
    compress22 g h a ii (insertScalar22 g h a ii r) = r := by
  change freeOut22 g h a ii (freeIn22 g h a ii (r * freeOut22 g h a ii
    (freeIn22 g h a ii 1))) = r
  rw [freeOutIn22, freeOutIn22, mul_one]

theorem compress22_block : compress22 g h a ii (actualFreeBlock22 g h a ii) = 1 := by
  change freeOut22 g h a ii (freeIn22 g h a ii (freeOut22 g h a ii (freeIn22 g h a ii 1))) = 1
  rw [freeOutIn22, freeOutIn22]

/-- Literal {F | e*F*e=F}, with the original CovEnd multiplication.
The equality is not replaced by an arbitrary separate rank-one model. -/
def freeEndEquiv22 : {F : CovEnd g h a ii //
    actualFreeBlock22 g h a ii * F * actualFreeBlock22 g h a ii = F} ≃ invariants g h where
  toFun F := compress22 g h a ii F.val
  invFun r := ⟨insertScalar22 g h a ii r,
    (fullSandwich22 g h a ii (insertScalar22 g h a ii r)).trans
      (congrArg (insertScalar22 g h a ii) (compress22_insert g h a ii r))⟩
  left_inv F := Subtype.ext ((fullSandwich22 g h a ii F.val).symm.trans F.property)
  right_inv := compress22_insert g h a ii

theorem compress22_mul (F G : CovEnd g h a ii)
    (hG : actualFreeBlock22 g h a ii * G * actualFreeBlock22 g h a ii = G) :
    compress22 g h a ii (F*G) = compress22 g h a ii F * compress22 g h a ii G := by
  have he := DFunLike.congr_fun hG (freeIn22 g h a ii 1)
  change freeIn22 g h a ii (freeOut22 g h a ii (G (freeIn22 g h a ii
    (freeOut22 g h a ii (freeIn22 g h a ii 1))))) = G (freeIn22 g h a ii 1) at he
  rw [freeOutIn22] at he
  calc
    _ = freeOut22 g h a ii (F (freeIn22 g h a ii (compress22 g h a ii G))) :=
      congrArg (fun z : covModule g h a ii => freeOut22 g h a ii (F z)) he.symm
    _ = _ := compress22_action g h a ii F (compress22 g h a ii G)

section Original
variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ]
@[reducible] local instance cartanForReader22 : Algebra (Cartan K) K := (zeroCartan K).toAlgebra
local instance covScalarForReader22 (g h : S →ₐ[K] S) (a ii : S) :
    Algebra K (CovEnd g h a ii) := Algebra.compHom _ (algebraMap K (invariants g h))
variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

theorem sourceFreeBlock22 (φ : K ⊗[Cartan K] Γ →ₐ[K] CovEnd g h a ii)
    (hE : ∀ w, (φ ((1:K) ⊗ₜ[Cartan K] T.E none) w).val = mask none w.val) :
    φ ((1:K) ⊗ₜ[Cartan K] T.E none) = actualFreeBlock22 g h a ii := by
  apply LinearMap.ext
  intro w
  exact Subtype.ext ((hE w).trans (actualFreeBlock22_val g h a ii w).symm)

/-- Reuse the already committed original φ; no hE or model choice is
introduced as an input to this conclusion. All original free corners land
in the literal fixed set, and the original free unit has scalar read one. -/
theorem originalFreeSlice22 (initial : Extending.Universal T)
    (d ι : K) (hd : d^2=d-1) (hι : ι^2 = -1) :
    let g := binRot d
    let h := binRef K
    let a : Cover K := MvPolynomial.C d
    let ii : Cover K := MvPolynomial.C ι
    ∃ φ : K ⊗[Cartan K] Γ →ₐ[K] CovEnd g h a ii,
      φ ((1:K) ⊗ₜ[Cartan K] T.E none) = actualFreeBlock22 g h a ii ∧
      compress22 g h a ii (φ ((1:K) ⊗ₜ[Cartan K] T.E none)) = 1 ∧
      ∀ t : ↥(originFreeCorner22 T),
        actualFreeBlock22 g h a ii * φ t.val * actualFreeBlock22 g h a ii = φ t.val := by
  obtain ⟨φ, hφ⟩ := polynomialCovariantPhi T initial d ι hd hι
  have hE := sourceFreeBlock22 (g:=binRot d) (h:=binRef K) (a:=MvPolynomial.C d)
    (ii:=MvPolynomial.C ι) (T:=T) φ (hφ.1 none)
  refine ⟨φ, hE, (congrArg (compress22 _ _ _ _) hE).trans (compress22_block _ _ _ _), ?_⟩
  intro t
  have raw := congrArg (fun z => φ z) ((Time.mem_fixed (R:=K) _ _ _).1 t.property)
  simpa only [map_mul, hE] using raw

#print axioms freeEndEquiv22
#print axioms compress22_mul
#print axioms originalFreeSlice22
end Original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
