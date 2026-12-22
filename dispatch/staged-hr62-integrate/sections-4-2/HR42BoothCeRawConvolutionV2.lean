import HigherReconstruction.HR42BoothCeWordScalar

/-! The actual universal word algebra acts on its own right-e part
by left multiplication. The differential and scalars here are literal
restrictions, not an abstract dg target offered as a hypothesis. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

def boothCeRawLeft (a : X.Q) : Module.End k ↥(boothCeRightFixed X) :=
  (((LinearMap.mul k X.Q) a).comp (boothCeRightFixed X).subtype).codRestrict
    (boothCeRightFixed X) (fun z => by
      change (a * z.val) * X.i X.e = a * z.val
      rw [mul_assoc, show z.val * X.i X.e = z.val from z.property])

def boothCeRawAction : X.Q →ₐ[k] Module.End k ↥(boothCeRightFixed X) :=
  AlgHom.ofLinearMap
    { toFun := boothCeRawLeft X
      map_add' a b := LinearMap.ext (fun z => Subtype.ext (add_mul a b z.val))
      map_smul' c a := LinearMap.ext (fun z => Subtype.ext (smul_mul_assoc c a z.val)) }
    (LinearMap.ext fun z => Subtype.ext (one_mul z.val))
    (fun a b => LinearMap.ext fun z => Subtype.ext (mul_assoc a b z.val))

theorem boothCeRawAction_val (a : X.Q) (z : ↥(boothCeRightFixed X)) :
    (boothCeRawAction X a z).val = a * z.val := rfl

def boothCeRawRightScalar (r : R) : Module.End k ↥(boothCeRightFixed X) :=
  (((LinearMap.mul k X.Q).flip (X.i (scalar R X r).val)).comp
      (boothCeRightFixed X).subtype).codRestrict (boothCeRightFixed X)
    (fun z => by
      change (z.val * X.i (scalar R X r).val) * X.i X.e = z.val * X.i (scalar R X r).val
      rw [mul_assoc, ← map_mul]
      exact congrArg (fun w : Λ => z.val * X.i w) (scalar R X r).property.1)

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem boothCeRawAction_rightScalar (a : X.Q) (r : R) (z : ↥(boothCeRightFixed X)) :
    boothCeRawAction X a (boothCeRawRightScalar R X r z) =
      boothCeRawRightScalar R X r (boothCeRawAction X a z) :=
  Subtype.ext ((mul_assoc a z.val (X.i (scalar R X r).val)).symm)

def boothCeRawDifferential : Module.End k ↥(boothCeRightFixed X) :=
  (X.d.comp (boothCeRightFixed X).subtype).codRestrict (boothCeRightFixed X)
    (fun z => by
      change X.d z.val * X.i X.e = X.d z.val
      have h := congrArg X.d (show z.val * X.i X.e = z.val from z.property)
      simpa only [X.leibniz, X.d_i, mul_zero, add_zero] using h)

theorem boothCeRawDifferential_sq (z : ↥(boothCeRightFixed X)) :
    boothCeRawDifferential X (boothCeRawDifferential X z) = 0 :=
  Subtype.ext (X.d_sq z.val)

theorem boothCeRawAction_d (a : X.Q) (z : ↥(boothCeRightFixed X)) :
    boothCeRawDifferential X (boothCeRawAction X a z) =
      boothCeRawAction X (X.d a) z + boothCeRawAction X (X.sign a) (boothCeRawDifferential X z) :=
  Subtype.ext (X.leibniz a z.val)

theorem boothCeRawAction_grade {i j : ℕ} {a : X.Q} (ha : a ∈ X.piece i)
    {z : ↥(boothCeRightFixed X)} (hz : z.val ∈ X.piece j) :
    (boothCeRawAction X a z).val ∈ X.piece (j+i) :=
  X.piece_mul ha hz

#print axioms boothCeRawAction
#print axioms boothCeRawAction_grade
#print axioms boothCeRawAction_rightScalar
#print axioms boothCeRawAction_d
end HigherReconstruction.PCTensor.Words
end
