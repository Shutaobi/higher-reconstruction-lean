import HigherReconstruction.D5GeoCompletedChartSquare
import HigherReconstruction.D5GeoCompletedChartAction
import HigherReconstruction.D5GeoCompletedChartLinear
import HigherReconstruction.D5GeoCompletedChartRead

/-! The actual D₅ relation on the universal target, with the same
ordered Cartan coordinates. It specializes to the relation in the
completed-disk affine target before passing to the formal germ. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open MvPolynomial (X C)
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K]
def universalH (K : Type u) [Field K] : Ambient K :=
  familyH (C ∘ X) (X .x) (X .y) (X .z)

def OnFamily (N : Type u) [AddCommGroup N] [Module (Ambient K) N] : Prop :=
  ∀ n : N, universalH K • n = 0

variable [Algebra (Cartan K) (Base K)] (c : K)

def pullPoly (K : Type u) [Field K] [Algebra (Cartan K) (Base K)] :
    Poly K →ₐ[(Base K)] ((Base K) ⊗[(Cartan K)] (Ambient K)) :=
  MvPolynomial.aeval (fun j => (1 : (Base K)) ⊗ₜ[(Cartan K)] (X j : (Ambient K)))

def originalPoly (K : Type u) [Field K] [Algebra (Cartan K) (Base K)] :
    (Ambient K) →ₐ[(Cartan K)] ((Base K) ⊗[(Cartan K)] (Ambient K)) := Algebra.TensorProduct.includeRight

theorem coordinates_eq (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    (pullPoly K).toRingHom ∘ (C : Base K →+* Poly K) ∘ diskArc c =
      (originalPoly K).toRingHom ∘ (C : Cartan K →+* Ambient K) ∘ (X : Fin 5 → Cartan K) := by
  funext i
  change pullPoly K (C (diskArc c i)) = originalPoly K (C (X i))
  rw [← parameter_X,← mark]
  change pullPoly K (algebraMap (Base K) (Poly K) (algebraMap (Cartan K) (Base K) (X i))) =
    originalPoly K (algebraMap (Cartan K) (Ambient K) (X i))
  rw [AlgHom.commutes,AlgHom.commutes]
  exact (IsScalarTower.algebraMap_apply (Cartan K) (Base K) ((Base K) ⊗[(Cartan K)] (Ambient K)) (X i)).symm

theorem pull_equation (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    pullPoly K (relation c) = (1 : (Base K)) ⊗ₜ[(Cartan K)] universalH K := by
  change (pullPoly K).toRingHom (relation c) = (originalPoly K).toRingHom (universalH K)
  rw [relation, universalH,map_H,map_H,coordinates_eq c mark]
  have hx (j : Coord) :
      (pullPoly K).toRingHom (X j) = (originalPoly K).toRingHom (X j) :=
    MvPolynomial.aeval_X _ _
  rw [hx,hx,hx]

variable {N : Type u} [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N] [IsScalarTower (Cartan K) (Ambient K) N]

def actionPoly (N : Type u) [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N] [IsScalarTower (Cartan K) (Ambient K) N] :
    Poly K →ₐ[(Base K)] Module.End (Base K) ((Base K) ⊗[(Cartan K)] N) :=
  (sectionAction (B:=Cartan K) (Base K) (Ambient K) N).comp (pullPoly K)

theorem kills_equation (mark : algebraMap (Cartan K) (Base K) = parameter c) (h : OnFamily (K:=K) N)
    (p : Poly K) (hp : p ∈ equation c) : actionPoly (K:=K) N p = 0 := by
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul,actionPoly,AlgHom.comp_apply,pull_equation c mark,sectionAction_ker _ _ _ _ h,zero_mul]

#print axioms coordinates_eq
#print axioms pull_equation
#print axioms kills_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! Canonical disk-surface module of the original chart. There is no
second set of chosen (Surface c)-action inputs. A single hypothesis is used:
the actual equation H annihilates the original sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open MvPolynomial (X C)
open scoped TensorProduct
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K]
variable [Algebra (Cartan K) (Base K)] (c : K)

variable (mark : algebraMap (Cartan K) (Base K) = parameter c) {N : Type u}
  [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N] [IsScalarTower (Cartan K) (Ambient K) N]
  (h : OnFamily (K:=K) N)

def actionD (h : OnFamily (K:=K) N) : (Surface c) →ₐ[(Base K)] Module.End (Base K) ((Base K) ⊗[(Cartan K)] N) :=
  Ideal.Quotient.liftₐ (equation c) (actionPoly (K:=K) N) (kills_equation c mark h)

def diskModule (h : OnFamily (K:=K) N) : Module (Surface c) ((Base K) ⊗[(Cartan K)] N) :=
  Module.compHom _ (actionD c mark h).toRingHom

include mark h in
theorem diskTower :
    letI := diskModule c mark h
    IsScalarTower (Base K) (Surface c) ((Base K) ⊗[(Cartan K)] N) := by
  letI := diskModule c mark h
  apply IsScalarTower.of_algebraMap_smul
  intro a x
  change actionD c mark h (algebraMap (Base K) (Surface c) a) x = a • x
  rw [AlgHom.commutes]
  rfl

include mark h in
theorem diskCoordinates :
    letI := diskModule c mark h
    OnCoordinates c N := by
  letI := diskModule c mark h
  intro j n
  change actionPoly (K:=K) N (X j) ((1:(Base K)) ⊗ₜ[(Cartan K)] n) = _
  rw [actionPoly,AlgHom.comp_apply,pullPoly,MvPolynomial.aeval_X,sectionAction_tmul,one_mul]

#print axioms actionD
#print axioms diskModule
#print axioms diskTower
#print axioms diskCoordinates
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! A literal chart whose sections live on H already determines its
D-action and its generator-preserving once-completed central cut.
The ring case gives the D-algebra used for the same augmentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {N P : Type u}
    [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N]
    [IsScalarTower (Cartan K) (Ambient K) N]
    [AddCommGroup P] [Module (Cartan K) P] [Module (Ambient K) P]
    [IsScalarTower (Cartan K) (Ambient K) P]
    (hN : OnFamily (K:=K) N) (hP : OnFamily (K:=K) P)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K

def familyCut (hN : OnFamily (K:=K) N) :
    letI := diskModule c mark hN
    Time.Mod (Local.time c) (R ⊗[D] (O ⊗[B] N)) ≃+ Z ⊗[Ambient K] N := by
  letI := diskModule c mark hN
  letI := diskTower c mark hN
  exact readCut c mark (diskCoordinates c mark hN)

theorem family_original (x : N) :
    letI := diskModule c mark hN
    familyCut c mark hN (Time.reduce (Local.time c) _ ((1:R) ⊗ₜ[D] ((1:O) ⊗ₜ[B] x))) =
      (1:Z) ⊗ₜ[Ambient K] x := by
  letI := diskModule c mark hN
  letI := diskTower c mark hN
  exact readCut_original c mark (diskCoordinates c mark hN) x

def familyRestriction (hN : OnFamily (K:=K) N) (hP : OnFamily (K:=K) P)
    (f : N →ₗ[Ambient K] P) :
    letI := diskModule c mark hN
    letI := diskModule c mark hP
    (O ⊗[B] N) →ₗ[D] (O ⊗[B] P) := by
  letI := diskModule c mark hN
  letI := diskTower c mark hN
  letI := diskModule c mark hP
  letI := diskTower c mark hP
  exact diskRestriction (centralSquare c mark)
    (on_original c mark (diskCoordinates c mark hN))
    (on_original c mark (diskCoordinates c mark hP)) f

theorem family_natural (f : N →ₗ[Ambient K] P) :
    letI := diskModule c mark hN
    letI := diskModule c mark hP
    ∀ x : Time.Mod (Local.time c) (R ⊗[D] (O ⊗[B] N)),
      familyCut c mark hP (Time.cut (Local.time c) ((familyRestriction c mark hN hP f).baseChange R) x) =
        f.baseChange Z (familyCut c mark hN x) := by
  letI := diskModule c mark hN
  letI := diskTower c mark hN
  letI := diskModule c mark hP
  letI := diskTower c mark hP
  intro x
  exact readCut_restriction c mark (diskCoordinates c mark hN)
    (diskCoordinates c mark hP) f (familyRestriction c mark hN hP f) (fun _ => rfl) x

variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]

def familyAlgebra (h : OnFamily (K:=K) Γ) : Algebra D (O ⊗[B] Γ) := by
  letI := diskModule c mark h
  letI := diskTower c mark h
  exact sectionAlgebra (centralSquare c mark) (on_original c mark (diskCoordinates c mark h))

theorem familyTower (h : OnFamily (K:=K) Γ) :
    letI := familyAlgebra c mark h
    IsScalarTower O D (O ⊗[B] Γ) :=
  diskTower c mark h

theorem familyCoordinates (h : OnFamily (K:=K) Γ) :
    letI := familyAlgebra c mark h
    OnCoordinates c Γ :=
  diskCoordinates c mark h

#print axioms family_original
#print axioms family_natural
#print axioms familyAlgebra
#print axioms familyTower
#print axioms familyCoordinates
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
