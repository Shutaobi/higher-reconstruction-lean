import HigherReconstruction.PaperJoins.Sec081FixedCechColumn
import Mathlib.LinearAlgebra.Isomorphisms
import HigherReconstruction.D5GeoCompletedChartExtracted
import HigherReconstruction.D5GeoCompletedChartMcKay
-- Do not concatenate either earlier generic definitions or an older suffix.

noncomputable section
namespace HigherReconstruction.D5CentralBivalent
universe u
variable {Z : Type u} [CommRing Z]

/-- A four-entry row with no matrix notation or vector-literal imports. -/
private def coord4 {α : Type*} (a b c d : α) (j : Fin 4) : α :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Rows of the presentation in the ordered independent basis
(alpha, w_x, w_y, w_z). Evaluation at each numerical index is definitional. -/
def relations (x y z iota : Z) : Fin 4 → (Fin 4 → Z) :=
  coord4
    (coord4 (3 * iota * y * z) (-(8 * y)) (8 * x) 0)
    (coord4 (-(iota * (z^2 + 4 * y^3))) (-(8 * z)) 0 (8 * x))
    (coord4 (iota * x) 0 (-(2 * z)) (2 * y))
    (coord4 0 (4 * x) (z^2 + 4 * y^3) (3 * y * z))

abbrev relSpan (x y z iota : Z) : Submodule Z (Fin 4 → Z) :=
  Submodule.span Z (Set.range (relations x y z iota))

abbrev covariant (x y z iota : Z) := (Fin 4 → Z) ⧸ (relSpan x y z iota)

def triangular (lam dx dy dz : Z) : (Fin 4 → Z) →ₗ[Z] (Fin 4 → Z) where
  toFun v j := if j = 0 then lam * v 0 + dx * v 1 + dy * v 2 + dz * v 3 else v j
  map_add' := by
    intro v w
    funext j
    by_cases hj : j = 0
    · simp [hj, Pi.add_apply, mul_add, add_assoc, add_left_comm]
    · simp [hj, Pi.add_apply]
  map_smul' := by
    intro r v
    funext j
    by_cases hj : j = 0
    · simp [hj, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm]
    · simp [hj, Pi.smul_apply]

variable {C : Type u} [AddCommGroup C] [Module Z C]

def four (a tx ty tz : C) : (Fin 4 → Z) →ₗ[Z] C where
  toFun v := v 0 • a + v 1 • tx + v 2 • ty + v 3 • tz
  map_add' := by
    intro v w
    simp [Pi.add_apply, add_smul, add_assoc, add_left_comm]
  map_smul' := by
    intro r v
    simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

/-- FWD, not an equivalence assumption. Its inputs are four actual source
generators and a presentation of their relations. Only four vectors are
tested against the independently specified target relations. -/
def fwd (a tx ty tz : C) (x y z iota lam dx dy dz : Z)
    (sourceRelations : Fin 4 → (Fin 4 → Z))
    (onto : Function.Surjective (four (Z:=Z) a tx ty tz))
    (sourceOnly : LinearMap.ker (four (Z:=Z) a tx ty tz) ≤
      Submodule.span Z (Set.range sourceRelations))
    (fourChecks : ∀ j, triangular lam dx dy dz (sourceRelations j) ∈ relSpan x y z iota) :
    C →ₗ[Z] covariant x y z iota := by
  let p := four (Z:=Z) a tx ty tz
  let h := ((relSpan x y z iota).mkQ).comp (triangular lam dx dy dz)
  have hk : LinearMap.ker p ≤ LinearMap.ker h := by
    apply sourceOnly.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Submodule.Quotient.mk (triangular lam dx dy dz (sourceRelations j)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (fourChecks j)
  exact ((LinearMap.ker p).liftQ h hk).comp (p.quotKerEquivOfSurjective onto).symm.toLinearMap

#print axioms fwd
end HigherReconstruction.D5CentralBivalent
end

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech
open Moment Moment.Transfer Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient FiniteQuotient.Standard BalancedModel
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
open scoped TensorProduct
universe u
variable {K U Z : Type u} [Field K] [CharZero K] {c : K}
variable [Algebra (Cartan K) (Base K)] [CommRing U] [Algebra (Cartan K) U]
  [CommRing Z] [Algebra (Surface c) Z] [Algebra U Z]
  {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra U Γ] [IsScalarTower (Cartan K) U Γ]
  [Ring E] [Algebra (Cartan K) E] [Algebra U E] [IsScalarTower (Cartan K) U E]
  [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
  [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
  [Algebra (Surface c) (Base K ⊗[Cartan K] E)]
  [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] E)]
  (L : Square (Cartan K) (Base K) U (Surface c) Z)
  (hΓ : Original L Γ) (hE : Original L E) (i : Γ →ₐ[U] E)
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
  [∀ n, Module U (M n)] [∀ n, IsScalarTower (Cartan K) U (M n)]
  [∀ n, Module (Surface c) (Base K ⊗[Cartan K] M n)]
  [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] M n)]
  (hM : ∀ n, Original L (M n))
  (d₀ : E →ₗ[U] M 0) (d : ∀ n, M n →ₗ[U] M (n+1))
local notation "R₀" => Local.BaseRing c
local notation "β" => base R₀ (diskAugment L hΓ hE i)
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000


/-- The literal original extending arrow in the correct central column. -/
def bivalentCentralZ22 {K Γ : Type u} [Field K] [Ring Γ]
    [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) :
    ↥(centralColumn (K:=K) T.E (1 : Moment.V)) := by
  refine ⟨(1 : centralRing K) ⊗ₜ[Ambient K] T.Z, ?_⟩
  apply (Time.mem_fixed (R:=centralRing K) _ _ _).2
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, T.sourceZ, T.targetZ]

variable (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
  (aug : Augmented (i.restrictScalars (Cartan K)).toLinearMap
    (d₀.restrictScalars (Cartan K)) (fun n => (d n).restrictScalars (Cartan K)))
  (bound : Bounded M) (terms : ∀ n, Module.Flat (Cartan K) (M n))
include d T aug bound terms

/-- The inverse direction of the checked column correspondence, on the
literal selected universal idempotents, paper e₂ = native Fin 5 index 1. -/
def originalCartanBivalentGlobalRead22 :
    Time.column (Local.time c) ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
      (β (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V))))) (β (Moment.Transfer.GeometryMap.both c (T.E none))) →ₗ[R₀]
      LinearMap.ker (Time.cut (Local.time c) (Time.sandwich R₀
        (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V)))) (Moment.Transfer.GeometryMap.both c (T.E none))) - LinearMap.id) :=
  (originalCartanColumn22 L hΓ hE i hM d₀ d aug bound terms
    ((Moment.Transfer.GeometryMap.both c) ∘ T.E) (1 : Moment.V)).symm.toLinearMap

variable [Algebra (Ambient K) Γ] [IsScalarTower (Cartan K) (Ambient K) Γ]

/-- This target is only the actual fixed **intermediate** column.
It is not defined to be the missing independent McKay module. -/
def originalCartanBivalentCanonicalForward22
    (mark : algebraMap (Cartan K) (Base K) = Affine.parameter c)
    (coords : OnCoordinates c Γ) :
    let X : Type u := Time.column (Local.time c) ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
      (β (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V))))) (β (Moment.Transfer.GeometryMap.both c (T.E none)))
    letI : Module (centralRing K) X := (timeMap c).scalars (X:=X) (fun x => Time.column_time x)
    X →ₗ[centralRing K] ↥(centralColumn (K:=K) T.E (1 : Moment.V)) := by
  classical
  let X : Type u := Time.column (Local.time c)
    ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
    (β (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V)))))
    (β (Moment.Transfer.GeometryMap.both c (T.E none)))
  letI xScalars : Module (centralRing K) X :=
    (timeMap c).scalars (X:=X) (fun x => Time.column_time x)
  change X →ₗ[centralRing K] ↥(centralColumn (K:=K) T.E (1 : Moment.V))
  letI := Affine.flat c
  letI := terms
  have ac := completed_same_complex L hΓ hE i hM d₀ d R₀ aug bound terms
  have fr := Cech.retyped ac
  have idem (j : Option Moment.V) : T.E j * T.E j = T.E j := by
    simpa only [if_pos rfl] using T.ortho j j
  have all := commonColumns (Γ:=Γ) c (originalSection c) (actualPointed c mark coords) β
    ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
    ((diskRestriction L (hM 0) (hM 1) (d 0)).baseChange R₀)
    T.E idem fr.inject fr.zero fr.one
    (Time.slots (M 0) (Time.align (c:=c) (M 0)))
    (Time.slots (M 1) (Time.align (c:=c) (M 1)))
  have hw : Nonempty (X ≃ₗ[centralRing K] ↥(centralColumn (K:=K) T.E (1 : Moment.V))) :=
    all (1 : Moment.V)
  let e : X ≃ₗ[centralRing K] ↥(centralColumn (K:=K) T.E (1 : Moment.V)) := Classical.choice hw
  exact e.toLinearMap

/-- A definite map to the independently presented natural binary-D5 module.
The data below are finite original-column generators/relations and four
scalar relation tests, never an isomorphism from this column to that module. -/
def originalCartanBivalentPresentedForward22
    (mark : algebraMap (Cartan K) (Base K) = Affine.parameter c)
    (coords : OnCoordinates c Γ)
    (tx ty tz : ↥(centralColumn (K:=K) T.E (1 : Moment.V)))
    (x y z iota dx dy dz : centralRing K) (lam : (centralRing K)ˣ)
    (sourceRelations : Fin 4 → (Fin 4 → centralRing K))
    (onto : Function.Surjective (D5CentralBivalent.four (Z:=centralRing K) (bivalentCentralZ22 T) tx ty tz))
    (sourceOnly : LinearMap.ker (D5CentralBivalent.four (Z:=centralRing K) (bivalentCentralZ22 T) tx ty tz) ≤
      Submodule.span (centralRing K) (Set.range sourceRelations))
    (fourChecks : ∀ j, D5CentralBivalent.triangular (lam : centralRing K) dx dy dz (sourceRelations j) ∈
      D5CentralBivalent.relSpan x y z iota) :
    let X : Type u := Time.column (Local.time c) ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
      (β (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V))))) (β (Moment.Transfer.GeometryMap.both c (T.E none)))
    letI : Module (centralRing K) X := (timeMap c).scalars (X:=X) (fun s => Time.column_time s)
    X →ₗ[centralRing K] D5CentralBivalent.covariant x y z iota := by
  let X : Type u := Time.column (Local.time c)
    ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
    (β (Moment.Transfer.GeometryMap.both c (T.E (some (1 : Moment.V)))))
    (β (Moment.Transfer.GeometryMap.both c (T.E none)))
  letI xScalars : Module (centralRing K) X :=
    (timeMap c).scalars (X:=X) (fun x => Time.column_time x)
  change X →ₗ[centralRing K] D5CentralBivalent.covariant x y z iota
  let read : X →ₗ[centralRing K] ↥(centralColumn (K:=K) T.E (1 : Moment.V)) :=
    originalCartanBivalentCanonicalForward22 (L:=L) (hΓ:=hΓ) (hE:=hE) (i:=i) (hM:=hM)
      (d₀:=d₀) (d:=d) (T:=T) (aug:=aug) (bound:=bound) (terms:=terms) mark coords
  exact (D5CentralBivalent.fwd (bivalentCentralZ22 T) tx ty tz x y z iota (lam : centralRing K)
    dx dy dz sourceRelations onto sourceOnly fourChecks).comp read

#print axioms bivalentCentralZ22
#print axioms originalCartanBivalentPresentedForward22
#print axioms originalCartanBivalentGlobalRead22
#print axioms originalCartanBivalentCanonicalForward22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
