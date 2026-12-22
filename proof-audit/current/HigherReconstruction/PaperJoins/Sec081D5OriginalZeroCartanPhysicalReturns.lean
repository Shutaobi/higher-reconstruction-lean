import HigherReconstruction.PaperJoins.Sec081D5OriginalCartanTriangularWords
import HigherReconstruction.PaperJoins.Sec081D5OriginalFreeSlice

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
open scoped TensorProduct
universe u

theorem originalCartanZeroRepresentationReturns22
    {K Γ D : Type u} [Field K] [Ring Γ] [Ring D]
    [Algebra (Cartan K) Γ] [Algebra (Cartan K) K] [Algebra K D]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (origin : ∀ i : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X i) = 0)
    (φ : (K ⊗[Cartan K] Γ) →ₐ[K] D) :
    let F : Γ → D := fun t => φ ((1:K) ⊗ₜ[Cartan K] t)
    let L := T.X .v₁ * T.X .u₁
    let R := (T.X .u₂ * (T.X .plus*T.X .qplus)) * T.X .v₂
    let H := F ((T.U*L)*T.Z)
    let J := F ((T.U*R)*T.Z)
    let Q := F (((T.U*L)*R)*T.Z)
    F (freeNumerator22 T .x) = 2*Q-H^2 ∧
    F (freeNumerator22 T .y) = H ∧ F (freeNumerator22 T .z) = 2*J := by
  let I : Γ →ₐ[Cartan K] K ⊗[Cartan K] Γ := Algebra.TensorProduct.includeRight
  let f := φ.toRingHom.comp I.toRingHom
  have scalar (s : Cartan K) :
      f (algebraMap (Cartan K) Γ s) = algebraMap K D (algebraMap (Cartan K) K s) := by
    have j : I (algebraMap (Cartan K) Γ s) =
        algebraMap K (K ⊗[Cartan K] Γ) (algebraMap (Cartan K) K s) := by
      change (1:K) ⊗ₜ[Cartan K] (algebraMap (Cartan K) Γ s) =
        (algebraMap (Cartan K) K s) ⊗ₜ[Cartan K] (1:Γ)
      simpa only [Algebra.smul_def, mul_one] using
        (TensorProduct.smul_tmul (R:=Cartan K) s (1:K) (1:Γ)).symm
    exact (congrArg φ j).trans (φ.commutes _)
  have act (s : Cartan K) (w : Γ) :
      f (s • w) = (algebraMap (Cartan K) K s) • f w := calc
    _ = f (algebraMap (Cartan K) Γ s * w) := congrArg f (Algebra.smul_def s w)
    _ = f (algebraMap (Cartan K) Γ s) * f w := f.map_mul _ _
    _ = algebraMap K D (algebraMap (Cartan K) K s) * f w :=
      congrArg (fun d : D => d * f w) (scalar s)
    _ = _ := (Algebra.smul_def _ _).symm
  have hx := congrArg f (originalCartanTriangularX22 T)
  have hy := congrArg f (originalCartanTriangularYZ22 T).1
  have hz := congrArg f (originalCartanTriangularYZ22 T).2
  change f (freeNumerator22 T .x) =
      2 * f (((T.U*(T.X .v₁*T.X .u₁))*((T.X .u₂*(T.X .plus*T.X .qplus))*T.X .v₂))*T.Z) -
        (f ((T.U*(T.X .v₁*T.X .u₁))*T.Z))^2 ∧
    f (freeNumerator22 T .y) = f ((T.U*(T.X .v₁*T.X .u₁))*T.Z) ∧
    f (freeNumerator22 T .z) = 2 * f ((T.U*((T.X .u₂*(T.X .plus*T.X .qplus))*T.X .v₂))*T.Z)
  constructor
  · simpa [act, origin, two_mul, pow_two] using hx
  constructor
  · simpa [act, origin] using hy
  · simpa [act, origin, two_mul] using hz

#print axioms originalCartanZeroRepresentationReturns22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe v
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
variable {K Γ : Type v} [Field K] [Ring Γ] [Algebra (Cartan K) Γ]
@[reducible] local instance originForTriangle22 : Algebra (Cartan K) K := (zeroCartan K).toAlgebra
-- Restore the *same* named instance used to type polynomialCovariantPhi.
-- Do not ask TC to reconstruct it first at MvPolynomial (Fin 2) K.
attribute [local instance] invMatK

private theorem compressTriangleAdd22 {S : Type v} [CommRing S] [Algebra K S]
    (g h : S →ₐ[K] S) (a ii : S) (F G : CovEnd g h a ii) :
    compress22 g h a ii (F+G) = compress22 g h a ii F + compress22 g h a ii G :=
  (freeOut22 g h a ii).map_add _ _

/-- A single original zero-Cartan representation with ALL its vertex and arrow
reads. H,J,Q are the compressed original return words; X,Y,Z are the raw
source numerators, not independently specified formal surface coordinates. -/
theorem originalZeroCartanPhysicalReturns22
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (initial : Extending.Universal T) (d ι : K) (hd : d^2=d-1) (hι : ι^2 = -1) :
    let g := binRot d
    let h := binRef K
    let a : Cover K := MvPolynomial.C d
    let ii : Cover K := MvPolynomial.C ι
    ∃ φ : K ⊗[Cartan K] Γ →ₐ[K] CovEnd g h a ii,
      ((∀ i w, (φ ((1:K) ⊗ₜ[Cartan K] T.E i) w).val = mask i w.val) ∧
       (∀ j w, (φ ((1:K) ⊗ₜ[Cartan K] T.X j) w).val =
         arrow (MvPolynomial.X 0) (MvPolynomial.X 1) ii j w.val) ∧
       (∀ w, (φ ((1:K) ⊗ₜ[Cartan K] T.U) w).val = UU (MvPolynomial.X 0) (MvPolynomial.X 1) w.val) ∧
       (∀ w, (φ ((1:K) ⊗ₜ[Cartan K] T.Z) w).val = ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) w.val)) ∧
      φ ((1:K) ⊗ₜ[Cartan K] T.E none) = actualFreeBlock22 g h a ii ∧
      (∀ w : Γ, ((1:K) ⊗ₜ[Cartan K] ((T.U*w)*T.Z)) ∈ originFreeCorner22 T) ∧
      (∀ t : ↥(originFreeCorner22 T),
        actualFreeBlock22 g h a ii * φ t.val * actualFreeBlock22 g h a ii = φ t.val) ∧
      let rd := compress22 g h a ii
      let F : Γ → CovEnd g h a ii := fun w => φ ((1:K) ⊗ₜ[Cartan K] w)
      let L := T.X .v₁ * T.X .u₁
      let Dp := (T.X .u₂ * (T.X .plus*T.X .qplus)) * T.X .v₂
      let H := rd (F ((T.U*L)*T.Z))
      let J := rd (F ((T.U*Dp)*T.Z))
      let Q := rd (F (((T.U*L)*Dp)*T.Z))
      rd (φ (originFreePath22 T .x).val) = 2*Q-H^2 ∧
      rd (φ (originFreePath22 T .y).val) = H ∧
      rd (φ (originFreePath22 T .z).val) = 2*J := by
  let g := binRot d
  let h := binRef K
  let a : Cover K := MvPolynomial.C d
  let ii : Cover K := MvPolynomial.C ι
  obtain ⟨φ, hφ⟩ := polynomialCovariantPhi T initial d ι hd hι
  let P := actualFreeBlock22 g h a ii
  let rd := compress22 g h a ii
  let I : Γ →ₐ[Cartan K] K ⊗[Cartan K] Γ := Algebra.TensorProduct.includeRight
  have hE : φ ((1:K) ⊗ₜ[Cartan K] T.E none) = P :=
    sourceFreeBlock22 (g:=g) (h:=h) (a:=a) (ii:=ii) (T:=T) φ (hφ.1 none)
  have sourceReturn (w : Γ) :
      ((1:K) ⊗ₜ[Cartan K] ((T.U*w)*T.Z)) ∈ originFreeCorner22 T := by
    have left : T.E none * ((T.U*w)*T.Z) = (T.U*w)*T.Z := calc
      _ = ((T.E none * T.U)*w)*T.Z := by simp only [mul_assoc]
      _ = _ := congrArg (fun z : Γ => (z*w)*T.Z) T.sourceU
    have full : T.E none * ((T.U*w)*T.Z) * T.E none = (T.U*w)*T.Z := calc
      _ = ((T.U*w)*T.Z)*T.E none := congrArg (fun z : Γ => z*T.E none) left
      _ = (T.U*w)*(T.Z*T.E none) := mul_assoc _ _ _
      _ = _ := congrArg (fun z : Γ => (T.U*w)*z) T.targetZ
    apply (Time.mem_fixed (R:=K) _ _ _).2
    change I (T.E none) * I ((T.U*w)*T.Z) * I (T.E none) = I ((T.U*w)*T.Z)
    simpa only [map_mul] using congrArg I full
  have targetReturn (t : ↥(originFreeCorner22 T)) : P * φ t.val * P = φ t.val := by
    have e := congrArg (fun z => φ z) ((Time.mem_fixed (R:=K) _ _ _).1 t.property)
    simpa only [map_mul, hE] using e
  refine ⟨φ, hφ, hE, sourceReturn, targetReturn, ?_⟩
  let L := T.X .v₁ * T.X .u₁
  let Dp := (T.X .u₂ * (T.X .plus*T.X .qplus)) * T.X .v₂
  -- Work in the actual source tensor ring.  Send its additive x-identity through
  -- the SAME φ and only multiply after restricting to the already shown corner.
  let H := I ((T.U*L)*T.Z)
  let J := I ((T.U*Dp)*T.Z)
  let Q := I (((T.U*L)*Dp)*T.Z)
  let read : (K ⊗[Cartan K] Γ) → invariants g h := fun v => rd (φ v)
  have origin (j : Fin 5) : algebraMap (Cartan K) K (MvPolynomial.X j) = 0 := by
    change zeroCartan K (MvPolynomial.X j) = 0
    simp [zeroCartan]
  have raw : I (freeNumerator22 T .x) = 2*Q-H^2 ∧
      I (freeNumerator22 T .y) = H ∧ I (freeNumerator22 T .z) = 2*J :=
    RelativeMark22.originalCartanZeroRepresentationReturns22
      (D:=K ⊗[Cartan K] Γ) T origin (AlgHom.id K _)
  have hx : I (freeNumerator22 T .x) + H*H = Q+Q := by
    simpa only [two_mul, pow_two] using (eq_sub_iff_add_eq).mp raw.1
  have hz : I (freeNumerator22 T .z) = J+J := by
    simpa only [two_mul] using raw.2.2
  have hP : P * φ H * P = φ H :=
    targetReturn ⟨((1:K) ⊗ₜ[Cartan K] ((T.U*L)*T.Z)), sourceReturn L⟩
  have addRead (z z' : K ⊗[Cartan K] Γ) : read (z+z') = read z + read z' := by
    change rd (φ (z+z')) = rd (φ z) + rd (φ z')
    calc
      _ = rd (φ z + φ z') := congrArg rd (φ.map_add z z')
      _ = _ := compressTriangleAdd22 g h a ii _ _
  have squareRead : read (H*H) = read H * read H := by
    change rd (φ (H*H)) = rd (φ H) * rd (φ H)
    calc
      _ = rd (φ H * φ H) := congrArg rd (φ.map_mul H H)
      _ = _ := compress22_mul g h a ii _ _ hP
  change read (I (freeNumerator22 T .x)) = 2 * read Q - (read H)^2 ∧
    read (I (freeNumerator22 T .y)) = read H ∧ read (I (freeNumerator22 T .z)) = 2 * read J
  refine ⟨?_, congrArg read raw.2.1, ?_⟩
  · apply (eq_sub_iff_add_eq).2
    simpa only [addRead, squareRead, two_mul, pow_two] using congrArg read hx
  · simpa only [addRead, two_mul] using congrArg read hz

#print axioms originalZeroCartanPhysicalReturns22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
