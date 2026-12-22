import HigherReconstruction.D5GeoCompletedChartFamilies
import HigherReconstruction.D5GeoCompletedChartCorners

/-! Compare two arbitrary parameters in one theorem. The two Cartan
algebras on O are installed *separately*, so there is no accidental
assumption that parameter c = parameter d. This identifies only the
marked central cuts, not the two threefold germs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K]
    {N P : Type u}
    [AddCommGroup N] [Module (Cartan K) N] [Module (Ambient K) N]
    [IsScalarTower (Cartan K) (Ambient K) N]
    [AddCommGroup P] [Module (Cartan K) P] [Module (Ambient K) P]
    [IsScalarTower (Cartan K) (Ambient K) P]

def arcScalar (c : K) : Algebra (Cartan K) (Base K) := (parameter c).toAlgebra

abbrev CutAt (c : K) (h : OnFamily (K:=K) N) : Type u :=
  letI := arcScalar c
  letI := diskModule c rfl h
  Time.Mod (Local.time c) (Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] N))

def readAt (c : K) (h : OnFamily (K:=K) N) : CutAt c h ≃+ centralRing K ⊗[Ambient K] N :=
  letI := arcScalar c
  familyCut c rfl h

def insertAt (c : K) (h : OnFamily (K:=K) N) (x : N) : CutAt c h :=
  letI := arcScalar c
  letI := diskModule c rfl h
  Time.reduce (Local.time c) _ ((1 : Local.BaseRing c) ⊗ₜ[Surface c]
    ((1 : Base K) ⊗ₜ[Cartan K] x))

theorem readAt_insert (c : K) (h : OnFamily (K:=K) N) (x : N) :
    readAt c h (insertAt c h x) = (1 : centralRing K) ⊗ₜ[Ambient K] x :=
  letI := arcScalar c
  family_original c rfl h x

def mapAt (c : K) (h : OnFamily (K:=K) N) (h' : OnFamily (K:=K) P)
    (f : N →ₗ[Ambient K] P) : CutAt c h →+ CutAt c h' :=
  letI := arcScalar c
  letI := diskModule c rfl h
  letI := diskModule c rfl h'
  (Time.cut (Local.time c) ((familyRestriction c rfl h h' f).baseChange (Local.BaseRing c))).toAddMonoidHom

theorem readAt_map (c : K) (h : OnFamily (K:=K) N) (h' : OnFamily (K:=K) P)
    (f : N →ₗ[Ambient K] P) (x : CutAt c h) :
    readAt c h' (mapAt c h h' f x) = f.baseChange (centralRing K) (readAt c h x) :=
  letI := arcScalar c
  family_natural c rfl h h' f x

/-- Canonical comparison using the common marked central tensor. -/
def across (c d : K) (h : OnFamily (K:=K) N) : CutAt c h ≃+ CutAt d h :=
  (readAt c h).trans (readAt d h).symm

theorem read_across (c d : K) (h : OnFamily (K:=K) N) (x : CutAt c h) :
    readAt d h (across c d h x) = readAt c h x :=
  (readAt d h).apply_symm_apply _

theorem across_original (c d : K) (h : OnFamily (K:=K) N) (x : N) :
    across c d h (insertAt c h x) = insertAt d h x := by
  apply (readAt d h).injective
  rw [read_across,readAt_insert,readAt_insert]

theorem across_natural (c d : K) (h : OnFamily (K:=K) N) (h' : OnFamily (K:=K) P)
    (f : N →ₗ[Ambient K] P) (x : CutAt c h) :
    across c d h' (mapAt c h h' f x) = mapAt d h h' f (across c d h x) := by
  apply (readAt d h').injective
  rw [read_across,readAt_map,readAt_map,read_across]

theorem across_cocycle (c d e : K) (h : OnFamily (K:=K) N) (x : CutAt c h) :
    across d e h (across c d h x) = across c e h x := by
  apply (readAt e h).injective
  rw [read_across,read_across,read_across]

#print axioms readAt_insert
#print axioms readAt_map
#print axioms across_original
#print axioms across_natural
#print axioms across_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! There really are two independently marked arcs and one common
central algebra, with all original projectors and their corners.
There is no hypothesis identifying the Cartan scalar maps for c,d. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 10000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K]
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]

abbrev FullAt (c : K) (h : OnFamily (K:=K) Γ) : Type u :=
  letI := arcScalar c
  letI := familyAlgebra c rfl h
  Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] Γ)

def projectAt (c : K) (h : OnFamily (K:=K) Γ) : Γ →+* FullAt c h :=
  letI := arcScalar c
  letI := familyAlgebra c rfl h
  originalSection c (Γ:=Γ)

def reductionAt (c : K) (h : OnFamily (K:=K) Γ) :
    Time.MarkedSpecialization (Γ:=FullAt c h) (Δ:=centralRing K ⊗[Ambient K] Γ) (timeMap c) :=
  letI := arcScalar c
  letI := familyAlgebra c rfl h
  letI := familyTower c rfl h
  (actualPointed c rfl (familyCoordinates c rfl h)).reduction

#print axioms reductionAt

theorem reductionAt_original (c : K) (h : OnFamily (K:=K) Γ) (x : Γ) :
    (reductionAt c h).red (projectAt c h x) = (1:centralRing K) ⊗ₜ[Ambient K] x :=
  letI := arcScalar c
  letI := familyAlgebra c rfl h
  letI := familyTower c rfl h
  (actualPointed c rfl (familyCoordinates c rfl h)).original x

theorem same_mark_across (c d : K) (h : OnFamily (K:=K) Γ) (x : Γ) :
    (reductionAt c h).red (projectAt c h x) = (reductionAt d h).red (projectAt d h x) := by
  rw [reductionAt_original,reductionAt_original]

theorem same_corner_across (c d : K) (h : OnFamily (K:=K) Γ) (a b : Γ)
    (x : FullAt c h) (y : FullAt d h) (xy : (reductionAt c h).red x = (reductionAt d h).red y) :
    (reductionAt c h).red (projectAt c h a * x * projectAt c h b) =
      (reductionAt d h).red (projectAt d h a * y * projectAt d h b) := by
  simp only [map_mul,reductionAt_original,xy]

theorem lifts_corner_across (c d : K) (h : OnFamily (K:=K) Γ) (a b : Γ)
    (x : FullAt c h) : ∃ y : FullAt d h,
    (reductionAt c h).red (projectAt c h a * x * projectAt c h b) =
      (reductionAt d h).red (projectAt d h a * y * projectAt d h b) := by
  obtain ⟨y,hy⟩ := (reductionAt d h).onto ((reductionAt c h).red x)
  exact ⟨y,same_corner_across c d h a b x y hy.symm⟩

#print axioms same_mark_across
#print axioms same_corner_across
#print axioms lifts_corner_across
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
