import HigherReconstruction.DiagonalBRTVCWBoundedSingularStageComplex
import HigherReconstruction.DiagonalBRTVSYStalkGenericDiagram
import Mathlib.Algebra.Colimit.Module

/-! The actual full singular Yoneda Hom complex on bounded coherent
endpoints: take the degreewise module direct limit of the signed Ω
stages. The canonical first Yoneda ingress is the very same stage-zero
injection in all degrees; no enrichment composition is asserted. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles H cls onH onH_cls)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex stageChain stage_zero_d firstIngress)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev rise (A B : BoundedCoh R) (q : ℤ) :=
  GenericDiagram.rise k (fun t => (stageChain k A B t).app q)

abbrev Limit (A B : BoundedCoh R) (q : ℤ) :=
  Module.DirectLimit (fun t => Carrier k A B t q) (rise k A B q)

def j (A B : BoundedCoh R) (q : ℤ) (t : ℕ) : Carrier k A B t q →ₗ[k] Limit k A B q :=
  Module.DirectLimit.of k ℕ (fun s => Carrier k A B s q) (rise k A B q) t

theorem differential_natural (A B : BoundedCoh R) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    ((stageComplex k A B t).d q).comp (rise k A B q s t h) =
      (rise k A B (q+1) s t h).comp ((stageComplex k A B s).d q) := by
  exact GenericDiagram.natural_iterates k
    (fun n => (stageChain k A B n).app q)
    (fun n => (stageChain k A B n).app (q+1))
    (fun n => (stageComplex k A B n).d q)
    (fun n => LinearMap.ext fun x => (stageChain k A B n).comm q x) s t h

def differential (A B : BoundedCoh R) (q : ℤ) : Limit k A B q →ₗ[k] Limit k A B (q+1) :=
  Module.DirectLimit.map (fun t => (stageComplex k A B t).d q) (differential_natural k A B q)

theorem differential_j (A B : BoundedCoh R) (q : ℤ) (t : ℕ) (x : Carrier k A B t q) :
    differential k A B q (j k A B q t x) =
      j k A B (q+1) t ((stageComplex k A B t).d q x) :=
  Module.DirectLimit.map_apply_of (fun s => (stageComplex k A B s).d q) (differential_natural k A B q) x

theorem differential_square (A B : BoundedCoh R) (q : ℤ) :
    (differential k A B (q+1)).comp (differential k A B q) = 0 := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro x
  change differential k A B (q+1) (differential k A B q (j k A B q t x)) = 0
  rw [differential_j, differential_j, (stageComplex k A B t).dd q x, map_zero]

def cochain (A B : BoundedCoh R) : Cochain.{u,u} k where
  X := Limit k A B
  d := differential k A B
  dd q x := LinearMap.congr_fun (differential_square k A B q) x

def ofStage (A B : BoundedCoh R) (t : ℕ) : Chain (stageComplex k A B t) (cochain k A B) where
  app q := j k A B q t
  comm q x := differential_j k A B q t x

/-- Actual stage-zero inclusion from the full original first Yoneda
complex into the full singular Hom complex, on the literal objects. -/
def firstIota (A B : BoundedCoh R) : Chain (BoundedFirstY.cochain k A B) (cochain k A B) :=
  Chain.comp (ofStage k A B 0) (firstIngress k A B)

theorem firstIota_apply (A B : BoundedCoh R) (q : ℤ) (a : BoundedTheta.Carrier k A B q) :
    (firstIota k A B).app q a = j k A B q 0 a := rfl

variable {A B : BoundedCoh R}

def thetaCycle (f : Chain A.cochain B.cochain) : cycles (cochain k A B) 0 :=
  ⟨j k A B 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) f), LinearMap.mem_ker.mpr (by
    change differential k A B 0 (j k A B 0 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) f)) = 0
    rw [differential_j, stage_zero_d]
    have hf : (BoundedFirstY.cochain k A B).d 0 (BoundedTheta.thetaChain k (A:=A) (B:=B) f) = 0 :=
      LinearMap.mem_ker.mp (BoundedFirstY.thetaCycle k (A:=A) (B:=B) f).property
    rw [hf, map_zero])⟩

theorem firstIota_thetaClass (f : Chain A.cochain B.cochain) :
    onH (firstIota k A B) 0 (BoundedFirstY.thetaClass k (A:=A) (B:=B) f) =
      cls (cochain k A B) 0 (thetaCycle k (A:=A) (B:=B) f) := by
  unfold BoundedFirstY.thetaClass
  rw [onH_cls]
  exact congrArg (cls (cochain k A B) 0) (Subtype.ext rfl)

#print axioms differential_natural
#print axioms differential_square
#print axioms firstIota_apply
#print axioms firstIota_thetaClass
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
