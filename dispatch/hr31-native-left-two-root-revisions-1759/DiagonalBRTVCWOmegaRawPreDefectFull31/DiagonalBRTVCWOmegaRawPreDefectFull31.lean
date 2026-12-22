import HigherReconstruction.DiagonalBRTVCWOmegaRawPreDefectStage31

/-! The actual colimit left-witness ingredient: the raw right action
of a degree-zero family and its genuinely signed failure to commute
with the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPreFamily31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularHom (Limit rise j differential differential_j)
open BoundedExterior (exteriorSign)
open OmegaSourceShift31 (shiftSourceLinear31 preOrdinaryPlusOne31 preOrdinaryPlusOne_j31)
open BoundedSingularPreStage (pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem rawPre_natural31 (g : RawFamily0 A B) (q : ℤ) (s t : ℕ) (h : s ≤ t) :
    (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q t).comp (rise k B C q s t h) =
      (rise k A C q s t h).comp (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q s) :=
  GenericDiagram.natural_iterates k
    (fun n => transitionLinear k (A:=B) (B:=C) q n)
    (fun n => transitionLinear k (A:=A) (B:=C) q n)
    (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (fun n => LinearMap.ext fun a => rawPre_transition31 k (A:=A) (B:=B) (C:=C) g q n a)
    s t h

def rawPreFull31 (g : RawFamily0 A B) (q : ℤ) : Limit k B C q →ₗ[k] Limit k A C q :=
  Module.DirectLimit.map (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (rawPre_natural31 k (A:=A) (B:=B) (C:=C) g q)

theorem rawPreFull_j31 (g : RawFamily0 A B) (q : ℤ) (t : ℕ) (a : Carrier k B C t q) :
    rawPreFull31 k (A:=A) (B:=B) (C:=C) g q (j k B C q t a) =
      j k A C q t (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q t a) :=
  Module.DirectLimit.map_apply_of (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q)
    (rawPre_natural31 k (A:=A) (B:=B) (C:=C) g q) a

theorem rawPreFull_defect31 (g : RawFamily0 A B) (h : Chain A.cochain (shiftOne31 B).cochain)
    (hh : DefectPreEq31 g h) (q : ℤ) (x : Limit k B C q) :
    differential k A C q (rawPreFull31 k (A:=A) (B:=B) (C:=C) g q x) -
        rawPreFull31 k (A:=A) (B:=B) (C:=C) g (q+1) (differential k B C q x) =
      exteriorSign k q • preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q x := by
  have he : (differential k A C q).comp (rawPreFull31 k (A:=A) (B:=B) (C:=C) g q) -
      (rawPreFull31 k (A:=A) (B:=B) (C:=C) g (q+1)).comp (differential k B C q) =
      exteriorSign k q • preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change differential k A C q
        (rawPreFull31 k (A:=A) (B:=B) (C:=C) g q (j k B C q t a)) -
      rawPreFull31 k (A:=A) (B:=B) (C:=C) g (q+1) (differential k B C q (j k B C q t a)) =
      exteriorSign k q • preOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) h q (j k B C q t a)
    rw [rawPreFull_j31, differential_j, differential_j, rawPreFull_j31, preOrdinaryPlusOne_j31]
    change j k A C (q+1) t
        (stageDifferential k (A:=A) (B:=C) q t (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g q t a)) -
      j k A C (q+1) t (rawPreLinear31 k (A:=A) (B:=B) (C:=C) g (q+1) t
        (stageDifferential k (A:=B) (B:=C) q t a)) =
      exteriorSign k q • j k A C (q+1) t
        (pre k (A:=A) (B:=shiftOne31 B) (C:=C) h (q+1) t (shiftSourceLinear31 k B C q t a))
    rw [← map_sub, ← map_smul]
    exact congrArg (j k A C (q+1) t) (rawPre_total_defect31 k (C:=C) g h hh q t a)
  exact LinearMap.congr_fun he x

#print axioms rawPreFull_j31
#print axioms rawPreFull_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaRawPreFamily31
end
