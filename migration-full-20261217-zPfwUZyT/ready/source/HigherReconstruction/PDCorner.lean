import HigherReconstruction.PDHomotopy

/-!
# Actual kernels of (1−e) on test complexes

Closed degree-zero idempotents act by chain projections. The weak dual
of their range is identified by continuous split maps with exactly the
fixed space on duals, not with an ordinary cohomological projector.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

structure Idem (A : Discrete k V) extends Arrow A A where
  idem : ∀ x, f (f x) = f x

namespace Idem

variable (P : Idem A)

abbrev R := LinearMap.range P.f

theorem onR (x : P.R) : P.f x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  rw [←hy,P.idem]

def Rproj (n : ℤ) : Module.End k P.R :=
  P.f.rangeRestrict.comp ((A.proj n).comp P.R.subtype)

def Rd : Module.End k P.R :=
  P.f.rangeRestrict.comp (A.d.comp P.R.subtype)

theorem rproj_val (n : ℤ) (x : P.R) : (P.Rproj n x).val = A.proj n x.val := by
  change P.f (A.proj n x.val) = _
  rw [P.proj_comm,P.onR]

theorem rd_val (x : P.R) : (P.Rd x).val = A.d x.val := by
  change P.f (A.d x.val) = _
  rw [P.comm,P.onR]

def range : Discrete k P.R where
  C n := (A.C n).comap P.R.subtype
  proj := P.Rproj
  image := by
    intro n x
    change (P.Rproj n x).val ∈ A.C n
    rw [P.rproj_val]; exact A.image _ _
  onPiece := by
    intro m x hx n
    apply Subtype.ext
    rw [P.rproj_val,A.onPiece (show x.val ∈ A.C m from hx)]
    split <;> rfl
  cover := by
    let U := ⨆ n, (A.C n).comap P.R.subtype
    have h : ∀ x, P.f.rangeRestrict x ∈ U := by
      refine A.generate (fun x => P.f.rangeRestrict x ∈ U)
        (by simp) (fun _ _ p q => by simp only [map_add]; exact U.add_mem p q) ?_
      intro i x hx
      exact (le_iSup (fun n => (A.C n).comap P.R.subtype) i)
        (show P.f.rangeRestrict x ∈ (A.C i).comap P.R.subtype from P.graded hx)
    refine top_unique ?_;intro x _
    have he : P.f.rangeRestrict x.val = x := Subtype.ext (P.onR x)
    exact he ▸ h x.val
  nonpos := by
    intro n x hn hx
    exact Subtype.ext (A.nonpos hn (show x.val ∈ A.C n from hx))
  d := P.Rd
  sq := by
    intro x;apply Subtype.ext
    rw [P.rd_val,P.rd_val,A.sq];rfl
  shift := by
    intro n x hx
    change (P.Rd x).val ∈ A.C (n-1)
    rw [P.rd_val]
    exact A.shift hx

def into : Arrow P.range A where
  f := P.R.subtype
  graded h := h
  comm x := P.rd_val x

def onto : Arrow A P.range where
  f := P.f.rangeRestrict
  graded h := P.graded h
  comm x := by
    apply Subtype.ext
    change P.f (A.d x) = (P.Rd _).val
    rw [P.comm,P.rd_val];rfl

theorem into_onto (x : V) : P.into.f (P.onto.f x) = P.f x := rfl

theorem onto_into (x : P.R) : P.onto.f (P.into.f x) = x := Subtype.ext (P.onR x)

theorem fixed_iff (l : Dual k V) :
    P.toArrow.pc.f l = l ↔ ∃ m : Dual k P.R, P.onto.pc.f m = l := by
  constructor
  · intro h
    exact ⟨P.into.pc.f l, h⟩
  · rintro ⟨m,rfl⟩
    ext x
    rw [Arrow.pc_apply,Arrow.pc_apply,Arrow.pc_apply]
    exact congrArg m (Subtype.ext (P.idem x))

theorem dual_retract (l : Dual k P.R) : P.into.pc.f (P.onto.pc.f l) = l := by
  ext x
  rw [Arrow.pc_apply,Arrow.pc_apply,P.onto_into]

#print axioms range
#print axioms fixed_iff
#print axioms dual_retract
end Idem
end HigherReconstruction.PCDual

