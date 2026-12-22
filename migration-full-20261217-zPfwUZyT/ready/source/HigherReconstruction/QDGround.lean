import HigherReconstruction.PDMultiplicative

/-!
# The deletion map onto the dual of tests with no admissible h-cut

The term "ground" here means the kernel of the first transposed
replacement, not the degree-zero term. The path calculation below
identifies precisely which paths lie in this subspace.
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

namespace Pieces
variable {P Q : Pieces k}

namespace Cuts
variable (a : Cuts P)


abbrev ground := LinearMap.ker (a.next 0).e

theorem d_ground {x : (P.word 0).V} (hx : x ∈ a.ground) :
    (P.word 0).data.d x ∈ a.ground := by
  have h := (a.next 0).anti x
  rw [LinearMap.mem_ker.mp hx,map_zero] at h
  exact (zero_add _).symm.trans h

def groundD : Module.End k a.ground :=
  ((P.word 0).data.d.comp a.ground.subtype).codRestrict a.ground (fun x => a.d_ground x.property)

def cut : P.At 0 →ₗ[k] Dual k a.ground := transpose a.ground.subtype

theorem cut_apply (l : P.At 0) (x : a.ground) : a.cut l x = l x.val := rfl

theorem cut_edge (y : P.At 1) : a.cut (a.faces.δ 0 y) = 0 := by
  apply LinearMap.ext;intro x
  change y ((a.next 0).e x.val) = 0
  rw [LinearMap.mem_ker.mp x.property,map_zero]

def survivor : Grading k (Dual k a.ground) where
  C n := ((P.term 0).C n).map a.cut
  d := transpose a.groundD
  sq := by
    intro l;apply LinearMap.ext;intro x
    have h : a.groundD (a.groundD x) = 0 := Subtype.ext ((P.word 0).data.sq x.val)
    rw [transpose_apply,transpose_apply,h,map_zero,LinearMap.zero_apply]
  shift := by
    rintro n _ ⟨l,hl,rfl⟩
    exact ⟨_,(P.term 0).shift hl,rfl⟩

def project : Chain a.faces.total a.survivor where
  f := a.cut.comp (LinearMap.proj 0)
  graded := by intro n x hx;exact ⟨x 0,hx 0,rfl⟩
  comm := by
    intro x
    change a.cut (a.faces.d x 0) = _
    rw [Faces.d_apply,map_add,cut_edge,add_zero]
    rfl

theorem projection (x : P.Total) : a.project.f x = a.cut (x 0) := rfl

theorem onto {n : ℤ} {x : Dual k a.ground} (hx : x ∈ a.survivor.C n) :
    ∃ y ∈ a.faces.total.C n, a.project.f y = x := by
  obtain ⟨l,hl,rfl⟩ := hx
  refine ⟨Pi.single 0 l,single_grade (P:=P) 0 hl,?_⟩
  rw [a.projection,Pi.single_eq_same]

theorem onto_all : Function.Surjective a.project.f := by
  intro x
  obtain ⟨l,hl⟩ := x.exists_extend
  refine ⟨Pi.single 0 l,?_⟩
  rw [a.projection,Pi.single_eq_same]
  exact hl

#print axioms project
#print axioms onto
#print axioms onto_all
end Cuts
end Pieces
end HigherReconstruction.PCDual

