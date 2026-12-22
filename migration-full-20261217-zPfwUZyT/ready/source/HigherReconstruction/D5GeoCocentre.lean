import HigherReconstruction.D5GeoTraceIdentity
import HigherReconstruction.D5GeoCentral

/-!
# Projection to the actual topological cocentre

The closure is taken in the quotient topology on A. We prove the
identity in the module A / closure([A,A]); in particular products of
classes are not needed, and existence of traces separating them is
not an extra hypothesis.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R] (I : Ideal R) (b : Weyl.Vec R)

def cut (n : ℕ) : Submodule R (A I b) :=
  ((level I n).restrictScalars R).map (π I b).toLinearMap

theorem mem_cut (x : A I b) (n : ℕ) :
    x ∈ cut I b n ↔ ∃ y ∈ level I n, π I b y = x := Iff.rfl

theorem antitone : Antitone (cut I b) := by
  intro n m h x hx
  obtain ⟨y,hy,rfl⟩ := (mem_cut _ _ _ _).mp hx
  exact (mem_cut _ _ _ _).mpr ⟨_,level_antitone I h hy,rfl⟩

theorem closed_zero (x : A I b) (h : ∀ n, x ∈ cut I b n) : x = 0 := by
  obtain ⟨a,rfl⟩ := surj I b x
  rw [vanish,closed,Submodule.mem_iInf]
  intro n
  obtain ⟨y,hy,he⟩ := (mem_cut _ _ _ _).mp (h n)
  have hz : a-y ∈ closed I b := (vanish _ _ _).mp (by rw [map_sub,he,sub_self])
  have ha : a-y ∈ jet I b n := iInf_le (jet I b) n hz
  have hb : y ∈ jet I b n := (le_sup_right : level I n ≤ jet I b n) hy
  simpa only [sub_add_cancel] using (jet I b n).add_mem ha hb

def comms : Submodule R (A I b) :=
  Submodule.span R {z | ∃ x y : A I b, z = x*y - y*x}

def commClosure : Submodule R (A I b) := ⨅ n, comms I b ⊔ cut I b n

abbrev Cocentre := A I b ⧸ commClosure I b
def tr : A I b →ₗ[R] Cocentre I b := (commClosure I b).mkQ

theorem cyclic (x y : A I b) : tr I b (x*y) = tr I b (y*x) := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine (show comms I b ≤ commClosure I b from le_iInf fun _ => le_sup_left) ?_
  exact Submodule.subset_span ⟨x,y,rfl⟩

def diagA (a : Weyl.Vec R) : A I b := π I b (diag (Weyl.momentE a))

theorem class_diag (a : Weyl.Vec R) :
    tr I b (diagA I b a) = (diagram I b).eval (tr I b) (Weyl.momentE a) := by
  simp only [diagA,diag,map_add,map_smul,Diagram.eval];rfl

theorem diag_zero (h : R) (hh : h+h=1) : tr I b (diagA I b b) = 0 := by
  rw [class_diag]
  exact (diagram I b).linear_zero _ (cyclic I b) h hh

theorem diag_cube (h : R) (hh : h+h=1) :
    tr I b (diagA I b (fun i => b i^3)) = 0 := by
  rw [class_diag]
  exact (diagram I b).cubic_zero _ (cyclic I b) h hh

theorem class_z (h : R) (hh : h+h=1) (opp : b 1 = -b 0) :
    tr I b ((diagram I b).z h) = h • tr I b (diagA I b (Diagram.qDiv b)) := by
  rw [class_diag]
  exact (diagram I b).trace_z _ (cyclic I b) h hh opp

namespace Disk
variable {K : Type*} [Field K] [CharZero K] (c : K)

theorem class_cycle :
    tr (ideal K) (Weyl.diskArc c) (cycle c) =
    (half : GenericDoubleRoot.Base K) • tr (ideal K) (Weyl.diskArc c) (diagA (ideal K) (Weyl.diskArc c)
      (Diagram.qDiv (Weyl.diskArc c))) :=
  class_z _ _ _ halves (sign c)

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
