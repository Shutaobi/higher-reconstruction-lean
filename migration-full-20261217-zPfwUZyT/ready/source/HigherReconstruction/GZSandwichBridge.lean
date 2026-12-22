
import HigherReconstruction.GZSandwichDegreeImage
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Topology
open scoped Classical
universe u
variable {k I J L : Type u} [Field k] {q : GradedQuiver I J}

def extendDegree {S : Type u} (g : S → ℤ) (n : ℤ) (x : {p : S // g p = n} → k) : S → k :=
  fun p => if h : g p = n then x ⟨p,h⟩ else 0

@[simp] theorem extendDegree_apply {S : Type u} (g : S → ℤ) (n : ℤ) (x : {p : S // g p = n} → k)
    (p : {p : S // g p = n}) :
    extendDegree g n x p.val = x p := dif_pos p.property

theorem diff_degree_image (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    Set.range (RowFinite.act (differentialDegreeRows E n)) =
      Set.range (fun x : PathDegree q n → k => fun p : PathDegree q (n+1) =>
        E.d (extendDegree (degree I J q) n x) p.val) := by
  have h (x : PathDegree q n → k) :
      RowFinite.act (differentialDegreeRows E n) x =
        fun p : PathDegree q (n+1) => E.d (extendDegree (degree I J q) n x) p.val := by
    funext p
    simpa only [extendDegree_apply] using
      differential_degree_apply E n (extendDegree (degree I J q) n x) p
  congr 1
  exact funext h

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

theorem diff_degree_closed_actual (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    IsClosed (Set.range (fun x : PathDegree q n → k => fun p : PathDegree q (n+1) =>
      E.d (extendDegree (degree I J q) n x) p.val)) := by
  rw [← diff_degree_image]
  exact differential_degree_closed E n

omit [T2Space k] in
theorem diff_degree_strict_actual (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    IsQuotientMap (fun x : PathDegree q n → k =>
      (⟨(fun p : PathDegree q (n+1) => E.d (extendDegree (degree I J q) n x) p.val),⟨x,rfl⟩⟩ :
        Set.range (fun y : PathDegree q n → k => fun p : PathDegree q (n+1) =>
          E.d (extendDegree (degree I J q) n y) p.val))) := by
  have h (x : PathDegree q n → k) :
      RowFinite.act (differentialDegreeRows E n) x =
        fun p : PathDegree q (n+1) => E.d (extendDegree (degree I J q) n x) p.val := by
    funext p
    simpa only [extendDegree_apply] using
      differential_degree_apply E n (extendDegree (degree I J q) n x) p
  have H := funext h
  change IsQuotientMap (Set.rangeFactorization (fun (x : PathDegree q n → k) (p : PathDegree q (n+1)) =>
    E.d (extendDegree (degree I J q) n x) p.val))
  rw [← H]
  exact RowFinite.quotient_range (differentialDegreeRows E n)

theorem diff_degree_finite_closure (E : CoefficientDifferential (k:=k) q) (n : ℤ) :
    Set.range (fun x : PathDegree q n → k => fun p : PathDegree q (n+1) =>
      E.d (extendDegree (degree I J q) n x) p.val) =
    closure (Set.range (fun x : PathDegree q n →₀ k => fun p : PathDegree q (n+1) =>
      E.d (extendDegree (degree I J q) n x) p.val)) := by
  have h (x : PathDegree q n → k) :
      RowFinite.act (differentialDegreeRows E n) x =
        fun p : PathDegree q (n+1) => E.d (extendDegree (degree I J q) n x) p.val := by
    funext p
    simpa only [extendDegree_apply] using
      differential_degree_apply E n (extendDegree (degree I J q) n x) p
  rw [← diff_degree_image]
  have he : (fun (x : PathDegree q n →₀ k) (p : PathDegree q (n+1)) =>
      E.d (extendDegree (degree I J q) n x) p.val) =
      (fun x : PathDegree q n →₀ k => RowFinite.act (differentialDegreeRows E n) x) :=
    funext fun x => (h x).symm
  rw [he]
  exact (row_image_closure (differentialDegreeRows E n)).symm

#print axioms diff_degree_finite_closure
#print axioms diff_degree_closed_actual
#print axioms diff_degree_strict_actual
end HigherReconstruction.PCDual.GZ.Literal

