import HigherReconstruction.DiagonalBRTVQuotient
import HigherReconstruction.FDWeak

/-! Pullback of the actual regular-sequence ideal along the fixed hypersurface
presentation. The original defining equation is the first cut, hence the
last entry of the original tail-first sequence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic

universe u v w

private theorem depthScalarCons_mem_iff31 {S : Type u} [CommRing S]
    (t : S) (l : List S) (x : S) :
    x ∈ Depth.ideal (t :: l) ↔ ∃ z ∈ Depth.ideal l, ∃ b : S, z + t * b = x := by
  have h : x ∈ Depth.part (t :: l) S ↔
      ∃ z ∈ Depth.part l S, ∃ b : S, z + t • b = x :=
    Depth.cons (M := S) t l x
  rw [Depth.scalar (t :: l), Depth.scalar l] at h
  constructor
  · intro hx
    obtain ⟨z, hz, b, e⟩ := h.mp hx
    exact ⟨z, hz, b, by simpa only [smul_eq_mul] using e⟩
  · rintro ⟨z, hz, b, e⟩
    exact h.mpr ⟨z, hz, b, by simpa only [smul_eq_mul] using e⟩

theorem depthIdeal_map_mem_iff31 {k : Type u} {I : Type v} {R : Type w}
    [Field k] [CommRing R] [Algebra k R] {F : P k I}
    (s : Fibre k R F) (l : List (P k I)) (x : P k I) :
    s.π x ∈ Depth.ideal (l.map s.π) ↔ x ∈ Depth.ideal (l ++ [F]) := by
  induction l generalizing x with
  | nil =>
      change s.π x ∈ (⊥ : Ideal R) ↔
        x ∈ ((⊥ : Ideal (P k I)) ⊔ Ideal.span ({F} : Set (P k I)))
      simpa only [bot_sup_eq, Submodule.mem_bot] using (s.eq_zero x)
  | cons t l ih =>
      rw [List.map_cons, List.cons_append]
      constructor
      · intro hx
        obtain ⟨z, hz, b, hb⟩ :=
          (depthScalarCons_mem_iff31 (s.π t) (l.map s.π) (s.π x)).mp hx
        obtain ⟨c, hc⟩ := s.onto b
        have he : s.π (x - t * c) = z := by
          rw [map_sub, map_mul, hc, ← hb, add_sub_cancel_right]
        have ht : s.π (x - t * c) ∈ Depth.ideal (l.map s.π) := by
          rw [he]
          exact hz
        exact (depthScalarCons_mem_iff31 t (l ++ [F]) x).mpr
          ⟨x - t * c, (ih _).mp ht, c, sub_add_cancel _ _⟩
      · intro hx
        obtain ⟨z, hz, b, hb⟩ := (depthScalarCons_mem_iff31 t (l ++ [F]) x).mp hx
        refine (depthScalarCons_mem_iff31 (s.π t) (l.map s.π) (s.π x)).mpr
          ⟨s.π z, (ih z).mpr hz, s.π b, ?_⟩
        simpa only [map_add, map_mul] using congrArg (fun y : P k I => s.π y) hb

#print axioms depthIdeal_map_mem_iff31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
