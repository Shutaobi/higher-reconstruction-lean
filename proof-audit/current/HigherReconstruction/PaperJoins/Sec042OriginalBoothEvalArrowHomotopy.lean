import HigherReconstruction.HHPeriodDGMap
import HigherReconstruction.HHPeriodProduct
import HigherReconstruction.PaperJoins.Sec042OriginalBoothMixedClosedRepresentatives

noncomputable section
namespace HigherReconstruction.Periodic.Cat

open HigherReconstruction.BarCoderivation
universe u v w

variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : Cat.{u} O} {D : Cat.{u} U} [Enriched k C] [Enriched k D]
  {f : O → U} {F : Functor C D f} {A : DG k C} {L : DG k D}

/-- On the actual strict arrow at Q, record the mixed boundary comparing its
endomorphism with its sandwich at the specified object M. The same p, j and
degree -1 primitive work in every degree; inverses are only up to homotopy. -/
theorem originalBoothEvalArrowHomotopy42 (s : DG.Strict A L F) (Q : O) (M : U)
    (e : D.Iso (f Q) M 0) :
    ∃ (p : L.chain.Cy (f Q) M 0) (j : L.chain.Cy M (f Q) 0),
      (L.cohom (f Q) M 0 (L.chain.cls (f Q) M 0 p)).val = e.hom ∧
      (L.cohom M (f Q) 0 (L.chain.cls M (f Q) 0 j)).val = e.inv ∧
      ∃ c ∈ L.chain.raw.W (f Q) (f Q) (-1),
        L.chain.d (f Q) (f Q) c = L.chain.raw.mul p.val j.val - L.chain.raw.one (f Q) ∧
        ∀ (n : ℤ) (w : A.chain.Cy Q Q n),
          let y := (s.actual.cycles Q Q n w).val
          let t := L.chain.raw.mul y p.val
          let h := koszulSign k n • L.chain.raw.mul c t
          h ∈ L.chain.raw.W (f Q) M (n-1) ∧
          L.chain.d (f Q) M h =
            L.chain.raw.mul p.val (L.chain.raw.mul (L.chain.raw.mul j.val y) p.val) - t := by
  obtain ⟨p, j, hp, hj, hpj, _⟩ := originalBoothMark_closedRepresentatives L f Q M e
  have h0 : ∃ c ∈ L.chain.raw.W (f Q) (f Q) (-1),
      L.chain.d (f Q) (f Q) c = L.chain.raw.mul p.val j.val - L.chain.raw.one (f Q) :=
    (HigherReconstruction.Periodic.cls_eq (A := L.endDG (f Q)) (i := 0)
      (L.chain.mul p j) (L.chain.one (f Q))).mp hpj
  obtain ⟨c, hc, dc⟩ := h0
  refine ⟨p, j, hp, hj, c, hc, dc, ?_⟩
  intro n w
  let y := s.actual.cycles Q Q n w
  let t := L.chain.raw.mul y.val p.val
  have gp : p.val ∈ L.chain.raw.W (f Q) M 0 := p.property.1
  have gy : y.val ∈ L.chain.raw.W (f Q) (f Q) n := y.property.1
  have gt : t ∈ L.chain.raw.W (f Q) M n := L.chain.raw.mul_mem' gy gp (add_zero n)
  have dt : L.chain.d (f Q) M t = 0 := by
    have dp : L.chain.d (f Q) M p.val = 0 := p.property.2
    have dy : L.chain.d (f Q) (f Q) y.val = 0 := y.property.2
    change L.chain.d (f Q) M (L.chain.raw.mul y.val p.val) = 0
    rw [L.chain.leibniz y.val p.val gp, dp, dy, L.chain.raw.mul_zero,
      L.chain.raw.zero_mul, smul_zero, add_zero]
  have ss : koszulSign k n * koszulSign k n = 1 := by
    unfold koszulSign
    split <;> simp
  have subM (a b : L.chain.raw.Hom (f Q) (f Q)) :
      L.chain.raw.mul (a-b) t = L.chain.raw.mul a t - L.chain.raw.mul b t := by
    apply eq_sub_iff_add_eq.mpr
    rw [← L.chain.raw.add_mul, sub_add_cancel]
  change koszulSign k n • L.chain.raw.mul c t ∈ L.chain.raw.W (f Q) M (n-1) ∧
    L.chain.d (f Q) M (koszulSign k n • L.chain.raw.mul c t) =
      L.chain.raw.mul p.val (L.chain.raw.mul (L.chain.raw.mul j.val y.val) p.val) - t
  constructor
  · exact (L.chain.raw.space k (f Q) M (n-1)).smul_mem _
      (L.chain.raw.mul_mem' hc gt (by omega))
  · rw [map_smul, L.chain.leibniz c t gt, dt, L.chain.raw.mul_zero, zero_add,
      smul_smul, ss, one_smul, dc, subM, L.chain.raw.one_mul]
    change L.chain.raw.mul (L.chain.raw.mul p.val j.val) (L.chain.raw.mul y.val p.val) - t =
      L.chain.raw.mul p.val (L.chain.raw.mul (L.chain.raw.mul j.val y.val) p.val) - t
    rw [L.chain.raw.assoc p.val j.val (L.chain.raw.mul y.val p.val),
      L.chain.raw.assoc j.val y.val p.val]

#print axioms originalBoothEvalArrowHomotopy42

end HigherReconstruction.Periodic.Cat
