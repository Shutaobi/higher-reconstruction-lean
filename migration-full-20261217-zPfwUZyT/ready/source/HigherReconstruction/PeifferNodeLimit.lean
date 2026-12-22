import HigherReconstruction.PeifferNodeApprox

/-! # Every Cauchy sequence has precisely one formal power series limit -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]
open AdicCompletion

abbrev Seq (k : Type u) [Field k] := AdicCauchySequence (origin k) (cone k)
abbrev Complete (k : Type u) [Field k] := AdicCompletion (origin k) (cone k)

theorem congruent (n : ℕ) (x y : cone k) :
    x ≡ y [SMOD ((origin k)^n • ⊤ : Ideal (cone k))] ↔ Below n (incl k x) (incl k y) := by
  rw [SModEq.sub_mem,←diff_iff]
  simp

def series (f : Seq k) : Triple k := PowerSeries.mk fun a =>
  PowerSeries.mk fun b => PowerSeries.mk fun l =>
    coord (l,a,b) (incl k (f (level (l,a,b)+1)))

theorem entry (f : Seq k) (p : Poly) :
    coord p (series f) = coord p (incl k (f (level p+1))) := by
  change coeff p.1 (coeff p.2.2 (coeff p.2.1 (series f))) = _
  rw [series,coeff_mk,coeff_mk,coeff_mk]

def assemble (f : Seq k) : Formal k :=
  ⟨series f, by
    change negBoth k (series f)=series f
    apply coord_ext
    intro p
    rw [coord_neg,entry,←coord_neg,incl_fixed]⟩

theorem at_limit (f : Seq k) (n : ℕ) : Below n (incl k (f n)) (assemble f).val := by
  intro p hp
  change coord p (incl k (f n)) = coord p (series f)
  rw [entry]
  exact ((congruent _ _ _).mp (f.property (show level p+1≤n by omega)) p (by omega)).symm

theorem required (f : Seq k) (x : Formal k)
    (h : ∀ n : ℕ, Below n (incl k (f n)) x.val) : assemble f=x := by
  apply Subtype.ext
  apply coord_ext
  intro p
  exact (entry f p).trans (h (level p+1) p (by omega))

theorem realizes [NeZero (2:k)] (x : Formal k) : ∃ f : Seq k, assemble f=x := by
  choose y hy using (fun n => approximate n x)
  have h : IsAdicCauchy (origin k) (cone k) y :=
    fun {m n} mn => (congruent _ _ _).mpr ((hy m).trans ((hy n).mono mn).symm)
  exact ⟨⟨y,h⟩,required _ x hy⟩

theorem same (f g : Seq k) :
    AdicCompletion.mk (origin k) (cone k) f =
    AdicCompletion.mk (origin k) (cone k) g ↔ assemble f=assemble g := by
  constructor
  · intro e
    apply required
    intro n
    apply Below.trans _ (at_limit g n)
    apply (congruent _ _ _).mp
    exact congrArg (fun u : Complete k => u.val n) e
  · intro e
    apply AdicCompletion.ext
    intro n
    have h := at_limit f n
    rw [e] at h
    exact (congruent _ _ _).mpr (h.trans (at_limit g n).symm)

#print axioms realizes
#print axioms same
end HigherReconstruction.ResidueDual.Node.Cech

