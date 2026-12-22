import HigherReconstruction.PeifferNodeResidualJets

/-! # Identification of the actual complete local ideals
The partner is in split coordinates once its split indices have been
matched. No ring-isomorphism conclusion is present in the jet input. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Residual
open PowerSeries Division
universe u
variable {k : Type u} [Field k]

abbrev Disk (k : Type u) [Field k] := PowerSeries (Triple k)
def perturbed (h : O k) : Disk k := relation X + C (C (C h))
def ideal (h : O k) := Ideal.span {perturbed h}
abbrev LocalModel (h : O k) := Disk k ⧸ ideal h

theorem equation_eq {h : O k} (e : Matches h) :
    perturbed h = relation X := by
  rw [perturbed,vanish e,map_zero,map_zero,map_zero,add_zero]

theorem ideal_eq {h : O k} (e : Matches h) :
    ideal h = equation (X : PowerSeries (O k)) := by
  rw [ideal,equation_eq e]
  rfl

def align {h : O k} (e : Matches h) : Surface k ≃ₐ[k] LocalModel h :=
  Ideal.quotientEquivAlgOfEq k (ideal_eq e).symm

theorem align_mk {h : O k} (e : Matches h) (x : Disk k) :
    align e (π X x) = Ideal.Quotient.mk (ideal h) x := rfl

/-- Conditional branch of the ordinary splitting lemma. The residual
potential is specified before any contact evidence. The chart is needed
only at the indices (1,1,1), with the hyperbolic pair written as (u,-v). -/
structure Partner (k S : Type u) [Field k] [CommRing S] [Algebra k S] where
  β : Spine.Split
  dim : β.dim = 3
  h : split.residual = β.residual → O k
  order : ∀ e, X^3 ∣ h e
  chart : ∀ e, β = split → S ≃ₐ[k] LocalModel (h e)

namespace Partner
variable {S : Type u} [CommRing S] [Algebra k S] (b : Partner k S)

def Compared : Prop := ∃ e, Matches (b.h e)

theorem match_result (j : b.Compared) :
    b.β = split ∧ (∃ e, b.h e = 0 ∧ ideal (b.h e) = equation (X:PowerSeries (O k))) ∧
    Nonempty (Surface k ≃ₐ[k] S) := by
  obtain ⟨e,g⟩ := j
  have h := same b.β b.dim e
  exact ⟨h,⟨e,vanish g,ideal_eq g⟩,⟨(align g).trans (b.chart e h).symm⟩⟩

theorem recovery {R : Type u} [CommRing R] [Algebra k R] (a : Surface k ≃ₐ[k] R)
    (j : b.Compared) : Nonempty (R ≃ₐ[k] S) := by
  obtain ⟨g⟩ := (b.match_result j).2.2
  exact ⟨a.symm.trans g⟩

#print axioms match_result
#print axioms recovery
end Partner
end HigherReconstruction.ResidueDual.Node.Residual
