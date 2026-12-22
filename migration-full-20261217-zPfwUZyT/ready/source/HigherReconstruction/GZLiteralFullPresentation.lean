import HigherReconstruction.GZLiteralOriginalTheorem
import HigherReconstruction.NBMin
/-! # Literal §6 marked coefficient arrow as the full §7 presentation
The CY theorem/weak equivalence remains a named input on the literal
original algebra, not an assumed equivalence of the final dg quotients. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open PCDual PCDual.Unbounded PCDual.Ordinary PCDual.Joint PCDual.Handoff
open PCDual.GZ PCDual.GZ.Literal PCDual.GZ.Jacobi CompletedQuotient
open CompletedGinzburg Moser
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
  [IsAdicComplete (maximalIdeal R) R]
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 12000

/-- Before deleting the distinguished free vertex, retain the concrete
normal potential, signed generator equations and continuous marked arrow
into the original End algebra. Quasi-isomorphy is the only model
comparison premise here; no final quotient zigzag is supplied. -/
def HasLiteralPresentation (M : Type) [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [Module.Finite R M]
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))) : Prop :=
  letI := residueFinite res
  let X := (C R M).data k
  ∃ (I J : Type) (fi : Fintype I) (fin : Fintype J) (q : GradedQuiver I J) (e : I)
    (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
    (v : I → _),
    letI := fi
    letI := fin
    Normal q W ∧
    (∀ a p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p) ∧
    (∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) ∧
    ∃ (F : OriginalArrow R E v) (free : v e = X.e) (complete : (∑ i, v i) = 1),
      CompletedFiltration.QuasiIso ((F.zero X e free complete).extend (start_single R X)).chain

theorem HasLiteralPresentation.full
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (h : HasLiteralPresentation M res) : FullPresentation M res := by
  letI := residueFinite res
  obtain ⟨I,J,fi,fj,q,e,W,E,v,hn,hr,ht,F,hfree,hcomplete,hqi⟩ := h
  letI := fi
  letI := fj
  let X := (C R M).data k
  let u : CoefficientArrow E e (Canonical.start R X) :=
    (F.zero X e hfree hcomplete).extend (start_single R X)
  exact ⟨I,J,fj,q,e,W,E.differential.pc e,⟨backwardMarked R X (u.raw hqi)⟩,
    ⟨presentation e E W hn hr ht⟩⟩

theorem model_from_literal_min {A J : Type} [Ring A] [Algebra k A] [Fintype J]
    (q : MinPres k J A)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (h : HasLiteralPresentation M res) (φ : (C R M).A k ≃ₐ[k] A) :
    Extension.Model (Source.dg ((C R M).data k)) :=
  model_from_min q res (h.full res) φ

#print axioms HasLiteralPresentation.full
#print axioms model_from_literal_min
end HigherReconstruction.FiniteQuotient.Recognition

