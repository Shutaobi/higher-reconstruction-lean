import HigherReconstruction.HRMarkedCFRealActualPositiveCollarContinuous31
import HigherReconstruction.HRMarkedCFRealActualNearGapTopology31
import HigherReconstruction.HRMarkedCFRealActualParentRawTangent31
import Mathlib.Topology.Algebra.Ring.Real

/-! Positive-scale admissibility of the same original S₂ raw collar,
in the actual joint factor topology. The zero-radius neighborhood
lemma does not give this statement at an arbitrary positive
admissible basepoint. We keep every labelled strict inequality and
reuse the actual original parent map on its admissible restriction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)

abbrev CF31A5ActualPositiveInput31 := CFRealActualPositiveCollarData31 (K:=ℝ) F h

def cf31A5ActualPositiveAdmissible31 (p : CF31A5ActualPositiveInput31 F h) : Prop :=
  cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
    p.1.1 p.1.2 (cfRealExactGroundMark31 F) p.2.val

theorem cf31A5ActualPositiveAdmissible_open31 :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
    IsOpen {p : CF31A5ActualPositiveInput31 F h | cf31A5ActualPositiveAdmissible31 F h p} := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
  let T := CF31A5ActualPositiveInput31 F h
  let q := cfRealExactGroundMark31 F
  let P (v : CFRealInnerVertex31 F) (p : T) := cfRealFactorPoint31 (cfRealNearInner31 F h) p.1.1 v
  let Q (v : CFRealOuterVertex31 F) (p : T) := cfRealFactorPoint31 (cfRealNearOuter31 F h) p.1.2 v
  have hx : Continuous (fun p : T => p.1.1) := continuous_fst.comp continuous_fst
  have hy : Continuous (fun p : T => p.1.2) := continuous_snd.comp continuous_fst
  have hs : Continuous (fun p : T => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hp (v : CFRealInnerVertex31 F) : Continuous (P v) :=
    (cfRealActualFactorPoint_continuous31 (K:=ℝ) _ v).comp hx
  have hq (v : CFRealOuterVertex31 F) : Continuous (Q v) :=
    (cfRealActualFactorPoint_continuous31 (K:=ℝ) _ v).comp hy
  let shift (i : Fin F.grounds.card) (p : T) :=
    (Q (.inr q) p).1 + p.2.val*(P (.inr i) p).1
  have hShift (i : Fin F.grounds.card) : Continuous (shift i) :=
    (continuous_fst.comp (hq (.inr q))).add (hs.mul (continuous_fst.comp (hp (.inr i))))
  let IA := Fin F.aerials.card × Fin (b+1-F.aerials.card)
  let IB := Fin F.grounds.card × {j : Fin (m-F.grounds.card+1) // j < q}
  let IC := Fin F.grounds.card × {j : Fin (m-F.grounds.card+1) // q < j}
  let A (i : IA) : Set T :=
    {p | p.2.val*(P (.inl i.1) p).2 < (Q (.inl i.2) p).2}
  let B (i : IB) : Set T :=
    {p | (Q (.inr i.2.val) p).1 < shift i.1 p}
  let C (i : IC) : Set T :=
    {p | shift i.1 p < (Q (.inr i.2.val) p).1}
  have hA (i : IA) : IsOpen (A i) :=
    isOpen_lt (hs.mul (continuous_snd.comp (hp (.inl i.1)))) (continuous_snd.comp (hq (.inl i.2)))
  have hB (i : IB) : IsOpen (B i) :=
    isOpen_lt (continuous_fst.comp (hq (.inr i.2.val))) (hShift i.1)
  have hC (i : IC) : IsOpen (C i) :=
    isOpen_lt (hShift i.1) (continuous_fst.comp (hq (.inr i.2.val)))
  have E : {p : T | cf31A5ActualPositiveAdmissible31 F h p} =
      (⋂ i,A i) ∩ ((⋂ i,B i) ∩ ⋂ i,C i) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro hP
      exact ⟨fun i => hP.1 i.1 i.2,fun i => hP.2.1 i.1 i.2.val i.2.property,
        fun i => hP.2.2 i.1 i.2.val i.2.property⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨fun i j => ha (i,j),fun i j hj => hb (i,⟨j,hj⟩),fun i j hj => hc (i,⟨j,hj⟩)⟩
  change IsOpen ({p : T | cf31A5ActualPositiveAdmissible31 F h p} : Set T)
  rw [E]
  exact (isOpen_iInter_of_finite hA).inter
    ((isOpen_iInter_of_finite hB).inter (isOpen_iInter_of_finite hC))

theorem cf31A5ActualPositiveAdmissible_eventually31 (p : CF31A5ActualPositiveInput31 F h)
    (hp : cf31A5ActualPositiveAdmissible31 F h p) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
    ∀ᶠ p' in 𝓝 p, cf31A5ActualPositiveAdmissible31 F h p' := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
  exact (cf31A5ActualPositiveAdmissible_open31 F h).mem_nhds hp

theorem cf31A5ActualPositiveCollar_rawOriginal31 (p : CF31A5ActualPositiveInput31 F h)
    (hp : cf31A5ActualPositiveAdmissible31 F h p) :
    cfOriginalRawPoint31 (cfRealActualNearConfig31 F h p.1.1 p.1.2 p.2.val p.2.property hp) =
      cfRealNearActualParentMap31 F h p := by
  funext v
  exact (cfRealNearParentRawPoint_reads31 F h p.1.1 p.1.2 p.2.val 0 none none
    p.2.property hp v).trans
      (cfRealNearDirectionPair_point31 F h p.1.1 p.1.2 p.2.val 0 none none v)

#print axioms cf31A5ActualPositiveAdmissible_open31
#print axioms cf31A5ActualPositiveAdmissible_eventually31
#print axioms cf31A5ActualPositiveCollar_rawOriginal31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
