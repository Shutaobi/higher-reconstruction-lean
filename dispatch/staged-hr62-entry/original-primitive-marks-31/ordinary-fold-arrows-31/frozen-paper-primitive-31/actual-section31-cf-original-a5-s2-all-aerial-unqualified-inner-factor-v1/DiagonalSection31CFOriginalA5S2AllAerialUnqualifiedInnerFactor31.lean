import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31
import Batteries.Tactic.OpenPrivate

/-! Each wholly internal retained subset of the literal all-aerial
S₂ insertion uses the same doubled first-aerial chart on its original
labels. The open configuration inequalities alone separate the
vertices. No assumption on the graph's escaping edges is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Topology Classical

open private cf31A5AllAerialAmbientInnerDoubled_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31
open private cf31A5AllAerialAmbientInnerMoments_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
variable (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)

theorem cf31A5AllAerialUnqualifiedInnerDoubled_injective31
    (z : CF31A5InnerAmbient31 F)
    (hz : z ∈ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card) :
    Function.Injective (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z) := by
  let U : CFConfPlus31 ℝ (F.aerials.card-1) F.grounds.card :=
    ⟨aerial z,fun j => z (.inr j),hz.1,hz.2.1,hz.2.2⟩
  let L := cf31A5AllAerialInternalLabel31 F ha hAll S hS
  have e : cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z =
      (fun i => cf31DoubleOpenPoint U (L i)) := by
    funext i
    have he (j : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
        (match j with
          | .inl t => aerial z t
          | .inr (.inl t) => bar (aerial z t)
          | .inr (.inr t) => (z (.inr t),0)) = cf31DoubleOpenPoint U j := by
      rcases j with j | (j | j) <;> rfl
    exact he (L i)
  rw [e]
  exact (cf31DoubleOpenPoint_injective U).comp
    (cf31A5AllAerialInternalLabel_injective31 F ha hAll S hS)

theorem cf31A5AllAerialUnqualifiedInnerRadius_pos31
    (z : CF31A5InnerAmbient31 F)
    (hz : z ∈ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card) :
    0 < cf31ARRTWClusterRadius31 (Finset.univ : Finset ↥S.val)
      (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z) := by
  have hcard : 1 < (Finset.univ : Finset ↥S.val).card := by
    rw [Finset.card_univ,Fintype.card_coe]
    exact S.property
  exact cf31ARRTWClusterRadius_pos31 _ hcard _
    (cf31A5AllAerialUnqualifiedInnerDoubled_injective31 F ha hAll S hS z hz)

theorem cf31A5AllAerialUnqualifiedInnerEllipsoid_contDiffOn31 {k : WithTop ℕ∞} :
    let O := actualRealChartDomain31 (F.aerials.card-1) F.grounds.card
    let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS
    let T : Finset ↥S.val := Finset.univ
    (∀ z ∈ O, 0 < cf31ARRTWClusterRadius31 T (v z)) ∧
      ContDiffOn ℝ k (fun z => cf31ARRTWClusterRadius31 T (v z)) O ∧
      ∀ j : ↥S.val, ContDiffOn ℝ k (fun z => cf31ARRTWClusterShape31 T (v z) j) O := by
  intro O v T
  let a (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterCenter31 T (v z)
  let M (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterMoment31 T (v z)
  let R (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterRadius31 T (v z)
  have pos (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : 0 < R z := by
    change 0 < cf31ARRTWClusterRadius31 T (v z)
    exact cf31A5AllAerialUnqualifiedInnerRadius_pos31 F ha hAll S hS z hz
  have hn (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : R z ≠ 0 := (pos z hz).ne'
  have hm (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : M z ≠ 0 :=
    (Real.sqrt_pos.mp (pos z hz)).ne'
  have hA : ContDiff ℝ k a :=
    (cf31A5AllAerialAmbientInnerMoments_contDiff31 F ha hAll S hS).1
  have hM : ContDiff ℝ k M :=
    (cf31A5AllAerialAmbientInnerMoments_contDiff31 F ha hAll S hS).2
  have hR : ContDiffOn ℝ k R O := hM.contDiffOn.sqrt hm
  refine ⟨pos,hR,?_⟩
  intro i
  let w (z : CF31A5InnerAmbient31 F) := v z i - a z
  have hw : ContDiffOn ℝ k w O :=
    ((cf31A5AllAerialAmbientInnerDoubled_contDiff31 F ha hAll S hS i).sub hA).contDiffOn
  have eq : (fun z => cf31ARRTWClusterShape31 T (v z) i) =
      fun z => ((w z).1 / R z,(w z).2 / R z) := by
    funext z
    apply Prod.ext
    · change (R z)⁻¹*(w z).1 = (w z).1 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (R z)⁻¹*(w z).2 = (w z).2 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  rw [eq]
  exact (hw.fst.fun_div hR hn).prodMk (hw.snd.fun_div hR hn)

#print axioms cf31A5AllAerialUnqualifiedInnerDoubled_injective31
#print axioms cf31A5AllAerialUnqualifiedInnerRadius_pos31
#print axioms cf31A5AllAerialUnqualifiedInnerEllipsoid_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
