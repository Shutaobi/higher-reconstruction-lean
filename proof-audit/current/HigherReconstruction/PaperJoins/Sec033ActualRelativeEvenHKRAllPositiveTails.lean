import HigherReconstruction.PaperJoins.Sec033OriginalHKRSingletonRelativeProjectionEtaSplit
import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionTrueChainRetraction
import HigherReconstruction.PaperJoins.Sec033ActualEtaFreePolyvectorSourceProjection
import HigherReconstruction.DiagonalNormalAtomDetect
import HigherReconstruction.OddRoofGridFirst

/-! Remark3.3 no-eta HKR is a genuine relative quasi-isomorphism on every
positive original filtered even tail, using the actual absolute HKR
chain, the chain retraction, and the exact literal singleton identity.
No new relative HKR theorem or comparison is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.Series
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I) (z : Weight.Labels I) (W : ℕ)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

theorem actualFirst_projection_eta_split33 (hW : 1<W) (p : ℤ) (x : Poly k I)
    (hx : x ∈ Weight.Pos k I W p) :
    evenRelativeProjection33 (actualFirst B z W p x) =
      actualFirst B z W p (Weight.etaFreeProjection33 x) := by
  let D : Poly k I →ₗ[k] Arrays B :=
    evenRelativeProjection33.comp (actualFirst B z W p) -
      (actualFirst B z W p).comp Weight.etaFreeProjection33
  have hD : D x = 0 := by
    apply vanishes_on_keys B W .even p p D hW
    · intro a b _ _
      exact map_add D a b
    · intro r y hr hy
      have h := (actualFirst_quasi B z W).closed hr hy
      have h' := (actualFirst_quasi B z W).closed hr (Weight.etaFreeProjection_space33 hy)
      exact (tail B .even (W:ℤ) r p).sub_mem
        (evenRelativeProjection_tail33 B h.1) h'.1
    · intro j t e hj
      subst p
      have hT : actualFirst B z W (Weight.deg j.s j.r) (keyAtom j t) = t • singleton B z j := by
        rw [Grid.key_scale j t,map_smul,← singleton_eq B z W j hj]
      change evenRelativeProjection33 (actualFirst B z W (Weight.deg j.s j.r) (keyAtom j t)) -
        actualFirst B z W (Weight.deg j.s j.r) (Weight.etaFreeProjection33 (keyAtom j t)) = 0
      rw [hT,map_smul,Weight.etaFreeProjection_keyAtom33,singleton_projection_eta_split33]
      split
      · rw [smul_zero,map_zero]
        exact sub_self _
      · rw [hT]
        exact sub_self _
    · exact hx
  exact sub_eq_zero.mp hD

theorem actualFirst_etaFree_balanced33 (hW : 1<W) (p : ℤ) (x : Poly k I)
    (hx : x ∈ Weight.Pos k I W p) (he : Weight.EtaFree33 x) :
    PeriodBalanced33 1 (actualFirst B z W p x) := by
  have h := actualFirst_projection_eta_split33 B z W hW p x hx
  rw [Weight.etaFreeProjection_id33 he] at h
  rw [← h]
  exact evenRelativeProjection_balanced33 _

/-- In the actual positive filtered even tail, every balanced closed
cochain has an eta-free HKR source lift and balanced actual primitive.
The output identity is on the original full array. -/
theorem actual_relative_HKR_even_lift33 (hW : 1<W) {p r : ℤ} (hr : 1≤r)
    {y : Arrays B} (hy : y ∈ tail B .even (W:ℤ) r p)
    (hb : PeriodBalanced33 1 y) (hc : dAt B .even p y = 0) :
    ∃ x ∈ Weight.space k I W p r, Weight.EtaFree33 x ∧
      ∃ t ∈ tail B .even (W:ℤ) r (p-1), PeriodBalanced33 1 t ∧
        actualFirst B z W p x + dAt B .even (p-1) t = y := by
  obtain ⟨x,hx,t,ht,h⟩ := (actualFirst_quasi B z W).lift hr hy hc
  refine ⟨Weight.etaFreeProjection33 x,Weight.etaFreeProjection_space33 hx,
    Weight.etaFreeProjection_etaFree33 x,evenRelativeProjection33 t,
    evenRelativeProjection_tail33 B ht,evenRelativeProjection_balanced33 _,?_⟩
  have e := congrArg evenRelativeProjection33 h
  have hcomm := actualFirst_projection_eta_split33 B z W hW p x (Weight.space_mono hr hx)
  have hchain := evenRelativeProjection_chain33 B (p-1) t
  change evenRelativeProjection33 (dAt B .even (p-1) t) =
    dAt B .even (p-1) (evenRelativeProjection33 t) at hchain
  simp only [map_add,hcomm,hchain,evenRelativeProjection_id33 hb] at e
  exact e

/-- Injectivity on the relative tail is inherited from the actual checked
absolute HKR injectivity, not a new relative cohomology premise. -/
theorem actual_relative_HKR_even_detect33 {p r : ℤ} (hr : 1≤r)
    {x : Poly k I} (hx : x ∈ Weight.space k I W p r)
    {b : Arrays B} (hb : b ∈ tail B .even (W:ℤ) r (p-1))
    (hc : actualFirst B z W p x = dAt B .even (p-1) b) : x = 0 :=
  (actualFirst_quasi B z W).detect hr hx hb hc

#print axioms actualFirst_projection_eta_split33
#print axioms actualFirst_etaFree_balanced33
#print axioms actual_relative_HKR_even_lift33
#print axioms actual_relative_HKR_even_detect33
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
