import HigherReconstruction.DiagonalSection31CFOriginalA5S2PositiveAdmissibleGerm31
import HigherReconstruction.DiagonalSection31CFOriginalFirstAerialChartOpen31

/-! Joint ambient admissibility for a genuine graph factor of S₂.
The transport to the actual inner graph is derived by dependent
elimination of Factor, not supplied as a choice of coordinates.
The scale and the first-aerial chart are both their original open
subsets of the real ambient product. The outer factor is fixed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical

def cf31A5PositiveFactorChart31 {a n : ℕ} (B : Factor a n) (ha : 0 < a) :
    OpenChart ℝ (a-1) n → B.X (K:=ℝ) := by
  cases B with
  | ground =>
    exact False.elim ((Nat.lt_irrefl 0) ha)
  | graph G =>
    exact fun x => x

theorem cf31A5PositiveFactorChart_continuous31 {a n : ℕ} (B : Factor a n) (ha : 0 < a) :
    letI : TopologicalSpace (B.X (K:=ℝ)) := cfRealActualFactorTopology31 (K:=ℝ) B
    Continuous (cf31A5PositiveFactorChart31 B ha) := by
  cases B with
  | ground => exact False.elim ((Nat.lt_irrefl 0) ha)
  | graph G =>
    change Continuous (fun x : OpenChart ℝ _ _ => x)
    exact continuous_id

theorem cf31A5PositiveFactorChart_point31 {a n : ℕ} (B : Factor a n) (ha : 0 < a)
    (x : OpenChart ℝ (a-1) n) (v : Fin (a - 1 + 1) ⊕ Fin n) :
    cfRealFactorPoint31 B (cf31A5PositiveFactorChart31 B ha x)
      (Sum.elim (fun i => .inl (Fin.cast (Nat.sub_add_cancel ha) i)) Sum.inr v) =
        point x.val v := by
  cases B with
  | ground => exact False.elim ((Nat.lt_irrefl 0) ha)
  | graph G =>
    cases v <;> rfl

namespace RealFace
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)

abbrev CF31A5PositiveAmbient31 :=
  Chart ℝ (F.aerials.card-1) F.grounds.card × ℝ

def cf31A5PositiveAmbientBasic31 : Set (CF31A5PositiveAmbient31 F) :=
  {z | z.1 ∈ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card ∧ 0 < z.2}

def cf31A5PositiveAmbientInput31 (ha : 0 < F.aerials.card)
    (y : (cfRealNearOuter31 F h).X (K:=ℝ)) (p : cf31A5PositiveAmbientBasic31 F) :
    CF31A5ActualPositiveInput31 F h :=
  ((cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha ⟨p.val.1,p.property.1⟩,y),
    ⟨p.val.2,p.property.2⟩)

theorem cf31A5PositiveAmbientInput_continuous31 (ha : 0 < F.aerials.card)
    (y : (cfRealNearOuter31 F h).X (K:=ℝ)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
      cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
    Continuous (cf31A5PositiveAmbientInput31 F h ha y) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
  let T := cf31A5PositiveAmbientBasic31 F
  have hx₀ : Continuous (fun p : T => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hx : Continuous (fun p : T => (⟨p.val.1,p.property.1⟩ :
      OpenChart ℝ (F.aerials.card-1) F.grounds.card)) :=
    hx₀.subtype_mk (fun p => p.property.1)
  have hi : Continuous (fun p : T =>
      cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha ⟨p.val.1,p.property.1⟩) :=
    (cf31A5PositiveFactorChart_continuous31 (cfRealNearInner31 F h) ha).comp hx
  have hs₀ : Continuous (fun p : T => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hs : Continuous (fun p : T => (⟨p.val.2,p.property.2⟩ : {s : ℝ // 0 < s})) :=
    hs₀.subtype_mk (fun p => p.property.2)
  exact (hi.prodMk continuous_const).prodMk hs

theorem cf31A5PositiveAmbientAdmissible_eventually31 (ha : 0 < F.aerials.card)
    (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (p : cf31A5PositiveAmbientBasic31 F)
    (hp : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y p)) :
    ∀ᶠ z : CF31A5PositiveAmbient31 F in 𝓝 p.val,
      ∃ hz : z ∈ cf31A5PositiveAmbientBasic31 F,
        cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y ⟨z,hz⟩) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
  let T := cf31A5PositiveAmbientBasic31 F
  let U : Set T := {q | cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y q)}
  have hU : IsOpen U := (cf31A5ActualPositiveAdmissible_open31 F h).preimage
    (cf31A5PositiveAmbientInput_continuous31 F h ha y)
  have hOpen : IsOpen (cf31A5PositiveAmbientBasic31 F) :=
    ((cf31ActualRealChartDomain_isOpen31 (F.aerials.card-1) F.grounds.card).preimage continuous_fst).inter
      ((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd)
  have hI : IsOpen ((Subtype.val : T → CF31A5PositiveAmbient31 F) '' U) :=
    hOpen.isOpenMap_subtype_val U hU
  have hpI : p.val ∈ (Subtype.val : T → CF31A5PositiveAmbient31 F) '' U := ⟨p,hp,rfl⟩
  filter_upwards [hI.mem_nhds hpI] with z hz
  obtain ⟨q,hq,rfl⟩ := hz
  exact ⟨q.property,hq⟩

#print axioms cf31A5PositiveFactorChart_continuous31
#print axioms cf31A5PositiveFactorChart_point31
#print axioms cf31A5PositiveAmbientInput_continuous31
#print axioms cf31A5PositiveAmbientAdmissible_eventually31
end RealFace
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
