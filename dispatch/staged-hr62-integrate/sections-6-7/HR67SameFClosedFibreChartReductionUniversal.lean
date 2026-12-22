import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecCancel
import HROriginalKMSpecHomFromCover

/-! The literal chart reduction has its actual affine-target factorization
property. A map from a scheme with reduced global sections to the
original ordinary chart factors uniquely through its own radical
quotient, by the verified Gamma–Spec existence and uniqueness carriers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomFromCover
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecHomBySections
universe u
variable {X Y : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U : X.Opens)

local instance nativeSameFReductionFactorChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

variable [IsReduced (Γ(Y, ⊤))]
  (g : Y ⟶ Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f U)))

private def nativeSameFClosedFibreChartReductionFactorSections :
    CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U) ⟶ Γ(Y, ⊤) := by
  let J := nativeSameFClosedFibreChartIdeal f U
  let Q := CommRingCat.of (NativeSameFClosedFibreChartRing f U)
  let q := Ideal.Quotient.mk J
  let θ : Q ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso Q).inv ≫ g.appTop
  refine CommRingCat.ofHom (Ideal.Quotient.lift J.radical (θ.hom.comp q) ?_)
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  have hq : q (x ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
  have h : IsNilpotent (θ.hom (q x)) := ⟨n, by rw [← map_pow, ← map_pow, hq, map_zero]⟩
  exact h.eq_zero

private theorem nativeSameFClosedFibreChartReductionFactorSections_reads :
    CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U) ≫
      nativeSameFClosedFibreChartReductionFactorSections f U g =
    (Scheme.ΓSpecIso (CommRingCat.of (NativeSameFClosedFibreChartRing f U))).inv ≫ g.appTop := by
  let r := nativeSameFClosedFibreChartReductionRead f U
  let P := CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U)
  let Q := CommRingCat.of (NativeSameFClosedFibreChartRing f U)
  let ψ : P ⟶ Γ(Y, ⊤) := nativeSameFClosedFibreChartReductionFactorSections f U g
  let θ : Q ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso Q).inv ≫ g.appTop
  change CommRingCat.ofHom r ≫ ψ = θ
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h : r (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U) x) =
      Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U).radical x :=
    nativeSameFClosedFibreChartReductionRead_mk f U x
  exact (congrArg (fun w : P => ψ.hom w) h).trans rfl

def nativeSameFClosedFibreChartReductionFactor :
    Y ⟶ Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U)) :=
  schemeMapToSpec Y (nativeSameFClosedFibreChartReductionFactorSections f U g)

theorem nativeSameFClosedFibreChartReductionFactor_reads :
    nativeSameFClosedFibreChartReductionFactor f U g ≫
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)) = g := by
  let Q := CommRingCat.of (NativeSameFClosedFibreChartRing f U)
  let P := CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U)
  let r : Q ⟶ P := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)
  let ψ : P ⟶ Γ(Y, ⊤) := nativeSameFClosedFibreChartReductionFactorSections f U g
  let m := nativeSameFClosedFibreChartReductionFactor f U g
  have hm : (Scheme.ΓSpecIso P).inv ≫ m.appTop = ψ := schemeMapToSpec_reads Y ψ
  change m ≫ Spec.map r = g
  apply affineTarget_coordinate_ext
  calc
    (Scheme.ΓSpecIso Q).inv ≫ (m ≫ Spec.map r).appTop =
        r ≫ ((Scheme.ΓSpecIso P).inv ≫ m.appTop) := by
      rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    _ = r ≫ ψ := congrArg (fun k => r ≫ k) hm
    _ = (Scheme.ΓSpecIso Q).inv ≫ g.appTop :=
      nativeSameFClosedFibreChartReductionFactorSections_reads f U g

theorem nativeSameFClosedFibreChartReductionFactor_unique
    (m : Y ⟶ Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f U)))
    (hm : m ≫ Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)) = g) :
    m = nativeSameFClosedFibreChartReductionFactor f U g := by
  let r := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U))
  letI : Mono r := nativeSameFClosedFibreChartReductionSpec_mono f U
  exact (cancel_mono r).mp (hm.trans (nativeSameFClosedFibreChartReductionFactor_reads f U g).symm)

#print axioms nativeSameFClosedFibreChartReductionFactor_reads
#print axioms nativeSameFClosedFibreChartReductionFactor_unique
end HigherReconstruction.D5ActualAffine
end
