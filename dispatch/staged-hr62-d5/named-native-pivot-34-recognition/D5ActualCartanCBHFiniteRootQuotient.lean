import D5ActualCartanCBHFiniteRootMirrors
import D5GeoActualCartanFamilyMirrorProduct
import D5GeoActualCartanQuotientStalk
import HigherReconstruction.D5GeoCharts

/-! The moment-side root equation is intrinsic on the same Weyl
quotient. The remaining named moment input is the identification
of its actual commutative extending-corner fibres with the same
semiuniversal family, equipped with the CBH singularity criterion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u v w
variable {K : Type u} [Field K]

abbrev ActualCBHFiniteRootZero (b : Vec K) : Prop :=
  ∃ d : Vec ℕ, Simples.positive d ∧
    (∑ j : Index, (d j : K) * actualD5AffineMoment b (some j)) = 0

private theorem actualCartanMirror_weyl_iff {w : GL K} (hw : WeylMap w) (b : Vec K) :
    Mirror (w b) ↔ Mirror b := by
  have h := actualFamilyF_common_root_iff_mirror (w b)
  rw [actualCartanFamilyF_weyl hw b] at h
  exact h.symm.trans (actualFamilyF_common_root_iff_mirror b)

namespace QuotientMap
variable {B : Type v} (Q : QuotientMap K B)

def actualCBHFiniteRootAt (p : B) : Prop :=
  ∃ b : Vec K, Q.proj b = p ∧ ActualCBHFiniteRootZero b

theorem actualCBHFiniteRootAt_iff_disc (p : B) :
    Q.actualCBHFiniteRootAt p ↔ Q.disc p := by
  constructor
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, (actualD5AffineFiniteRootZero_iff_mirror b).mp hb⟩
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, (actualD5AffineFiniteRootZero_iff_mirror b).mpr hb⟩

theorem actualCBHFiniteRootAt_reads (p : B) (b : Vec K) (hb : Q.proj b = p) :
    Q.actualCBHFiniteRootAt p ↔ ActualCBHFiniteRootZero b := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨w, hw, e⟩ := (Q.fibres c b).mp (hc.trans hb.symm)
    have hm : Mirror (w c) := (actualCartanMirror_weyl_iff hw c).mpr
      ((actualD5AffineFiniteRootZero_iff_mirror c).mp h)
    rw [e] at hm
    exact (actualD5AffineFiniteRootZero_iff_mirror b).mpr hm
  · exact fun h => ⟨b, hb, h⟩

variable {U : Type w}

/-- This explicitly isolates the actual moment theorem: for the two
graded coordinates on the same base, the extending-corner finite
root criterion must describe the very same closed-stalk singularity.
No condition on the moment chart is inferred from geometry alone. -/
def actualCBHMomentChart (δ : K → U → U) (surface moment : U ≃ B)
    (hgrade : ∀ s u, moment (δ s u) = Q.dilation s (moment u))
    (hSameCBHFibre : ∀ u, Q.actualCBHFiniteRootAt (moment u) ↔
      Q.actualCartanSingularClosedAt (surface u)) :
    Chart Q δ (fun u => Q.actualCartanSingularClosedAt (surface u)) where
  marking := moment
  graded := hgrade
  locus := fun u => (Q.actualCBHFiniteRootAt_iff_disc (moment u)).symm.trans (hSameCBHFibre u)

#print axioms actualCBHFiniteRootAt_iff_disc
#print axioms actualCBHFiniteRootAt_reads
#print axioms actualCBHMomentChart
end QuotientMap
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
