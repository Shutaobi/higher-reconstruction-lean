import D5GeoActualCartanFibreGeometricDiscriminantSplit
import HROriginalKMRegularSpecStalk

/-! The local-ring discriminant reads the actual closed stalks of the
literal Cartan fibre scheme. In particular, the mathematical inputs
are exactly the previous named rational Jacobian and closed residue
theorems, not an additional point or geometry comparison. -/
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K]

abbrev ActualCartanFibreSpec (b : Vec K) : Scheme :=
  Spec (CommRingCat.of (ActualCartanFibreRing b))

theorem actualCartanFibreSpec_regularStalk_iff (b : Vec K) (x : ActualCartanFibreSpec b) :
    SchemeRegularStalkAt (ActualCartanFibreSpec b) x ↔
      ActualCartanPrimeLocalRegular b x.asIdeal x.isPrime := by
  let R := CommRingCat.of (ActualCartanFibreRing b)
  let q : PrimeSpectrum R := x
  let p : Ideal R := q.asIdeal
  letI : p.IsPrime := q.isPrime
  letI := (ActualCartanFibreSpec b).isLocalRing x
  let e : ((ActualCartanFibreSpec b).presheaf.stalk x) ≃+* Localization.AtPrime p :=
    (StructureSheaf.stalkIso R q).commRingCatIsoToRingEquiv
  exact ⟨regularLocalRingByDimension_across e, regularLocalRingByDimension_across e.symm⟩

def ActualCartanFibreSingularClosedStalk (b : Vec K) : Prop :=
  ∃ x : ActualCartanFibreSpec b, IsClosed ({x} : Set (ActualCartanFibreSpec b)) ∧
    ¬ SchemeRegularStalkAt (ActualCartanFibreSpec b) x

theorem actualCartanFibreSingularClosedStalk_iff_nonregular (b : Vec K) :
    ActualCartanFibreSingularClosedStalk b ↔ ActualCartanFibreNonregularClosedPoint b := by
  constructor
  · rintro ⟨x, hclosed, hreg⟩
    let q : PrimeSpectrum (ActualCartanFibreRing b) := x
    refine ⟨q.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hclosed, ?_⟩
    intro hp
    exact hreg ((actualCartanFibreSpec_regularStalk_iff b x).mpr hp)
  · rintro ⟨p, hp, hreg⟩
    let q : PrimeSpectrum (ActualCartanFibreRing b) := ⟨p, hp.isPrime⟩
    let x : ActualCartanFibreSpec b := q
    refine ⟨x, (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hp, ?_⟩
    intro hx
    exact hreg ((actualCartanFibreSpec_regularStalk_iff b x).mp hx)

variable [CharZero K]

theorem actualCartanFibreSingularClosedStalk_iff_mirror (b : Vec K)
    (hJac : ActualCartanRationalJacobianCriterion b)
    (hres : ∀ p : Ideal (ActualCartanFibreRing b), p.IsMaximal → ActualCartanClosedResidue b p) :
    ActualCartanFibreSingularClosedStalk b ↔ Mirror b :=
  (actualCartanFibreSingularClosedStalk_iff_nonregular b).trans
    (actualCartanFibreNonregularClosedPoint_iff_mirror_split b hJac hres)

#print axioms actualCartanFibreSpec_regularStalk_iff
#print axioms actualCartanFibreSingularClosedStalk_iff_nonregular
#print axioms actualCartanFibreSingularClosedStalk_iff_mirror
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
