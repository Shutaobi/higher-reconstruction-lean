import D5ActualPublishedClosedFibreWindowInsideCoordinateRestrict
import D5ActualPublishedClosedFibreWindowFreeRingCoordinates

/-! The actual top free unit sections of one original fibre face
give the actual unit coordinates on every subopen inside it.
Their restrictions generate that same free product's sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5))) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Cκ" => nativeD5OriginalKappaWindowInsideCoordinate K c i hi I n

def nativeD5OriginalKappaWindowFreeTopUnit (k : Fin n) : chartSections Wκ Pκ :=
  (nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I n).symm (Pi.single k 1)

theorem nativeD5OriginalKappaWindowFreeTopUnit_inside
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wκ) (k j : Fin n) :
    Cκ V hV j (nativeActualSectionsRestriction Wκ V hV Pκ
        (nativeD5OriginalKappaWindowFreeTopUnit K c i hi I n k)) =
      (Pi.single k (1 : chartRing V) : Fin n → chartRing V) j := by
  let x := nativeD5OriginalKappaWindowFreeTopUnit K c i hi I n k
  let q := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I n
  let r := nativeActualOpenRingRestriction Wκ V hV
  have hread : Cκ Wκ le_rfl j x = q x j :=
    (nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n x j).symm
  have htop : q x j = (Pi.single k (1 : Bκ) : Fin n → Bκ) j :=
    congrArg (fun z : Fin n → Bκ => z j) (q.apply_symm_apply (Pi.single k 1))
  calc
    _ = r (Cκ Wκ le_rfl j x) :=
      nativeD5OriginalKappaWindowInsideCoordinate_restrict K c i hi I n Wκ V le_rfl hV x j
    _ = r ((Pi.single k (1 : Bκ) : Fin n → Bκ) j) := congrArg r (hread.trans htop)
    _ = _ := by
      by_cases hj : j = k
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]

theorem nativeD5OriginalKappaWindowFreeTopUnit_expansion
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wκ) (x : chartSections V Pκ) :
    (∑ k : Fin n, (Cκ V hV k x : chartRing V) •
        nativeActualSectionsRestriction Wκ V hV Pκ (nativeD5OriginalKappaWindowFreeTopUnit K c i hi I n k)) =
      x := by
  let r := nativeActualSectionsRestriction Wκ V hV Pκ
  let v (k : Fin n) := nativeD5OriginalKappaWindowFreeTopUnit K c i hi I n k
  let z (k : Fin n) : chartRing V := Cκ V hV k x
  apply nativeD5OriginalKappaWindowInsideCoordinate_ext K c i hi I n V hV
  intro j
  let e := Cκ V hV j
  change e (∑ k : Fin n, z k • r (v k)) = z j
  calc
    _ = ∑ k : Fin n, e (z k • r (v k)) := map_sum e _ _
    _ = ∑ k : Fin n, z k * (Pi.single k (1 : chartRing V) : Fin n → chartRing V) j := by
      apply Finset.sum_congr rfl
      intro k _
      exact (e.map_smul (z k) (r (v k))).trans
        (congrArg (fun a : chartRing V => z k * a)
          (nativeD5OriginalKappaWindowFreeTopUnit_inside K c i hi I n V hV k j))
    _ = _ := by simp [Pi.single_apply, mul_ite]

#print axioms nativeD5OriginalKappaWindowFreeTopUnit
#print axioms nativeD5OriginalKappaWindowFreeTopUnit_inside
#print axioms nativeD5OriginalKappaWindowFreeTopUnit_expansion
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
