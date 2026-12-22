import HROriginalKMD5GenericSingularPointLocalization
import HROriginalKMRegularRingSemantics
import HigherReconstruction.D5GeoFlag
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.VecNotation

/-! A real prime flag in the original generic ambient local ring:
0 ⊂ (Y-a) ⊂ (Y-a,Z-b) ⊂ (X,Y-a,Z-b).  The order-preserving
localization correspondence preserves each strict step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K] (c : K)

private abbrev ambientSectionPrime : Ideal (S K) := RingHom.ker (originalD5AmbientAxisRead c)

private def originalD5SectionPrimeFlag : Fin 4 → Ideal (S K) :=
  ![⊥, Local.yLine c, Local.yzPlane c, ambientSectionPrime c]

private theorem originalD5SectionPrimeFlag_strict : StrictMono (originalD5SectionPrimeFlag c) := by
  have h01 : (⊥ : Ideal (S K)) < Local.yLine c := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have hmem : Section.relY c ∈ Local.yLine c := Ideal.subset_span (Set.mem_singleton _)
    have hzero : Section.relY c ∈ (⊥ : Ideal (S K)) := by
      rw [← h]
      exact hmem
    change Section.relY c = 0 at hzero
    exact Local.y_nonzero c hzero
  have h12 : Local.yLine c < Local.yzPlane c := by
    refine lt_of_le_of_ne (show Local.yLine c ≤ Local.yzPlane c from le_sup_left) ?_
    intro h
    have hmem : Section.relZ c ∈ Local.yzPlane c :=
      (show Ideal.span {Section.relZ c} ≤ Local.yzPlane c from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton _))
    exact Local.z_not_y c (h.symm ▸ hmem)
  have h23 : Local.yzPlane c < ambientSectionPrime c := by
    have hy : Local.yLine c ≤ ambientSectionPrime c := by
      rw [Local.yLine, Ideal.span_singleton_le_iff_mem]
      exact Section.section_y c
    have hz : Ideal.span {Section.relZ c} ≤ ambientSectionPrime c := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Section.section_z c
    refine lt_of_le_of_ne (sup_le hy hz) ?_
    intro h
    have hx : MvPowerSeries.X V.x ∈ ambientSectionPrime c := section_x_zero c
    have hx' : MvPowerSeries.X V.x ∈ Local.yzPlane c := h.symm ▸ hx
    rw [Local.ker_yz, RingHom.mem_ker, Local.x_both] at hx'
    exact Local.nonzero V.x hx'
  apply (Fin.strictMono_iff_lt_succ (n := 3)).mpr
  intro j
  fin_cases j
  · exact h01
  · exact h12
  · exact h23

private theorem originalD5SectionPrimeFlag_prime (j : Fin 4) :
    (originalD5SectionPrimeFlag c j).IsPrime := by
  fin_cases j
  · change (⊥ : Ideal (S K)).IsPrime
    refine ⟨bot_ne_top, ?_⟩
    intro a b hab
    change a * b = 0 at hab
    exact mul_eq_zero.mp hab
  · exact Local.y_prime c
  · exact Local.yz_prime c
  · exact RingHom.ker_isPrime (originalD5AmbientAxisRead c)

theorem originalD5AmbientGenericPrimeChain_three :
    PrimeChainOfLength (OriginalD5AmbientGenericLocal c) 3 := by
  letI : (ambientSectionPrime c).IsPrime := RingHom.ker_isPrime (originalD5AmbientAxisRead c)
  let E := (IsLocalization.AtPrime.orderIsoOfPrime (OriginalD5AmbientGenericLocal c)
    (ambientSectionPrime c)).symm
  have hle (j : Fin 4) : originalD5SectionPrimeFlag c j ≤ ambientSectionPrime c :=
    (originalD5SectionPrimeFlag_strict c).monotone (Fin.le_last j)
  let p (j : Fin 4) := E ⟨_, originalD5SectionPrimeFlag_prime c j, hle j⟩
  refine ⟨fun j => (p j).1, ?_, fun j => (p j).2⟩
  intro i j hij
  exact E.strictMono (originalD5SectionPrimeFlag_strict c hij)

#print axioms originalD5AmbientGenericPrimeChain_three
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
