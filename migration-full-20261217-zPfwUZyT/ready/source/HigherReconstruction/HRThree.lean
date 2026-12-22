import HigherReconstruction.FND5
import HigherReconstruction.D5GeoRegularPair
import HigherReconstruction.PeifferNodeChain

/-!
# Dimension three on the actual D₅ quotient by flags, with no dimension assumption
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



namespace LiftFlags
variable {R : Type u} [CommRing R] {I P Q : Ideal R}

theorem prime (h : I ≤ P) (hp : P.IsPrime) :
    (P.map (Ideal.Quotient.mk I)).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

theorem strict (h : I ≤ P) (hq : P < Q) :
    P.map (Ideal.Quotient.mk I) < Q.map (Ideal.Quotient.mk I) := by
  refine lt_of_le_not_ge (Ideal.map_mono hq.le) (fun e => hq.not_ge ?_)
  have u := Ideal.comap_mono (f:=Ideal.Quotient.mk I) e
  rwa [Ideal.comap_map_mk (h.trans hq.le),Ideal.comap_map_mk h] at u

theorem up {J L : Ideal (R ⧸ I)} (h : J < L) :
    J.comap (Ideal.Quotient.mk I) < L.comap (Ideal.Quotient.mk I) := by
  rw [lt_iff_le_not_ge,Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  exact ⟨h.le,h.not_ge⟩
end LiftFlags

theorem three_below : PrimeGrowth.ThreeBelow (BaseRing c) := by
  have p := RingHom.ker_isPrime (singSection c)
  obtain ⟨r,hr,rs,q,hq,eq,qr⟩ := (exact_codimension c).1
  have sm := proper_section c
  have er := eq.trans qr.le
  have es := er.trans rs.le
  exact ⟨_,_,_,_,LiftFlags.prime eq hq,LiftFlags.prime er hr,LiftFlags.prime es p,
    LiftFlags.prime (es.trans sm.le) (maximalIdeal.isMaximal (S K)).isPrime,
    LiftFlags.strict eq qr,LiftFlags.strict er rs,LiftFlags.strict es sm⟩

theorem three_above : PrimeGrowth.ThreeAbove (BaseRing c) := by
  letI := ambient_noetherian K
  letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
  intro a b d e f ha hb hd he hf ab bd de ef
  let q := Ideal.Quotient.mk (equation c)
  have h : equation c ≤ a.comap q := by
    intro r hr
    change Ideal.Quotient.mk _ r ∈ a
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact a.zero_mem
  letI : (e.comap q).IsPrime := he.comap q
  have small : e.comap q < maximalIdeal (S K) :=
    (LiftFlags.up ef).trans_le (le_maximalIdeal (hf.comap q).ne_top)
  exact Prime.upper (disk_system K) _ small (H_nonzero c)
    ⟨_,hd.comap q,LiftFlags.up de,_,hb.comap q,LiftFlags.up bd,_,ha.comap q,h,LiftFlags.up ab⟩

theorem dimension : PrimeGrowth.Three (BaseRing c) := ⟨three_below c,three_above c⟩

#print axioms three_below
#print axioms three_above
#print axioms dimension

end HigherReconstruction.D5Contact.Formal.Geometry.Local

