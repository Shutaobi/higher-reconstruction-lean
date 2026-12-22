import HigherReconstruction.PeifferPSNoetherian
import HigherReconstruction.PeifferNodeLocus
import HigherReconstruction.PeifferNodeEquation

/-! # The formal node is a Noetherian local domain with residue k -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries IsLocalRing
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

theorem Reflection.unit (r : Reflection k S) (x : r.base) (h : IsUnit x.val) : IsUnit x := by
  obtain ⟨y,hy⟩ := h.exists_right_inv
  have e := congrArg r.σ hy
  rw [map_mul,r.fixed,map_one] at e
  have g : r.σ y = y := by
    calc
      _ = (x.val*y)*r.σ y := by rw [hy,one_mul]
      _ = (x.val*r.σ y)*y := by ac_rfl
      _ = y := by rw [e,one_mul]
  let z : r.base := ⟨y,g⟩
  have hz : x*z=1 := Subtype.ext hy
  exact ⟨⟨x,z,hz,(mul_comm _ _).trans hz⟩,rfl⟩

def residue (k : Type u) [Field k] : Fixed k →ₐ[k] k where
  toFun x := constantCoeff ((reflection k).axis x)
  map_one' := by rw [map_one,map_one]
  map_zero' := by rw [map_zero,map_zero]
  map_add' _ _ := by rw [map_add,map_add]
  map_mul' _ _ := by rw [map_mul,map_mul]
  commutes' c := by
    rw [AlgHom.commutes]
    exact constantCoeff_C c

theorem unit_iff (x : Fixed k) : IsUnit x ↔ residue k x ≠ 0 := by
  constructor
  · intro h
    exact (h.map (residue k)).ne_zero
  · intro h
    apply (reflection k).unit
    apply SeriesRing.unit_of_head
    apply SeriesRing.unit_of_head
    apply SeriesRing.unit_of_head
    exact isUnit_iff_ne_zero.mpr h

theorem fixed_local (k : Type u) [Field k] : IsLocalRing (Fixed k) where
  isUnit_or_isUnit_of_add_one := by
    intro a b h
    by_cases e : residue k a = 0
    · right
      apply (unit_iff b).mpr
      intro hb
      have g := congrArg (residue k) h
      rw [map_add,e,hb,zero_add,map_one] at g
      exact zero_ne_one g
    · exact Or.inl ((unit_iff a).mpr e)

attribute [local instance] fixed_local

theorem maximal (x : Fixed k) : x ∈ maximalIdeal (Fixed k) ↔ residue k x = 0 := by
  change ¬IsUnit x ↔ _
  rw [unit_iff,not_not]

theorem residue_onto (k : Type u) [Field k] :
    Function.Surjective (algebraMap k (Fixed k ⧸ maximalIdeal (Fixed k))) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨residue k x,?_⟩
  change Ideal.Quotient.mk _ (algebraMap k (Fixed k) (residue k x)) = _
  rw [Ideal.Quotient.eq,maximal,map_sub,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self]

open Division

theorem fixed_noetherian (k : Type u) [Field k] [NeZero (2:k)] :
    IsNoetherianRing (Fixed k) := by
  haveI : IsNoetherianRing (O k) := SeriesRing.power_noetherian k
  haveI : IsNoetherianRing (PowerSeries (O k)) := SeriesRing.power_noetherian (O k)
  haveI : IsNoetherianRing (Triple k) := SeriesRing.power_noetherian (PowerSeries (O k))
  haveI : IsNoetherianRing (Division.P (PowerSeries (O k))) := SeriesRing.power_noetherian (Triple k)
  haveI : IsNoetherianRing (Surface k) :=
    isNoetherianRing_of_surjective (Division.P (PowerSeries (O k))) (Surface k)
      (π X) Ideal.Quotient.mk_surjective
  exact isNoetherianRing_of_ringEquiv (Surface k) (hypersurface k).toRingEquiv

theorem fixed_domain (k : Type u) [Field k] : IsDomain (Fixed k) := inferInstance

#print axioms fixed_noetherian
#print axioms residue_onto
#print axioms fixed_domain
end HigherReconstruction.ResidueDual.Node

