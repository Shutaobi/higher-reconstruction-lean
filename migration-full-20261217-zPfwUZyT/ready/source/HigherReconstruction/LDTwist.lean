import HigherReconstruction.LDBar

/-! In ordinary unsuspended coordinates the signed raw coderivation
has the exact twisting cochain identity on all words. In particular
the comparison is not passing through a nonpositive truncation. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

open BarNormalizedDefect BarMarked BarDesuspension HHArityCone BarStageRestriction

def take : Words k P.I →ₗ[k] X.val.T := P.r.toLinearMap.comp corestrict

theorem take_word (l : List P.I) :
    P.take (word l) = match l with
    | [a] => P.b a
    | _ => 0 := by
  rw [take,LinearMap.comp_apply,LinearEquiv.coe_coe,corestrict_word]
  match l with
  | [] | _::_::_ => exact map_zero _
  | [a] => exact P.read_atom _

theorem take_pair (a : P.I) (w : List P.I) :
    quadratic P.w P.take (word (a::w)) =
      koszulSign k (P.w a) • (P.b a * P.take (word w)) := by
  rw [quadratic_word,splits,List.map_cons,List.sum_cons,List.map_map]
  rw [P.take_word [],zero_mul,smul_zero,zero_add]
  cases w with
  | nil => simp [splits,take_word]
  | cons b w =>
    rw [splits,List.map_cons,List.sum_cons,List.map_map]
    have e : ((splits w).map (fun x => koszulSign k (degree P.w (a::b::x.1)) •
        (P.take (word (a::b::x.1)) * P.take (word x.2)))).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp hz
      simp [take_word]
    simp only [Function.comp_def]
    rw [e,add_zero,P.take_word [a]]
    simp [degree]

theorem twisting :
    P.take.comp P.differential = -(X.val.d.comp P.take) + quadratic P.w P.take := by
  have eq : P.take.comp P.differential = P.r.toLinearMap.comp (taylor P.raw) := by
    rw [take,differential,LinearMap.comp_assoc,corestrict_insertion]
  rw [eq]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,taylor_word,
    LinearMap.add_apply,LinearMap.neg_apply,LinearMap.comp_apply]
  match w with
  | [] => simp [quadratic_word,splits,take_word]
  | [a] => simp [take_pair,take_word,raw_one]
  | [a,b] => simp [take_pair,take_word,raw_two]
  | a::b::c::w => simp [take_pair,take_word,raw_long]

#print axioms take
#print axioms take_word
#print axioms take_pair
#print axioms twisting
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
