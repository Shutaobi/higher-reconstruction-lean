import HigherReconstruction.HHBarUnfoldMaps
import HigherReconstruction.HHBarUnfoldCollapse
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! All positive arities, all insertion sites, suspended Koszul rule. The
additional sign of the lifted prefix cancels exactly against moving odd
Clifford factors through the inserted operation. -/

variable {m : List A → Letters k A}

theorem Parity.collapse_site (hm : Parity g g 1 m) (d : Bool)
    (l b r : List (A × ℤ)) :
    collapse d g (insertAt (wt d g) (lift d g g 1 m) (l,b,r)) =
    koszulSign k (cross d g (l++b++r)) •
      insertAt g m (l.map Prod.fst,b.map Prod.fst,r.map Prod.fst) := by
  have hl := bi_word (k:=k) d g l
  have hr := bi_word (k:=k) d g r
  have hb := hm.bi d b
  change collapse d g (koszulSign k (degree (wt d g) l) •
      (word l * letter (lift d g g 1 m b) * word r)) =
    koszulSign k (cross d g (l++b++r)) • koszulSign k (origin g l) •
      (word (l.map Prod.fst) * letter (m (b.map Prod.fst)) * word (r.map Prod.fst))
  rw [map_smul, collapse_mul (bi_mul hl hb) hr, collapse_mul hl hb, collapse_word,
    collapse_word, collapse_letter, forget_lift, map_smul, degree_wt, cross_append, cross_append,
    charge_append]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← koszulSign_add]
  apply congrArg (fun s : k => s • _)
  apply sign_congr
  rw [Int.modEq_iff_dvd]
  use -charge d l
  ring

theorem Parity.collapse_insert (hm : Parity g g 1 m) (d : Bool)
    (x : Words k (A × ℤ)) :
    collapse d g (insertionBar (wt d g) (lift d g g 1 m) x) =
      insertionBar g m (collapse d g x) := by
  have e : (collapse d g).comp (insertionBar (wt d g) (lift d g g 1 m)) =
      (insertionBar g m).comp (collapse d g) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, insertionBar_word, collapse_word, map_smul,
      insertionBar_word, sites_map, List.map_map]
    apply mapped_sum
    rintro ⟨l,b,r⟩ he
    exact (mem_insertionSites.mp he).1 ▸ hm.collapse_site d l b r
  exact LinearMap.congr_fun e x

#print axioms Parity.collapse_site
#print axioms Parity.collapse_insert
end HigherReconstruction.Characteristic.Unfold
