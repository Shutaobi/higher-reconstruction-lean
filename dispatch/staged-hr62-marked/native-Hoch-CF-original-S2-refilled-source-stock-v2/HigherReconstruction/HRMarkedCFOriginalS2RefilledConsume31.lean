import HigherReconstruction.HRMarkedCFOriginalS2RefilledSiteOrder31
import HigherReconstruction.HHAngularCFStock

/-! The complete codimension-one reattached word consumes the exact
same original source stock. In the matched branch, its multiplier is
precisely the original parent colour occurrence product, and otherwise
it is zero. It is not a source-independent arbitrary weight. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open scoped BigOperators Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem cfOriginalS2LiteralSites_count31 (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (c : ↥G.arcs → Option I) (q : Fin (b+1)) (r : Option I) :
    @List.count (Axis b I) instBEqOfDecidableEq (q,r) (cfOriginalS2LiteralSites31 ord c) =
      cfOriginalS2ParentSiteCount31 c q r := by
  letI : BEq (Axis b I) := instBEqOfDecidableEq
  let l : List ↥G.arcs := List.ofFn ord
  have hN : l.Nodup := List.nodup_ofFn.mpr ord.injective
  have hM (a : ↥G.arcs) : a ∈ l := List.mem_ofFn.mpr (ord.surjective a)
  have he : cfOriginalS2LiteralSites31 ord c = l.map (fun a => (a.val.1,c a)) := by
    simp only [cfOriginalS2LiteralSites31,l,List.map_ofFn,Function.comp_def]
  rw [he,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (hN.filter _),cfOriginalS2ParentSiteCount31]
  congr 1
  ext a
  simp [hM,Function.comp,Prod.mk.injEq]

theorem cfOriginalS2RefilledConsume31 (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) (s : Axis b I → ℕ) :
    consume s ((cfOriginalS2RefilledColouredOrder31 F L h ord u c).map
      (fun a => (a.1.1,a.2))) =
        if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
          cfOriginalS2ParentOccurrences31 c else 0 := by
  rw [cfOriginalS2RefilledColouredOrder_site31,consume_formula]
  have he : matchesAll s (cfOriginalS2LiteralSites31 ord c) ↔
      ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) := by
    constructor
    · intro ha q r
      exact (cfOriginalS2LiteralSites_count31 ord c q r).symm.trans (ha (q,r))
    · rintro ha ⟨q,r⟩
      exact (cfOriginalS2LiteralSites_count31 ord c q r).trans (ha q r)
  rw [he]
  split
  · rename_i ha
    rw [cfOriginalS2ParentOccurrences31,Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun q _ => Finset.prod_congr rfl (fun r _ => ?_))
    exact congrArg Nat.factorial ((ha q r).symm.trans (cfOriginalS2ParentSiteCount_actualCard31 c q r))
  · rfl

#print axioms cfOriginalS2LiteralSites_count31
#print axioms cfOriginalS2RefilledConsume31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
