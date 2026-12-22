import HigherReconstruction.DiagonalSelectedLayout
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {O : Type z}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

/-- Actual homogeneous closed isomorphisms giving the signed shift marks
in the chosen minimal enhancement, not new object equalities produced
by descent. The two signs belong to the chosen suspension convention. -/
structure ShiftMark (k : Type u) [Field k] (A : Type w) where
  there : Letters k A
  back : Letters k A
  unitSource : Letters k A
  unitTarget : Letters k A

namespace ShiftMark
variable (T : ShiftMark k A)
def change (f : k →+* h) : ShiftMark h A :=
  ⟨rowChange f A T.there,rowChange f A T.back,rowChange f A T.unitSource,rowChange f A T.unitTarget⟩

variable (H : Incidence A O) (g : A → ℤ) (x y : O) (d : ℤ) (sx sy : Bool) (m : Ops k A)

/-- The representatives are closed and their signed binary products are
the actual identities. Conditions also state the marked homogeneous
degrees and both endpoints, so this cannot be an abstract rank match.
The units here are the specified unit representatives of the model. -/
structure Valid : Prop where
  go : ∀ a ∈ T.there.support, (H.source a = x ∧ H.target a = y) ∧ g a = d-1
  ret : ∀ a ∈ T.back.support, (H.source a = y ∧ H.target a = x) ∧ g a = -d-1
  unitX : ∀ a ∈ T.unitSource.support, (H.source a = x ∧ H.target a = x) ∧ g a = -1
  unitY : ∀ a ∈ T.unitTarget.support, (H.source a = y ∧ H.target a = y) ∧ g a = -1
  go_closed : evaluate m [] [T.there] = 0
  ret_closed : evaluate m [] [T.back] = 0
  source_inv : evaluate m [] [T.there,T.back] = (if sx then (-1:k) else 1) • T.unitSource
  target_inv : evaluate m [] [T.back,T.there] = (if sy then (-1:k) else 1) • T.unitTarget

theorem change_valid (f : k →+* h) :
    (T.change f).Valid H g x y d sx sy (ops f m) ↔ T.Valid H g x y d sx sy m := by
  have p (s : Bool) : f (if s then (-1:k) else 1) = (if s then (-1:h) else 1) := by cases s <;> simp
  have sig (s : Bool) (v : Letters k A) : rowChange f A ((if s then (-1:k) else 1) • v) =
        (if s then (-1:h) else 1) • rowChange f A v := by
    rw [row_smul f,p]
  have z (u : Letters k A) : rowChange f A u = 0 ↔ u = 0 :=
    ⟨fun t => row_inj f (t.trans (map_zero _).symm),fun t => by rw [t,map_zero]⟩
  constructor
  · intro D
    refine ⟨?_,?_,?_,?_,(z _).mp ?_,(z _).mp ?_,row_inj f ?_,row_inj f ?_⟩
    · simpa only [change,row_support] using D.go
    · simpa only [change,row_support] using D.ret
    · simpa only [change,row_support] using D.unitX
    · simpa only [change,row_support] using D.unitY
    · rw [evaluate_map,List.map_cons,List.map_nil]; exact D.go_closed
    · rw [evaluate_map,List.map_cons,List.map_nil]; exact D.ret_closed
    · rw [evaluate_map,sig]; simpa only [List.map_cons,List.map_nil,change] using D.source_inv
    · rw [evaluate_map]; simpa only [List.map_cons,List.map_nil,sig,change] using D.target_inv
  · intro D
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [change,row_support] using D.go
    · simpa only [change,row_support] using D.ret
    · simpa only [change,row_support] using D.unitX
    · simpa only [change,row_support] using D.unitY
    · simpa only [evaluate_map,List.map_cons,List.map_nil,change] using (z _).mpr D.go_closed
    · simpa only [evaluate_map,List.map_cons,List.map_nil,change] using (z _).mpr D.ret_closed
    · simpa only [evaluate_map,List.map_cons,List.map_nil,change,sig] using
        congrArg (rowChange f A) D.source_inv
    · simpa only [evaluate_map,List.map_cons,List.map_nil,change,row_smul,p] using
        congrArg (rowChange f A) D.target_inv

theorem cover [Countable A] :
    Cover (fun L : Subfield k => ∃ T₀ : ShiftMark L A, T₀.change L.subtype = T) := by
  refine Cover.imp ((Cover.rows T.there).both ((Cover.rows T.back).both
    ((Cover.rows T.unitSource).both (Cover.rows T.unitTarget)))) ?_
  rintro L ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
  refine ⟨⟨a,b,c,d⟩,?_⟩
  change ShiftMark.mk (rowChange L.subtype A a) (rowChange L.subtype A b)
    (rowChange L.subtype A c) (rowChange L.subtype A d) = T
  have a' : rowChange L.subtype A a = T.there := ha
  have b' : rowChange L.subtype A b = T.back := hb
  have c' : rowChange L.subtype A c = T.unitSource := hc
  have d' : rowChange L.subtype A d = T.unitTarget := hd
  rw [a',b',c',d']

#print axioms change_valid
#print axioms cover
end ShiftMark
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
