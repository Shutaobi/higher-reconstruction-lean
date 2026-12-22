import HigherReconstruction.LOProof
import HigherReconstruction.DiagonalSelectedTwRetractRows
import HigherReconstruction.LMOpened
import HigherReconstruction.KWUnits
/-! Push the literal signed components through the chosen Yoneda
embedding. This produces the actual Witness for the direct sum, before
using any cone or split test; there is no independent retract hypothesis
in the target. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

open Table.Suffix
namespace Grid
variable {C : Category.{0,0,1} k} {objects : O → C.Obj} (D : Grid C objects)
   (Y : C.dg.Embedding M.dg) (L : Layout O N) (a b : Fin 4)
   {δ x y h unit : Mat k D.Key N}

local notation "tag" => L.atSlot a
local notation "obj" => L.atSlot b

def witness (up : Upper δ) (dt : At L D.inc D.g b b 0 δ)
    (xt : At L D.inc D.g a b (-1) x) (yt : At L D.inc D.g b a (-1) y)
    (ht : At L D.inc D.g a a (-2) h)
    (dx : diff D.raw 0 δ x = 0) (dy : diff D.raw δ 0 y = 0)
    (ret : diff D.raw 0 0 h = comp D.raw 0 δ 0 x y - unit)
    (r : Fin N) (mark : unit r r = D.put (tag r) (tag r) 0 (C.dg.id (objects (tag r)))) :
    Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot b)
      (fun i j => (Y.arrow.f (objects (obj j)) (objects (obj i))).app 1
        (D.vector L b δ i j)) (L.active b) (Y.obj (objects (tag r))) where
  ex i := (Y.arrow.f (objects (tag r)) (objects (obj i))).app 0
    (D.row L b a 0 y i r)
  ep i := (Y.arrow.f (objects (obj i)) (objects (tag r))).app 0
    (- D.row L a b 0 x r i)
  h := (Y.arrow.f (objects (tag r)) (objects (tag r))).app (-1)
    (D.row L a a (-1) h r r)
  outX i hi := by
    simp only [row,yt.outside i r (.inl hi),map_zero]
  outP i hi := by
    simp only [row,xt.outside r i (.inr hi),map_zero,neg_zero]
  dx i _ := by
    have eq := congrArg ((Y.arrow.f (objects (tag r)) (objects (obj i))).app (0+1))
      (D.decode_ex L a b up dt yt dy i r)
    rw [map_add,map_sum,map_zero] at eq
    simp only [Y.arrow.mul,← Chain.comm] at eq
    exact eq
  dp i _ := by
    have eq := congrArg ((Y.arrow.f (objects (obj i)) (objects (tag r))).app (0+1))
      (D.decode_ep L a b up dt xt dx r i)
    rw [map_sum] at eq
    simp only [← Chain.comm] at eq
    refine eq.trans (Finset.sum_congr rfl ?_)
    intro j _
    exact Y.arrow.mul (zero_add 1) (-D.row L a b 0 x r j) (D.vector L b δ j i)
  dh := by
    have eq := congrArg ((Y.arrow.f (objects (tag r)) (objects (tag r))).app (-1+1))
      (D.decode_h L a b up xt yt ht ret r mark)
    rw [map_sub,map_sum] at eq
    simp only [← Chain.comm] at eq
    have eq₀ : (Y.arrow.f (objects (tag r)) (objects (tag r))).app (-1+1)
        (C.dg.id (objects (tag r))) = M.dg.id (Y.obj (objects (tag r))) :=
      Y.arrow.one _
    rw [eq₀] at eq
    refine eq.trans (congrArg (fun r₀ => r₀ - M.dg.id (Y.obj (objects (tag r))))
      (Finset.sum_congr rfl ?_))
    intro j _
    exact Y.arrow.mul (zero_add 0) (-D.row L a b 0 x r j) (D.row L b a 0 y j r)

#print axioms witness
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Specialization to the *same* universal family and its selected
singleton identity. The two closed maps, corrected homotopy, and
all grades/incidences are obtained by computing on those original
coordinates; no third map is picked after scalar passage. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

open ActiveRows Table.Suffix
namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N)
    {a b : Fin 4} {o : O} {δ x y h unit : Mat k A N}

theorem slot_mark (w : Mark L u o a unit) :
    slot P.F 0 0 unit w.r w.r = D.put (L.atSlot a w.r) (L.atSlot a w.r) 0
      (C.dg.id (objects (L.atSlot a w.r))) := by
  have e := congrFun (congrFun w.diagonal w.r) w.r
  have e' : unit w.r w.r = Finsupp.single (u o) 1 := by simpa [atom] using e
  rw [slot,splice_empty,e',letter_single,one_smul,taylor_word,w.object]
  exact P.id o

def move (w : Mark L u o a unit)
    (d : Upper δ) (dt : At L H g b b 0 δ) (mc : curved m δ = 0)
    (xt : At L H g a b (-1) x) (yt : At L H g b a (-1) y)
    (ht : At L H g a a (-2) h)
    (dx : diff m 0 δ x = 0) (dy : diff m δ 0 y = 0)
    (ret : diff m 0 0 h = comp m 0 δ 0 x y - unit) :
    Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot b)
      (P.yoneda Y L b δ) (L.active b) (Y.obj (objects o)) := by
  have q : At L H g a a 0 (0 : Mat k A N) :=
    ⟨fun i j s hs => by simp at hs,fun i j s hs => by simp at hs⟩
  have z : curved m (0 : Mat k A N) = 0 := by
    rw [← image_eq _ m W.minimal.empty,zero_image]
  have mc' := transfer P.chain W.minimal.empty rfl P.typed P.grade d dt.1 dt.2 mc
  have x' : At L D.inc D.g a b (-1) (slot P.F 0 δ x) :=
    traced_image (splice_traced q.1 q.2 dt.1 dt.2 xt.1 xt.2) P.typed P.grade
  have y' : At L D.inc D.g b a (-1) (slot P.F δ 0 y) :=
    traced_image (splice_traced dt.1 dt.2 q.1 q.2 yt.1 yt.2) P.typed P.grade
  have h' : At L D.inc D.g a a (-2) (slot P.F 0 0 h) :=
    traced_image (splice_traced q.1 q.2 q.1 q.2 ht.1 ht.2) P.typed P.grade
  have h₂ : At L D.inc D.g a a (-2) (doubleSlot P.F 0 δ 0 x y) :=
    traced_image (twice_traced q.1 q.2 dt.1 dt.2 q.1 q.2 xt.1 xt.2 yt.1 yt.2)
      P.typed P.grade
  have dx' := slot_closed P.chain W.minimal.empty rfl upper_zero d q.2 z mc dx
  have dy' := slot_closed P.chain W.minimal.empty rfl d upper_zero dt.2 mc z dy
  have ret' := slot_return P.chain W.minimal.empty rfl upper_zero d q.2 dt.2 z mc dx dy ret
  rw [zero_image] at dx' dy' ret'
  have r := D.witness Y L a b mc'.upper ⟨mc'.typed,mc'.grade⟩ x' y' (h'.minus h₂)
    dx' dy' ret' w.r (P.slot_mark L w)
  rw [w.object] at r
  exact r

#print axioms move
end Whole

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Both original generation equations on one universal mixed Taylor
family and its one Yoneda embedding. No independent local retract,
signed F₂, or conjugation/convention identification is needed. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

open ActiveRows Table.Suffix
namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N)

def pair (d : TwoGeneration k A N) (diagram : L.Diagram H d)
    (valid : d.Valid m g (fun _ => 0)) {e t : O}
    (tm : Mark L u t 0 d.t) (em : Mark L u e 1 d.e) :
    Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot 2) (P.yoneda Y L 2 (d.twist 2))
      (L.active 2) (Y.obj (objects t)) ×
    Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot 3) (P.yoneda Y L 3 (d.twist 3))
      (L.active 3) (Y.obj (objects e)) := by
  refine ⟨P.move Y L tm (valid.strictly 2) ⟨diagram.twists 2,valid.twist_grade 2⟩ (valid.mc 2)
    ⟨diagram.tIn,valid.t_epi.1⟩ ⟨diagram.tOut,valid.t_epi.2.1⟩
    ⟨diagram.tHom,valid.t_epi.2.2⟩ ?_ ?_ ?_,
    P.move Y L em (valid.strictly 3) ⟨diagram.twists 3,valid.twist_grade 3⟩ (valid.mc 3)
    ⟨diagram.eIn,valid.e_epi.1⟩ ⟨diagram.eOut,valid.e_epi.2.1⟩
    ⟨diagram.eHom,valid.e_epi.2.2⟩ ?_ ?_ ?_⟩
  · simpa only [diagram.t_zero] using valid.t_in
  · simpa only [diagram.t_zero] using valid.t_out
  · simpa only [diagram.t_zero] using valid.t_back
  · simpa only [diagram.e_zero] using valid.e_in
  · simpa only [diagram.e_zero] using valid.e_out
  · simpa only [diagram.e_zero] using valid.e_back

#print axioms pair
end Whole

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end


