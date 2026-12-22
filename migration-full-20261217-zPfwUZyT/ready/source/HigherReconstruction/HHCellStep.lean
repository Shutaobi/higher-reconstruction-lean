import HigherReconstruction.HHCellCone
import HigherReconstruction.HHCellDetection

/-!
# Separated weights and finite detection under a single attachment

Forward direction for separation uses projections. Backward direction
for detection is the elementary restriction argument: a closed f killing
a extends by zero to the cone. No axiom identifying a derived category
is involved.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}


theorem hit (P : DGSide M Q) {i : ℤ} {x : Q} (hx : x ∈ P.weight i) :
    P.project i x = x := by
  have h : P.weight i ≤ LinearMap.ker (P.project i - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro y ⟨b,hb,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
      P.project_atom,if_pos hb,sub_self]
  exact sub_eq_zero.mp (show P.project i x - x = 0 from h hx)

theorem miss (P : DGSide M Q) {i l : ℤ} (ne : l ≠ i) {x : Q} (hx : x ∈ P.weight l) :
    P.project i x = 0 := by
  have h : P.weight l ≤ LinearMap.ker (P.project i) := by
    apply Submodule.span_le.mpr
    rintro y ⟨b,hb,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,P.project_atom,if_neg (by omega)]
  exact h hx

namespace Cell
variable {V : Target P X} {j : ℤ} (a : Cell V j)

theorem separated (sep : Separated V) : Separated a.cone := by
  intro i
  obtain ⟨e,h,m⟩ := sep i
  refine ⟨e.prodMap (P.project (i-j)),?_,?_⟩
  · intro z hz
    exact Prod.ext (h _ hz.1) (hit P hz.2)
  · intro l ne z hz
    exact Prod.ext (m l ne _ hz.1) (miss P (i:=i-j) (l:=l-j) (by omega) hz.2)

theorem detect {W : RightAct k R T} {p : ℤ} {s : Finset (X × Q)}
    (h : Detects a.cone W p s) :
    ∀ e : Finset X, a.x ∈ e → (∀ z ∈ s, z.1 ∈ e) → Detects V W p e := by
  intro e he hs f hf hδ hkill
  let F := f.comp (LinearMap.fst k X Q)
  have hF : LinearAt a.cone W p F := by
    refine ⟨fun z q => hf.1 z.1 q,fun i hi z hz => hf.2 i hi z.1 hz.1⟩
  have hFδ (z : X × Q) : F (a.cone.δ z) = 0 := by
    change f (V.δ z.1 + V.action.act z.2 a.x) = 0
    rw [map_add, hδ, hf.1, hkill _ he, map_zero, zero_add]
  obtain ⟨G,hG,H⟩ := h F hF hFδ (fun z hz => hkill _ (hs z hz))
  refine ⟨G.comp (LinearMap.inl k X Q),⟨?_,?_⟩,?_⟩
  · intro x q
    change G (V.action.act q x,0) = W.act (P.π q) (G (x,0))
    rw [← a.base_act,hG.1]
  · intro i hi x hx
    exact hG.2 i hi _ (a.base_wt hx)
  · intro x
    change G (V.δ x,0) = _
    rw [← a.base_d,H]
    rfl

theorem detected {W : RightAct k R T} {p : ℤ}
    (h : Detected a.cone W p) : Detected V W p := by
  classical
  obtain ⟨s,hs⟩ := h
  refine ⟨insert a.x (s.image Prod.fst),a.detect hs _ (Finset.mem_insert_self _ _) ?_⟩
  intro z hz
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)

end Cell
end
end HigherReconstruction.HHCells
