import HigherReconstruction.HHBCCornerPacket
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k A O : Type u} [Field k] (H : Incidence A O) (t : O)
    (m : Ops k A) (c : Closed H H t m)

include c in
theorem signed_row (w : List (End H t)) (x : End H t) (s : k)
    (e : m (w.map Subtype.val) = s • Finsupp.single x.val 1) :
    atObject H t m w = s • Finsupp.single x 1 := by
  apply letters_inj H t
  rw [read_self H t m c,map_smul,letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,e]

include c in
theorem zero_row (w : List (End H t)) (e : m (w.map Subtype.val) = 0) :
    atObject H t m w = 0 := by
  apply letters_inj H t
  rw [read_self H t m c,map_zero,e]

include c in
/-- Left and right binary unit signs are passed through unchanged.
No change of suspension or convention is hidden in the corner operation. -/
theorem signed_unit (u : End H t) (sL sR : End H t → k)
    (l : ∀ x, m [u.val,x.val] = sL x • Finsupp.single x.val 1)
    (r : ∀ x, m [x.val,u.val] = sR x • Finsupp.single x.val 1)
    (z : ∀ w, u.val ∈ w → w.length ≠ 2 → m w = 0) :
    (∀ x, atObject H t m [u,x] = sL x • Finsupp.single x 1) ∧
    (∀ x, atObject H t m [x,u] = sR x • Finsupp.single x 1) ∧
    (∀ w, u ∈ w → w.length ≠ 2 → atObject H t m w = 0) :=
  ⟨fun x => signed_row H t m c _ _ _ (l x),
    fun x => signed_row H t m c _ _ _ (r x),
    fun w hw h2 => zero_row H t m c w
      (z _ (List.mem_map_of_mem hw) (by simpa using h2))⟩

#print axioms signed_unit
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
