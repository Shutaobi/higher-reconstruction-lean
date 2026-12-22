import HigherReconstruction.HHBarUnfoldIso
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Exact integer-degree fibres of the unfolded arrays. Before unfolding, the
fibre is a parity component in the even branch, and the entire two-periodic
space (with a unique q-power for each label) in the Clifford branch. -/

abbrev Fiber (k : Type*) [Field k] (g : A → ℤ) (n : ℤ) :=
  Finsupp.supported k k {a | g a = n}

abbrev Bucket (k : Type*) [Field k] (d : Bool) (g : A → ℤ) (n : ℤ) :=
  Finsupp.supported k k {a | g a ≡ n [ZMOD step d]}

theorem fiber_iff {x : Letters k A} :
    x ∈ Fiber k g n ↔ ∀ a ∈ x.support, g a = n :=
  (Finsupp.mem_supported k x).trans ⟨fun h _ ha => h ha,fun h _ => h _⟩

theorem bucket_iff {x : Letters k A} :
    x ∈ Bucket k d g n ↔ ∀ a ∈ x.support, g a ≡ n [ZMOD step d] :=
  (Finsupp.mem_supported k x).trans ⟨fun h _ ha => h ha,fun h _ => h _⟩

theorem move_mem {x : Letters k A} (h : x ∈ Bucket k d g n) :
    move d g n x ∈ Fiber k (wt d g) n := by
  classical
  apply fiber_iff.mpr
  intro a ha
  rw [move, Finsupp.lmapDomain_apply] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have he := bucket_iff.mp h b hb
  cases d <;> simp only [wt, step, Int.ModEq] at he ⊢ <;> omega

theorem forget_mem {x : Letters k (A × ℤ)} (h : x ∈ Fiber k (wt d g) n) :
    forget x ∈ Bucket k d g n := by
  classical
  apply bucket_iff.mpr
  intro a ha
  rw [forget, Finsupp.lmapDomain_apply] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have he := fiber_iff.mp h b hb
  cases d <;> simp only [wt, step, Int.ModEq] at he ⊢ <;> omega

def fiberEquiv (k : Type*) [Field k] (d : Bool) (g : A → ℤ) (n : ℤ) :
    Fiber k (wt d g) n ≃ₗ[k] Bucket k d g n where
  toFun x := ⟨forget x.val,forget_mem x.property⟩
  invFun x := ⟨move d g n x.val,move_mem x.property⟩
  left_inv x := Subtype.ext (move_forget d g n (fiber_iff.mp x.property))
  right_inv x := Subtype.ext (forget_move d g n x.val)
  map_add' x y := Subtype.ext (map_add forget x.val y.val)
  map_smul' a x := Subtype.ext (map_smul forget a x.val)

#print axioms fiberEquiv
end HigherReconstruction.Characteristic.Unfold
