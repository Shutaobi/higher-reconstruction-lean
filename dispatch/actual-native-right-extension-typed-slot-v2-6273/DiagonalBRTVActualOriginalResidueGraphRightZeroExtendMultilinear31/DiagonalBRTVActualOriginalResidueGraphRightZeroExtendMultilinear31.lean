import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSlotEndpoints31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendSlot31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendFlag31

/-! Degreewise zero-extension respects actual native slot linearity.
For a positive structural test both flanks come from the right
table and retain the same variable. For a negative test the whole
slot is the zero linear map, independent of its coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

variable {r n p : ℤ}

private theorem originalResidueGraphRightZeroExtendTerms_slot_linear_true31
    (f : TermsAt (D) r) (hf : Multilinear f) {X Y Z B : S.supported.Obj}
    (V : Table.Walk (G) (.inr Y) (.inr Z))
    (U : Table.Walk (G) (.inr X) (.inr B))
    (h : V.deg+(p-1+U.deg)+r=n)
    (hV : originalResidueGraphRightWordFlag31 S V=true)
    (hU : originalResidueGraphRightWordFlag31 S U=true) :
    ∃ M : ((G).hom (.inr B) (.inr Y)).X p →ₗ[k] ((G).hom (.inr X) (.inr Z)).X n,
      ∀ a, Slot (originalResidueGraphRightZeroExtendTerms31 S f) V U h a = M a := by
  obtain ⟨v,ev⟩ := originalResidueGraphRightWordFlag_exists_map31 S V hV
  obtain ⟨u,eu⟩ := originalResidueGraphRightWordFlag_exists_map31 S U hU
  subst V
  subst U
  have h₀ : v.deg+(p-1+u.deg)+r=n := by simpa only [deg_map] using h
  obtain ⟨M,hM⟩ := hf (p:=p) (n:=n) v u h₀
  refine ⟨M,fun a => ?_⟩
  exact (originalResidueGraphRightZeroExtendTerms_slot_map31 S f v u h₀ a).trans (hM a)

theorem originalResidueGraphRightZeroExtendTerms_multilinear31
    (f : TermsAt (D) r) (hf : Multilinear f) :
    Multilinear (originalResidueGraphRightZeroExtendTerms31 S f) := by
  intro x y z d p n V U h
  by_cases t : originalResidueGraphRightWordFlag31 S V=true ∧
      originalResidueGraphRightWordFlag31 S U=true
  · obtain ⟨⟨Y,hy⟩,⟨Z,hz⟩⟩ := originalResidueGraphRightWordFlag_ends31 S V t.1
    obtain ⟨⟨X,hx⟩,⟨B,hb⟩⟩ := originalResidueGraphRightWordFlag_ends31 S U t.2
    subst x
    subst y
    subst z
    subst d
    exact originalResidueGraphRightZeroExtendTerms_slot_linear_true31 S f hf V U h t.1 t.2
  · refine ⟨0,fun a => ?_⟩
    let W := V.append (Table.Walk.cons (p:=p) a U)
    have hw : W.deg+r=n := by
      dsimp only [W]
      rw [deg_append,deg_cons,h]
    have boolBad {i j l : Bool} (e : ¬ (i=true ∧ l=true)) : (i && (j && l))=false := by
      cases i <;> cases j <;> cases l <;> simp_all
    have hW : originalResidueGraphRightWordFlag31 S W=false := by
      dsimp only [W]
      rw [originalResidueGraphRightWordFlag_append31,originalResidueGraphRightWordFlag_cons31]
      exact boolBad t
    exact (originalResidueGraphRightZeroExtendTerms_notAllRight31 S f W hw hW).trans
      (LinearMap.zero_apply a).symm

#print axioms originalResidueGraphRightZeroExtendTerms_multilinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
