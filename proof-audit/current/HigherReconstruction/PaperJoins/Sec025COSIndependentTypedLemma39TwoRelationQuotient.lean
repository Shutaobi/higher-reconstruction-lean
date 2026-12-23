import HigherReconstruction.PaperJoins.Sec025COSGenuineCobarFreeSecondTensorToNativeMacro

/- Append after the independently probed free-second-tensor module (or import its
official name above). This is the *external* contextual basis presentation of
COS, arXiv:2404.06610v3, Lemma 3.9, NOT a comap or a redefinition of unitSpan. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem pathAppend39 {B : Type} {K : Incidence B O} {i j l : O} {x y : List B}
    (p : K.Path i j x) : K.Path j l y → K.Path i l (x ++ y) := by
  induction p with
  | nil => exact fun q => q
  | cons hs ht _ ih => exact fun q => .cons hs ht (ih q)

def cosFreePaste39 {i j l : O} (P : ActualCobarFreePath21 H i j)
    (T : ActualCobarFreePath21 H j l) : ActualCobarFreePath21 H i l :=
  ⟨P.val ++ T.val,pathAppend39 P.property T.property⟩

def cosFreeBlock39 {i j : O} (v : OriginalPositivePath21 H i j) :
    ActualCobarFreePath21 H i j :=
  ⟨[⟨(i,j),v⟩],.cons rfl rfl (.nil j)⟩

def cosFreeEta39 (W : Objectwise H g u m) (j : O) : ActualCobarFreePath21 H j j :=
  let a := W.corner_unit j
  cosFreeBlock39 ⟨[a.val],.cons a.property.1 a.property.2 (.nil j),List.cons_ne_nil _ _⟩

/-- The paper's first generator has the *opposite* sign to Rel.unit:
outer formal identity minus the enclosed old vertex unit. -/
def cosFreeUnitVector39 (W : Objectwise H g u m) {i j l : O}
    (P : ActualCobarFreePath21 H i j) (T : ActualCobarFreePath21 H j l) :
    ActualCobarFreePath21 H i l →₀ k :=
  Finsupp.single (cosFreePaste39 P T) 1 -
    Finsupp.single (cosFreePaste39 (cosFreePaste39 P (cosFreeEta39 W j)) T) 1

def cosFreeMarkedVector39 {i s t l : O} (P : ActualCobarFreePath21 H i s)
    (v : OriginalPositivePath21 H s t) (T : ActualCobarFreePath21 H t l) :
    ActualCobarFreePath21 H i l →₀ k :=
  Finsupp.single (cosFreePaste39 (cosFreePaste39 P (cosFreeBlock39 v)) T) 1

inductive ActualCOSRelation39 (W : Objectwise H g u m) (i l : O) :
    (ActualCobarFreePath21 H i l →₀ k) → Prop where
  | unit (j : O) (P : ActualCobarFreePath21 H i j) (T : ActualCobarFreePath21 H j l) :
      ActualCOSRelation39 W i l (cosFreeUnitVector39 W P T)
  | marked (s t : O) (P : ActualCobarFreePath21 H i s) (T : ActualCobarFreePath21 H t l)
      (v : OriginalPositivePath21 H s t) (long : 2 ≤ v.val.length) (z : O) (hit : u z ∈ v.val) :
      ActualCOSRelation39 W i l (cosFreeMarkedVector39 P v T)

def actualCOSRelationSpan39 (W : Objectwise H g u m) (i l : O) :
    Submodule k (ActualCobarFreePath21 H i l →₀ k) :=
  Submodule.span k {v | ActualCOSRelation39 W i l v}

private theorem cosFreeAtomRead39 {i l : O} (P : ActualCobarFreePath21 H i l) :
    actualCobarFreeHomLinear21 k H i l (Finsupp.single P (1:k)) =
      Finsupp.single (actualCobarFreeMacroEquiv21 H i l P) 1 := by
  change Finsupp.mapDomain (actualCobarFreeMacroEquiv21 H i l) (Finsupp.single P (1:k)) = _
  rw [Finsupp.mapDomain_single]

private theorem cosFreePasteRead39 {i j l : O} (P : ActualCobarFreePath21 H i j)
    (T : ActualCobarFreePath21 H j l) :
    actualCobarFreeMacroEquiv21 H i l (cosFreePaste39 P T) =
      paste (actualCobarFreeMacroEquiv21 H i j P) (actualCobarFreeMacroEquiv21 H j l T) :=
  actualCobarFreeMacro_paste21 H P T

private theorem cosFreeEtaRead39 (W : Objectwise H g u m) (j : O) :
    actualCobarFreeMacroEquiv21 H j j (cosFreeEta39 W j) = eta W j := rfl

private theorem cosFreeBlockRead39 {s t : O} (v : OriginalPositivePath21 H s t) :
    actualCobarFreeMacroEquiv21 H s t (cosFreeBlock39 v) =
      block v.val v.property.1 v.property.2 :=
  actualCobarFreeMacro_generator21 H v

theorem actualCOSFreeUnitVector_read39 (W : Objectwise H g u m) {i j l : O}
    (P : ActualCobarFreePath21 H i j) (T : ActualCobarFreePath21 H j l) :
    let p := actualCobarFreeMacroEquiv21 H i j P
    let t := actualCobarFreeMacroEquiv21 H j l T
    actualCobarFreeHomLinear21 k H i l (cosFreeUnitVector39 W P T) =
      -(Finsupp.single (paste (paste p (eta W j)) t) 1 - Finsupp.single (paste p t) 1) := by
  dsimp only
  simp only [cosFreeUnitVector39,map_sub,cosFreeAtomRead39,cosFreePasteRead39,cosFreeEtaRead39,neg_sub]

theorem actualCOSFreeMarkedVector_read39 {i s t l : O} (P : ActualCobarFreePath21 H i s)
    (v : OriginalPositivePath21 H s t) (T : ActualCobarFreePath21 H t l) :
    actualCobarFreeHomLinear21 k H i l (cosFreeMarkedVector39 P v T) =
      Finsupp.single
        (paste (paste (actualCobarFreeMacroEquiv21 H i s P) (block v.val v.property.1 v.property.2))
          (actualCobarFreeMacroEquiv21 H t l T)) 1 := by
  simp only [cosFreeMarkedVector39,cosFreeAtomRead39,cosFreePasteRead39,cosFreeBlockRead39]

/-- Both inclusions for the *independently generated* outer ideal. Every
original context has a licensed exterior lift, including either local empty. -/
theorem actualCOSIndependentRelations_map39 (W : Objectwise H g u m) (i l : O) :
    (actualCOSRelationSpan39 W i l).map (actualCobarFreeHomLinear21 k H i l).toLinearMap =
      unitSpan W i l := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    intro x hx
    change actualCobarFreeHomLinear21 k H i l x ∈ unitSpan W i l
    cases hx with
    | unit j P T =>
      rw [actualCOSFreeUnitVector_read39]
      exact (unitSpan W i l).neg_mem (Submodule.subset_span (Rel.unit (W:=W) j _ _))
    | marked s t P T v long z hit =>
      rw [actualCOSFreeMarkedVector_read39]
      exact Submodule.subset_span (Rel.marked (W:=W) s t _ _ v.val v.property.1 v.property.2 long z hit)
  · apply Submodule.span_le.mpr
    intro x hx
    cases hx with
    | unit j P T =>
      let p := (actualCobarFreeMacroEquiv21 H i j).symm P
      let t := (actualCobarFreeMacroEquiv21 H j l).symm T
      refine ⟨-(cosFreeUnitVector39 W p t), (actualCOSRelationSpan39 W i l).neg_mem
        (Submodule.subset_span (ActualCOSRelation39.unit (W:=W) j p t)), ?_⟩
      change actualCobarFreeHomLinear21 k H i l (-cosFreeUnitVector39 W p t) = _
      rw [map_neg,actualCOSFreeUnitVector_read39,neg_neg]
      simp only [p,t,Equiv.apply_symm_apply]
    | marked s t P T w hp ne long z hit =>
      let p := (actualCobarFreeMacroEquiv21 H i s).symm P
      let t' := (actualCobarFreeMacroEquiv21 H t l).symm T
      let v : OriginalPositivePath21 H s t := ⟨w,hp,ne⟩
      refine ⟨cosFreeMarkedVector39 p v t', Submodule.subset_span
        (ActualCOSRelation39.marked (W:=W) s t p t' v long z hit), ?_⟩
      change actualCobarFreeHomLinear21 k H i l (cosFreeMarkedVector39 p v t') = _
      rw [actualCOSFreeMarkedVector_read39]
      simp only [p,t',v,Equiv.apply_symm_apply]

def actualCOSIndependentUQuotientEquiv39 (W : Objectwise H g u m) (i l : O) :
    ((ActualCobarFreePath21 H i l →₀ k) ⧸ actualCOSRelationSpan39 W i l) ≃ₗ[k]
      ((Macro H i l →₀ k) ⧸ unitSpan W i l) :=
  Submodule.Quotient.equiv _ _ (actualCobarFreeHomLinear21 k H i l) (actualCOSIndependentRelations_map39 W i l)

theorem actualCOSIndependentUQuotient_onBlock39 (W : Objectwise H g u m) {i j : O}
    (v : OriginalPositivePath21 H i j) :
    actualCOSIndependentUQuotientEquiv39 W i j
      ((actualCOSRelationSpan39 W i j).mkQ (Finsupp.single (cosFreeBlock39 v) 1)) =
        cls W (block v.val v.property.1 v.property.2) := by
  change (unitSpan W i j).mkQ (actualCobarFreeHomLinear21 k H i j (Finsupp.single (cosFreeBlock39 v) 1)) =
    (unitSpan W i j).mkQ (Finsupp.single (block v.val v.property.1 v.property.2) 1)
  rw [cosFreeAtomRead39,cosFreeBlockRead39]

#print axioms actualCOSFreeUnitVector_read39
#print axioms actualCOSFreeMarkedVector_read39
#print axioms actualCOSIndependentRelations_map39
#print axioms actualCOSIndependentUQuotientEquiv39
#print axioms actualCOSIndependentUQuotient_onBlock39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end