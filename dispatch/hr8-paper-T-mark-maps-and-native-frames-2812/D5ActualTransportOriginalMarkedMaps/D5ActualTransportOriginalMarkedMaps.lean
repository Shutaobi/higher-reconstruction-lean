import D5ActualBundleStructureIsoAlongIso

/-! The chosen original inclusion and projection have fixed
transport formulas. No independent point or choice of target
marking enters. The projector is the image of the old e₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} {T : Y.Modules}

def nativeActualTransportOriginalInclusion (ε : X ≅ Y)
    (j : nativeStructureModule Y ⟶ T) :
    nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj T :=
  (nativeActualBundleStructureIsoAlongIso ε).inv ≫ (nativeActualBundleTransportAlongIso ε).map j

def nativeActualTransportOriginalProjection (ε : X ≅ Y)
    (p : T ⟶ nativeStructureModule Y) :
    (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X :=
  (nativeActualBundleTransportAlongIso ε).map p ≫ (nativeActualBundleStructureIsoAlongIso ε).hom

theorem nativeActualTransportOriginal_split_reads (ε : X ≅ Y)
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (split : j ≫ p = 𝟙 _) :
    nativeActualTransportOriginalInclusion ε j ≫ nativeActualTransportOriginalProjection ε p = 𝟙 _ := by
  let F := nativeActualBundleTransportAlongIso ε
  let o := nativeActualBundleStructureIsoAlongIso ε
  change (o.inv ≫ F.map j) ≫ (F.map p ≫ o.hom) = 𝟙 _
  calc
    _ = o.inv ≫ F.map (j ≫ p) ≫ o.hom := by simp only [Functor.map_comp, Category.assoc]
    _ = o.inv ≫ (𝟙 (F.obj (nativeStructureModule Y))) ≫ o.hom :=
      congrArg (fun f : F.obj (nativeStructureModule Y) ⟶ F.obj (nativeStructureModule Y) =>
        o.inv ≫ f ≫ o.hom)
        ((congrArg (fun k : nativeStructureModule Y ⟶ nativeStructureModule Y => F.map k) split).trans
          (F.map_id (nativeStructureModule Y)))
    _ = _ := by rw [Category.id_comp, o.inv_hom_id]

theorem nativeActualTransportOriginal_mark_reads (ε : X ≅ Y)
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (e₀ : End T) (mark : p ≫ j = e₀) :
    nativeActualTransportOriginalProjection ε p ≫ nativeActualTransportOriginalInclusion ε j =
      (nativeActualBundleTransportAlongIso ε).map e₀ := by
  let F := nativeActualBundleTransportAlongIso ε
  let o := nativeActualBundleStructureIsoAlongIso ε
  change (F.map p ≫ o.hom) ≫ (o.inv ≫ F.map j) = F.map e₀
  calc
    _ = F.map p ≫ (o.hom ≫ o.inv) ≫ F.map j := by simp only [Category.assoc]
    _ = _ := by rw [o.hom_inv_id, Category.id_comp, ← Functor.map_comp, mark]

#print axioms nativeActualTransportOriginalInclusion
#print axioms nativeActualTransportOriginalProjection
#print axioms nativeActualTransportOriginal_split_reads
#print axioms nativeActualTransportOriginal_mark_reads
end HigherReconstruction.D5ActualAffine
end
