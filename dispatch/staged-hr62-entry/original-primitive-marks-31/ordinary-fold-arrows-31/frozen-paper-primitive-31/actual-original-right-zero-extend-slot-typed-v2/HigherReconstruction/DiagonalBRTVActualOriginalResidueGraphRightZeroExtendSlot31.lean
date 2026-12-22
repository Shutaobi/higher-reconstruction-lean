import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendTerms31

/-! Read a varying homogeneous slot of the raw extension when both
flanks are the literal original right words. The native map
preserves the same inserted arrow and exact output degree. -/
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

variable {r n p : ℤ} {X Y Z B : S.supported.Obj}

theorem originalResidueGraphRightZeroExtendTerms_slot_map31
    (f : TermsAt (D) r) (V : Table.Walk (D) Y Z) (U : Table.Walk (D) X B)
    (h : V.deg+(p-1+U.deg)+r=n) (a : ((D).hom B Y).X p) :
    Slot (originalResidueGraphRightZeroExtendTerms31 S f) (V.map (J)) (U.map (J))
      (p:=p) (by rw [deg_map,deg_map,h])
      (show ((G).hom (.inr B) (.inr Y)).X p from a) =
      (show ((G).hom (.inr X) (.inr Z)).X n from Slot (L:=(D)) (p:=p) (r:=r) (n:=n) f V U h a) := by
  let w : Table.Walk (D) X Z := V.append (Table.Walk.cons (p:=p) a U)
  have hw : w.deg+r=n := by
    dsimp only [w]
    rw [deg_append,deg_cons,h]
  have hmap : (w.map (J)).deg+r=n := by rw [deg_map,hw]
  let wg : Table.Walk (G) (.inr X) (.inr Z) := (V.map (J)).append
    (Table.Walk.cons (p:=p) (show ((G).hom (.inr B) (.inr Y)).X p from a) (U.map (J)))
  have ew : wg=w.map (J) := (map_append (J) V (Table.Walk.cons (p:=p) a U)).symm
  have hg : wg.deg+r=n :=
    (congrArg (fun v : Table.Walk (G) (.inr X) (.inr Z) => v.deg+r) ew).trans hmap
  exact (term_congr (originalResidueGraphRightZeroExtendTerms31 S f) (ea:=hg) (eb:=hmap) ew).trans
    (originalResidueGraphRightZeroExtendTerms_map31 S f w hw)

#print axioms originalResidueGraphRightZeroExtendTerms_slot_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
