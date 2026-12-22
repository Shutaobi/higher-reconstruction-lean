import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31
import HigherReconstruction.DiagonalWalkRecursion

/-! Literal coefficient of the right seam extension, on a given
original suffix display. A native replacement is rejoined in the
same actual right embedding before applying the original cochain.
This is neither a global cochain definition nor a map on classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueRightSeam_append_assoc31 {A B C D : Unit ⊕ S.supported.Obj}
    (V : Table.Walk (G) C D) (W : Table.Walk (G) B C) (T : Table.Walk (G) A B) :
    (V.append W).append T = V.append (W.append T) := by
  induction V with
  | nil => rfl
  | cons a V ih => exact congrArg (fun w => Table.Walk.cons a w) ih

theorem originalResidueGraphRightSeam_rejoin31 {X Y Z D : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ()))
    (L : Table.Walk S.supported.dg Z X) (W : Table.Walk S.supported.dg Y D)
    (a : (S.supported.dg.hom D Z).X p) :
    A.append ((L.append (.cons a W)).map (Table.Graph.right (F))) =
      (A.append (L.map (Table.Graph.right (F)))).append
        (.cons ((Table.Graph.right (F)).push D Z p a) (W.map (Table.Graph.right (F)))) := by
  rw [map_append,map_cons]
  exact (originalResidueRightSeam_append_assoc31 S A (L.map (Table.Graph.right (F)))
    (.cons ((Table.Graph.right (F)).push D Z p a) (W.map (Table.Graph.right (F))))).symm

theorem originalResidueGraphRightSeam_rejoinDegree31 {X Y Z D : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ()))
    (L : Table.Walk S.supported.dg Z X) (W : Table.Walk S.supported.dg Y D)
    (a : (S.supported.dg.hom D Z).X p)
    (h : (A.append (L.map (Table.Graph.right (F)))).deg+
        (p-1+(W.map (Table.Graph.right (F))).deg)+r=n) :
    (A.append ((L.append (.cons a W)).map (Table.Graph.right (F)))).deg+r=n := by
  rw [originalResidueGraphRightSeam_rejoin31 S A L W a,deg_append,deg_cons]
  exact h

def originalResidueGraphRightSeamEval31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (h : ((originalResidueGraphInsertedRightPrefix31 S V b P).append
      (U.map (Table.Graph.right (F)))).deg+r=n) : ((G).hom (.inr Y) (.inl ())).X n :=
  twist (V.deg+r-1) (f ((originalResidueGraphInsertedRightPrefix31 S V b P).append
      (U.map (Table.Graph.right (F)))) h)

theorem originalResidueGraphRightSeam_replacement_read31 {B X Y Z D : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (L : Table.Walk S.supported.dg Z X)
    (W : Table.Walk S.supported.dg Y D) (a : (S.supported.dg.hom D Z).X p)
    (h : ((originalResidueGraphInsertedRightPrefix31 S V b P).append
      (L.map (Table.Graph.right (F)))).deg+(p-1+(W.map (Table.Graph.right (F))).deg)+r=n) :
    originalResidueGraphRightSeamEval31 S f V b P (L.append (.cons a W))
        (originalResidueGraphRightSeam_rejoinDegree31 S
          (originalResidueGraphInsertedRightPrefix31 S V b P) L W a h) =
      twist (V.deg+r-1) (Slot f
        ((originalResidueGraphInsertedRightPrefix31 S V b P).append (L.map (Table.Graph.right (F))))
        (W.map (Table.Graph.right (F))) h ((Table.Graph.right (F)).push D Z p a)) := by
  exact congrArg (twist (V.deg+r-1)) (term_congr f (originalResidueGraphRightSeam_rejoin31 S
    (originalResidueGraphInsertedRightPrefix31 S V b P) L W a))

#print axioms originalResidueGraphRightSeam_rejoin31
#print axioms originalResidueGraphRightSeam_replacement_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
