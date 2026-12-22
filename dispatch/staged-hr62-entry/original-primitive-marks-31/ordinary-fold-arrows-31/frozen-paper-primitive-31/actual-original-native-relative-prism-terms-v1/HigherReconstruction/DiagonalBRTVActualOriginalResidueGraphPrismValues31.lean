import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRows31

/-! The two legal κ-target coefficients of the relative prism
are the sums of the original ordered 6251 rows. In the mixed
case the first right-remainder letter is exactly the old mixed
coefficient, in the same supported dg table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n p : ℤ} {X B : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "D" => S.supported.dg
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)

def originalResidueGraphPrismPureLeft31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (h : (V.map (I)).deg+(r-1)=n) :
    ((G).hom (.inl ()) (.inl ())).X n :=
  (originalResidueGraphLeftAnchorRows31 S f V
    (Table.Walk.nil (L:=(G)) (.inl ()))
    (Table.Walk.nil (L:=(D)) (K₀)) (by simpa only [deg_nil,zero_add,add_zero,deg_map] using h)).sum

def originalResidueGraphPrismMixed31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (b : ((D).hom B (K₀)).X p) (U : Table.Walk (D) X B)
    (h : ((V.map (I)).append (Table.Walk.cons (p:=p) b (U.map (J)))).deg+(r-1)=n) :
    ((G).hom (.inr X) (.inl ())).X n :=
  (originalResidueGraphLeftAnchorRows31 S f V
    (Table.Walk.nil (L:=(G)) (.inl ())) (Table.Walk.cons (p:=p) b U)
    (by simpa only [deg_nil,zero_add,deg_append,deg_cons,deg_map] using h)).sum

#print axioms originalResidueGraphPrismPureLeft31
#print axioms originalResidueGraphPrismMixed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
