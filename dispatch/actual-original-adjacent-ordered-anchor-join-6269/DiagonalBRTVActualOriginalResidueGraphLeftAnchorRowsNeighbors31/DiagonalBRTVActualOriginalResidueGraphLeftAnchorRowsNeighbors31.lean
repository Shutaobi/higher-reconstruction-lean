import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRows31

/-! The first two successive actual anchor entries in the ordered
list. The second is the head of the recursion with the original
left letter advanced, without changing the native right suffix. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)

theorem originalResidueGraphLeftAnchorRows_head31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    (originalResidueGraphLeftAnchorRows31 S f V P U h).head? =
      some (originalResidueGraphLeftAnchorRow31 S f V P U h) :=
  Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+(r-1)=n),
    (originalResidueGraphLeftAnchorRows31 S f v P U h).head? =
      some (originalResidueGraphLeftAnchorRow31 S f v P U h))
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) V P h

theorem originalResidueGraphLeftAnchorRows_firstTwo31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+(r-1)=n) :
    let h' := originalResidueGraphAdvanceLeftAnchor_grade31 S a V P U h
    let Q := originalResidueGraphAdvanceLeftAnchor31 S P a
    let R₀ := originalResidueGraphLeftAnchorRows31 S f (Table.Walk.cons (p:=p) a V) P U h
    R₀.head? = some (originalResidueGraphLeftAnchorRow31 S f (Table.Walk.cons (p:=p) a V) P U h) ∧
      R₀.tail.head? = some (originalResidueGraphLeftAnchorRow31 S f V Q U h') :=
  ⟨rfl,originalResidueGraphLeftAnchorRows_head31 S f V (originalResidueGraphAdvanceLeftAnchor31 S P a) U
    (originalResidueGraphAdvanceLeftAnchor_grade31 S a V P U h)⟩

theorem originalResidueGraphLeftAnchorRows_length31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    (originalResidueGraphLeftAnchorRows31 S f V P U h).length = nativeHochWalkLength31 V+1 := by
  refine Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+(r-1)=n),
      (originalResidueGraphLeftAnchorRows31 S f v P U h).length = nativeHochWalkLength31 v+1)
    (fun _ _ => rfl) ?_ V P h
  intro s₀ t₀ p₀ a v ih P₀ h₀
  let Q := originalResidueGraphAdvanceLeftAnchor31 S P₀ a
  let h₁ := originalResidueGraphAdvanceLeftAnchor_grade31 S a v P₀ U h₀
  calc
    _ = (originalResidueGraphLeftAnchorRows31 S f v Q U h₁).length+1 := rfl
    _ = (nativeHochWalkLength31 v+1)+1 := congrArg (·+1) (ih Q h₁)
    _ = _ := by rw [nativeHochWalkLength_cons31]

#print axioms originalResidueGraphLeftAnchorRows_head31
#print axioms originalResidueGraphLeftAnchorRows_firstTwo31
#print axioms originalResidueGraphLeftAnchorRows_length31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
