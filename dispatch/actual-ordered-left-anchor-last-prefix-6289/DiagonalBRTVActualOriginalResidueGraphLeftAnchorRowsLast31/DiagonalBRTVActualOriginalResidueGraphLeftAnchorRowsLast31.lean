import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorEndPrefix31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRowsNeighbors31

/-! Exact final element of the actual original ordered anchor list.
The preceding list has exactly as many entries as the original
pure-left word has letters. The selected last value has the
literal all-left prefix and the same native right suffix. -/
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

def originalResidueGraphLeftAnchorEndRow31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    ((G).hom (.inr Y) (.inl ())).X n :=
  originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ())
    (originalResidueGraphLeftAnchorEndPrefix31 S V P) U (by
      rw [originalResidueGraphLeftAnchorEndPrefix_deg31,deg_nil,add_zero,h])

private theorem originalResidueGraphLeftAnchorNilRow_prefix_congr31 (f : TermsAt (G) r)
    (U : Table.Walk S.supported.dg Y (K₀))
    {P Q : Table.Walk (G) (.inl ()) (.inl ())}
    {hP : P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+U.deg+(r-1)=n}
    {hQ : Q.deg+(Table.Walk.nil (L:=(LC)) ()).deg+U.deg+(r-1)=n} (e : P=Q) :
    originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) P U hP =
      originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) Q U hQ := by
  subst Q
  rfl

theorem originalResidueGraphLeftAnchorEndRow_nil31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+U.deg+(r-1)=n) :
    originalResidueGraphLeftAnchorEndRow31 S f (Table.Walk.nil (L:=(LC)) ()) P U h =
      originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) P U h :=
  originalResidueGraphLeftAnchorNilRow_prefix_congr31 S f U
    (originalResidueGraphLeftAnchorEndPrefix_nil31 S P)

theorem originalResidueGraphLeftAnchorEndRow_advance31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+(r-1)=n) :
    originalResidueGraphLeftAnchorEndRow31 S f V (originalResidueGraphAdvanceLeftAnchor31 S P a) U
      (originalResidueGraphAdvanceLeftAnchor_grade31 S a V P U h) =
    originalResidueGraphLeftAnchorEndRow31 S f (Table.Walk.cons (p:=p) a V) P U h :=
  originalResidueGraphLeftAnchorNilRow_prefix_congr31 S f U
    (originalResidueGraphLeftAnchorEndPrefix_advance31 S a V P)

theorem originalResidueGraphLeftAnchorRows_last31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    ∃ T : List (((G).hom (.inr Y) (.inl ())).X n),
      originalResidueGraphLeftAnchorRows31 S f V P U h =
        T++[originalResidueGraphLeftAnchorEndRow31 S f V P U h] := by
  refine Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+(r-1)=n),
    ∃ T : List (((G).hom (.inr Y) (.inl ())).X n),
      originalResidueGraphLeftAnchorRows31 S f v P U h =
        T++[originalResidueGraphLeftAnchorEndRow31 S f v P U h]) ?_ ?_ V P h
  · intro P₀ h₀
    exact ⟨[],congrArg (fun x => [x]) (originalResidueGraphLeftAnchorEndRow_nil31 S f P₀ U h₀).symm⟩
  · intro s₀ t₀ p₀ a v ih P₀ h₀
    let Q := originalResidueGraphAdvanceLeftAnchor31 S P₀ a
    let h₁ := originalResidueGraphAdvanceLeftAnchor_grade31 S a v P₀ U h₀
    let x := originalResidueGraphLeftAnchorRow31 S f (Table.Walk.cons (p:=p₀) a v) P₀ U h₀
    obtain ⟨T,e⟩ := ih Q h₁
    refine ⟨x::T,?_⟩
    calc
      _ = x::originalResidueGraphLeftAnchorRows31 S f v Q U h₁ := rfl
      _ = x::(T++[originalResidueGraphLeftAnchorEndRow31 S f v Q U h₁]) := congrArg (List.cons x) e
      _ = _ := congrArg (fun y => (x::T)++[y])
        (originalResidueGraphLeftAnchorEndRow_advance31 S f a v P₀ U h₀)

theorem originalResidueGraphLeftAnchorRows_last_position31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    ∃ T : List (((G).hom (.inr Y) (.inl ())).X n),
      T.length=nativeHochWalkLength31 V ∧
      originalResidueGraphLeftAnchorRows31 S f V P U h =
        T++[originalResidueGraphLeftAnchorEndRow31 S f V P U h] := by
  obtain ⟨T,e⟩ := originalResidueGraphLeftAnchorRows_last31 S f V P U h
  refine ⟨T,?_,e⟩
  have hl := originalResidueGraphLeftAnchorRows_length31 S f V P U h
  rw [e,List.length_append,List.length_cons,List.length_nil] at hl
  omega

#print axioms originalResidueGraphLeftAnchorEndRow_advance31
#print axioms originalResidueGraphLeftAnchorRows_last31
#print axioms originalResidueGraphLeftAnchorRows_last_position31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
