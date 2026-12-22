import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! Geometric third-object comparison only. For each original closed
arrow, specify its particular standard block cone and the native Test
that it represents. Any other native Test over that *same closed arrow*
is then connected to the standard one by an actual H⁰ match. The
closure comparison does not identify the sign of the connecting arrow. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w} (T : Table.{u,v,w} k S)

theorem nativeTest_match_fixedStandard21
    (std : ∀ {X Y : S}, T.ZMap X Y 0 → S)
    (hs : ∀ {X Y : S} (f : T.ZMap X Y 0), HasCone f (std f))
    {X Y Z : S} (t : T.Test X Y Z) (ht : t.represents) :
    Nonempty (T.Match (std t.f) Z) := by
  obtain ⟨c,hc,hrep⟩ := hs t.f
  exact c.match_of_sameClosed31 t hc.symm hrep ht

theorem nativeTestHull_iff_fixedStandardCones21
    (std : ∀ {X Y : S}, T.ZMap X Y 0 → S)
    (hs : ∀ {X Y : S} (f : T.ZMap X Y 0), HasCone f (std f)) (K X : S) :
    T.Hull K X ↔
      ∀ P : S → Prop,
        (∀ {A B : S} {n : ℤ}, T.GrSplit A B n → P B → P A) →
        (∀ {A B : S} (f : T.ZMap A B 0), P A → P B → P (std f)) →
        P K → P X := by
  constructor
  · intro h P hsplit hcone hk
    induction h with
    | base => exact hk
    | @summand X Y n e _ ih => exact hsplit e ih
    | @cone X Y Z e _ _ ih jh =>
      obtain ⟨t,ht⟩ := e
      obtain ⟨m⟩ := nativeTest_match_fixedStandard21 T std hs t ht
      exact hsplit (n:=0) ⟨degreeZero m.g,degreeZero m.f,m.fg⟩ (hcone t.f ih jh)
  · intro h
    refine h (T.Hull K) (fun e hx => .summand e hx) ?_ .base
    intro X Y f hx hy
    obtain ⟨t,_,ht⟩ := hs f
    exact .cone ⟨t,ht⟩ hx hy

#print axioms nativeTest_match_fixedStandard21
#print axioms nativeTestHull_iff_fixedStandardCones21
end HigherReconstruction.PointRecovery.Morita.Table
end
