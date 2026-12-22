import HigherReconstruction.DiagonalKellerNativeHochBarSideDisjointHeadRanks21

/-! Converse to placement under a given prefix: an actual numbered
native pair comes from precisely that many original preceding slots.
The factorization retains the same dependent site, not just its
target length or an equal-valued map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe w
variable {S : Type w}

theorem nativeKellerSidePairSites_get_factor21 {x : S} (j : ℕ) :
    ∀ {y : S} (s : NativeHochShape31 S x y) (J : NativeKellerSidePairSite21 s),
      (nativeKellerSidePairSites21 s)[j]?=some J →
      ∃ (a₀ a₁ a₂ : S) (v : NativeHochShape31 S a₂ y) (u : NativeHochShape31 S x a₀) (p q : ℤ),
        nativeHochLength31 v=j ∧
        (⟨s,J⟩ : Σ W : NativeHochShape31 S x y, NativeKellerSidePairSite21 W) =
          ⟨nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) q u)),
            nativeKellerSidePairAfter21 (a₁:=a₁) v u p q⟩ := by
  induction j with
  | zero =>
    intro y s J h
    cases s with
    | nil =>
      change none=some J at h
      cases h
    | @cons y z p t =>
      cases t with
      | nil =>
        change none=some J at h
        cases h
      | @cons a y q u =>
        let T : NativeHochShape31 S x z := .cons (z:=z) p (.cons (z:=y) q u)
        let H : NativeKellerSidePairSite21 T := NativeKellerSidePairSite21.head (a₁:=y) (a₂:=z) u p q
        change some H=some J at h
        refine ⟨a,y,z,.nil z,u,p,q,rfl,?_⟩
        exact congrArg
          (fun Q : NativeKellerSidePairSite21 T => (⟨T,Q⟩ :
            Σ V : NativeHochShape31 S x z, NativeKellerSidePairSite21 V))
          (Option.some.inj h).symm
  | succ j ih =>
    intro y s J h
    cases s with
    | nil =>
      change none=some J at h
      cases h
    | @cons y z p t =>
      let T : NativeHochShape31 S x z := .cons (z:=z) p t
      let lift : NativeKellerSidePairSite21 t → NativeKellerSidePairSite21 T :=
        NativeKellerSidePairSite21.tail (z:=z) p
      have hm : ((nativeKellerSidePairSites21 t)[j]?).map lift=some J :=
        (nativeKellerSidePairSites_tail_get21 (z:=z) t p j).symm.trans h
      generalize hq : (nativeKellerSidePairSites21 t)[j]? = K at hm
      cases K with
      | none =>
        change none=some J at hm
        cases hm
      | some Q =>
        change some (lift Q)=some J at hm
        obtain ⟨a₀,a₁,a₂,v,u,p₀,q₀,hv,hr⟩ := ih t Q hq
        let push (W : Σ U : NativeHochShape31 S x y, NativeKellerSidePairSite21 U) :
            Σ V : NativeHochShape31 S x z, NativeKellerSidePairSite21 V :=
          ⟨.cons (z:=z) p W.1,NativeKellerSidePairSite21.tail (z:=z) p W.2⟩
        have hJ : (⟨T,J⟩ : Σ V : NativeHochShape31 S x z, NativeKellerSidePairSite21 V)=push ⟨t,Q⟩ :=
          congrArg (fun P : NativeKellerSidePairSite21 T => (⟨T,P⟩ :
            Σ V : NativeHochShape31 S x z, NativeKellerSidePairSite21 V)) (Option.some.inj hm).symm
        refine ⟨a₀,a₁,a₂,.cons (z:=z) p v,u,p₀,q₀,?_,?_⟩
        · exact congrArg (fun n : ℕ => n+1) hv
        · exact hJ.trans (congrArg push hr)

#print axioms nativeKellerSidePairSites_get_factor21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
