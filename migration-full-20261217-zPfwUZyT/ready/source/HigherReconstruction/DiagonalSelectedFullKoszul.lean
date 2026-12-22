import HigherReconstruction.PeifferCountDiagram
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData
open MvPowerSeries DiagonalMixed

universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h]
  {I : Type w} [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)] {e : Bool}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

/-- Full pre-point Koszul endomorphism model: clean split columns suffice.
Unlike the post-point residual adapter this permits the linear terms of
actual quadratic/hyperbolic directions in the original f. -/
structure FullValid (D : SideData k I e J) (m : Ops k (Sigma J)) : Prop where
  split : Splits D.f D.b
  clean : ∀ i, constantCoeff (D.b i) = 0
  morphism : Taylor D.b e (susp J) m D.out
  inverse : Good e D.out D.inv

omit [Fintype I] in
theorem clean_iff (f : k →+* h) (b : I → MvPowerSeries I k) :
    (∀ i, constantCoeff (columns f b i) = 0) ↔ ∀ i, constantCoeff (b i) = 0 := by
  constructor
  · intro g i
    apply f.injective
    have hx := g i
    rw [columns,MvPowerSeries.constantCoeff_map] at hx
    rwa [map_zero]
  · intro g i
    rw [columns,MvPowerSeries.constantCoeff_map,g i,map_zero]

theorem fullValid_iff (D : SideData k I e J) (m : Ops k (Sigma J)) (f : k →+* h) :
    (D.change f).FullValid (ops f m) ↔ D.FullValid m := by
  constructor
  · intro v
    exact ⟨(split_iff f _ _).mp v.split,(clean_iff f _).mp v.clean,
      (taylor_iff f).mp v.morphism,(good_iff f _).mp v.inverse⟩
  · intro v
    exact ⟨(split_iff f _ _).mpr v.split,(clean_iff f _).mpr v.clean,
      (taylor_iff f).mpr v.morphism,(good_iff f _).mpr v.inverse⟩

theorem FullValid.quasi {D : SideData k I e J} {m : Ops k (Sigma J)} (v : D.FullValid m)
    (hm : Minimal (susp J) m) : HasMap e D.b m hm :=
  ⟨D.out,v.morphism,(v.morphism.quasi_iff hm v.clean).mpr ⟨D.inv,v.inverse⟩⟩

theorem HasMap.make_full {D : SideData k I e J} {m : Ops k (Sigma J)}
    (sp : Splits D.f D.b) (h : ∀ i, constantCoeff (D.b i) = 0)
    (hm : Minimal (susp J) m) (r : HasMap e D.b m hm) :
    ∃ X : SideData k I e J, X.f = D.f ∧ X.b = D.b ∧ X.FullValid m := by
  obtain ⟨F,t,hF⟩ := r
  obtain ⟨U,hU⟩ := (t.quasi_iff hm h).mp hF
  exact ⟨⟨D.f,D.b,F,U⟩,rfl,rfl,sp,h,t,hU⟩

#print axioms fullValid_iff
#print axioms FullValid.quasi
#print axioms HasMap.make_full
end HigherReconstruction.ContactDescent.Small.SideData
end
