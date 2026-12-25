import HigherReconstruction.HHPeriodMorphism
import HigherReconstruction.DiagonalPeriodMatch

/-! The existing TR3 and five-lemma proof determines a specific cone
vertex map. Keep its two commuting squares, and when lifting it back
to chains keep the exact degree-zero forward class as well. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (exacts)
universe u v
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {O : Type v} {C : HigherReconstruction.Periodic.Cat.{u} O}
  {X Y Z : O} {a : C.Hom X Y} {b b' : C.Hom Y Z} {c c' : C.Hom Z X}

theorem actualChosenConeVertexAutomorphismKeepsBothSquares85 (fill : C.Fill)
    (t : C.Triangle a b c) (s : C.Triangle a b' c') :
    ∃ v : C.Iso Z Z 0, C.mul b v.hom = b' ∧ C.mul v.hom c' = c := by
  let i := Iso.refl C X
  let j := Iso.refl C Y
  have e : C.mul a j.hom = C.mul i.hom a := (C.mul_one a).trans (C.one_mul a).symm
  obtain ⟨z,hz,eb,ec⟩ := fill t s i.grade j.grade e
  have h (T : O) : Function.Bijective (C.post hz T 0 0 (by omega)) := by
    exact five (C.post i.grade T 0 0 (by omega)) (C.post j.grade T 0 0 (by omega))
      (C.post hz T 0 0 (by omega))
      (C.post i.grade T (0+1) (0+1) (by omega)) (C.post j.grade T (0+1) (0+1) (by omega))
      (t.cov₁ T 0) (t.cov₂ T 0) (t.cov₃ T 0) (s.cov₁ T 0) (s.cov₂ T 0) (s.cov₃ T 0)
      (C.square t.ga s.ga i.grade j.grade e T 0 0 (by omega))
      (C.square t.gb s.gb j.grade hz eb T 0 0 (by omega))
      (C.square t.gc s.gc hz i.grade ec T 0 (0+1) rfl)
      (C.square t.ga s.ga i.grade j.grade e T (0+1) (0+1) (by omega))
      (C.iso_post i T 0).surjective (C.iso_post j T 0)
      (C.iso_post i T (0+1)) (C.iso_post j T (0+1)).injective
  obtain ⟨v,hv⟩ := C.iso_of_post hz h
  refine ⟨v,?_,?_⟩
  · exact (congrArg (C.mul b) hv).trans (eb.trans (C.one_mul b'))
  · exact (congrArg (fun x => C.mul x c') hv).trans (ec.symm.trans (C.mul_one c))

namespace DG
variable {k : Type u} [Field k] [Enriched k C] (A : DG k C)

theorem actualSpecifiedOldIsoHasMarkedChainRepresentatives85 (v : C.Iso X Y 0) :
    ∃ m : A.chain.table.Match X Y, (A.zeroClass X Y (Table.degreeZero m.f)).val = v.hom := by
  obtain ⟨x,hx⟩ := (A.zeroClass X Y).surjective ⟨v.hom,v.grade⟩
  obtain ⟨y,hy⟩ := (A.zeroClass Y X).surjective ⟨v.inv,by simpa only [neg_zero] using v.cog⟩
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  refine ⟨⟨x,y,?_,?_⟩,congrArg Subtype.val hx⟩
  · apply (A.zeroClass X X).injective
    apply Subtype.ext
    rw [composeClass,unitClass]
    exact (congrArg₂ C.mul (congrArg Subtype.val hx) (congrArg Subtype.val hy)).trans v.left
  · apply (A.zeroClass Y Y).injective
    apply Subtype.ext
    rw [composeClass,unitClass]
    exact (congrArg₂ C.mul (congrArg Subtype.val hy) (congrArg Subtype.val hx)).trans v.right

#print axioms actualChosenConeVertexAutomorphismKeepsBothSquares85
#print axioms actualSpecifiedOldIsoHasMarkedChainRepresentatives85
end DG
end HigherReconstruction.Periodic.Cat
end
