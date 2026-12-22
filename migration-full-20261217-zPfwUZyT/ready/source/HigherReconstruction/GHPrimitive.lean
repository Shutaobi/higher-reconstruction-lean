import HigherReconstruction.FAClosed
import HigherReconstruction.D5GeoRanks

/-!
# Primitive summands of a finite free module over a local ring are all equivalent
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Restriction
open Summands FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
variable {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]



theorem line [Module.Free R N] [Nontrivial N] :
    ∃ (v : R →ₗ[R] N) (w : N →ₗ[R] R), w.comp v = LinearMap.id := by
  let b := Module.Free.chooseBasis R N
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨LinearMap.toSpanSingleton R N (b i),b.coord i,?_⟩
  apply LinearMap.ext
  intro a
  change b.coord i (a • b i) = a
  rw [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self_apply,if_pos rfl,smul_eq_mul,mul_one]

theorem recognize (e : Module.End R N) (he : Primitive e)
    (i : R →ₗ[R] N) (j : N →ₗ[R] R) (hji : j.comp i = LinearMap.id)
    (hi : e.comp i = i) (hj : j.comp e = j) [Nontrivial R] : i.comp j = e := by
  have h : Piece e (i.comp j) := by
    refine ⟨?_,?_,?_⟩
    · change (i.comp j).comp (i.comp j) = _
      rw [LinearMap.comp_assoc,←LinearMap.comp_assoc j,hji,LinearMap.id_comp]
    · change e.comp (i.comp j) = _
      rw [←LinearMap.comp_assoc,hi]
    · change (i.comp j).comp e = _
      rw [LinearMap.comp_assoc,hj]
  rcases he.2.2 _ h with hz | z
  · have z : (j.comp (i.comp j)).comp i = 0 := by rw [hz];simp
    rw [←LinearMap.comp_assoc,hji,LinearMap.id_comp,hji] at z
    exact absurd (LinearMap.congr_fun z (1:R)) one_ne_zero
  · exact z

variable [IsLocalRing R] [Module.Finite R N] [Module.Free R N]

theorem rank_one (e : Module.End R N) (he : Primitive e) :
    ∃ (i : R →ₗ[R] N) (j : N →ₗ[R] R), i.comp j = e ∧ j.comp i = LinearMap.id := by
  let P := LinearMap.range e
  let m := P.subtype
  let r := e.rangeRestrict
  have re (x : N) : e (e x) = e x := LinearMap.congr_fun he.1 _
  have h₁ : e.comp m = m := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    exact re x
  have h₂ : r.comp e = r := LinearMap.ext fun x => Subtype.ext (re x)
  have hm : r.comp m = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h₁ x)
  letI : Module.Finite R P := Module.Finite.of_surjective r e.surjective_rangeRestrict
  letI : Module.Projective R P := Module.Projective.of_split m r hm
  letI := free_projective (R:=R) (M:=P)
  have hn : Nontrivial P := by
    by_contra! h
    apply he.2.1
    exact LinearMap.ext fun x => congrArg m (Subsingleton.elim (r x) 0)
  obtain ⟨v,w,hw⟩ := line (R:=R) (N:=P)
  have hv : (w.comp r).comp (m.comp v) = LinearMap.id := by
    change w.comp ((r.comp m).comp v) = _
    rw [hm,LinearMap.id_comp,hw]
  exact ⟨m.comp v,w.comp r,recognize e he _ _ hv
    (by rw [←LinearMap.comp_assoc,h₁]) (by rw [LinearMap.comp_assoc,h₂]),hv⟩

theorem same {e f : Module.End R N} (he : Primitive e) (hf : Primitive f) : Same e f := by
  obtain ⟨i,j,ij,ji⟩ := rank_one e he
  obtain ⟨k,l,kl,lk⟩ := rank_one f hf
  refine ⟨i.comp l,k.comp j,?_,?_⟩
  · change (i.comp l).comp (k.comp j) = e
    change i.comp ((l.comp k).comp j) = _
    rw [lk,LinearMap.id_comp,ij]
  · change (k.comp j).comp (i.comp l) = f
    change k.comp ((j.comp i).comp l) = _
    rw [ji,LinearMap.id_comp,kl]

#print axioms same
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Restriction

