import HigherReconstruction.HHPeriodFractions

/-!
# A quasi-equivalence induces an equivalence of the intrinsic quotients

This is proved for each oriented arrow separately. No quasi-inverse
functor on the perfect categories or the quotients is chosen.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.Functor.Equivalence
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D W : Cat.{u} U}
  {f : O → U} {F : Functor C D f} {q : Functor C V id} {r : Functor D W id}
  {J : Functor V W f} {X Y Z : O} {T : U} {i : ℤ}

variable (h : F.Equivalence) (v : RoofCalculus q C.Intrinsic)
  (c : CommonRefinement r D.Intrinsic) (cones : C.Cones) (cones' : D.Cones)
  (fill : D.Fill) (sq : Factors q (F.follow r) J)

include h v c cones cones' fill in
theorem reflect_zero {a : C.Hom X Y} (ha : a ∈ C.W X Y i)
    (z : r.map (F.map a) = 0) : q.map a = 0 := by
  obtain ⟨T,s,d,eq⟩ := c.kill cones' (F.grade ha) z
  obtain ⟨Z,⟨e⟩⟩ := h.2 T
  obtain ⟨t,dt,u⟩ := h.lift_den cones fill e d
  obtain ⟨p,hp⟩ := v.invert dt
  have ht : t ∈ C.W Z X 0 := by
    obtain ⟨_,_,_,tri,_⟩ := dt
    exact tri.ga
  have w : C.mul t a = 0 := by
    apply F.faithful_at (h.1 Z Y _).injective (C.mul_mem ht ha)
    rw [F.mul,u,D.assoc,eq,D.mul_zero]
  apply p.cancel_zero
  rw [hp,← q.mul,w,map_zero]

include h v c cones cones' fill sq in
theorem quotient_injective (X Y : O) (i : ℤ) : Function.Injective (J.atDeg X Y i) := by
  apply (inj_iff _).mpr
  intro a ha
  have z : J.map a.val = 0 := congrArg Subtype.val ha
  obtain ⟨Z,s,b,d,hb,eq⟩ := v.represent a.property
  have w : r.map (F.map b) = 0 := by
    erw [← F.follow_map r b,← sq b,← eq,J.mul (q.map s) a.val,z,W.mul_zero]
  obtain ⟨p,hp⟩ := v.invert d
  apply Subtype.ext
  change a.val = 0
  apply p.cancel_zero
  rw [hp,eq]
  exact h.reflect_zero v c cones cones' fill hb w

include h v cones fill sq in
theorem quotient_surjective (w : RoofCalculus r D.Intrinsic)
    (X Y : O) (i : ℤ) : Function.Surjective (J.atDeg X Y i) := by
  intro x
  obtain ⟨T,s,b,d,hb,eq⟩ := w.represent x.property
  obtain ⟨Z,⟨e⟩⟩ := h.2 T
  obtain ⟨t,dt,u⟩ := h.lift_den cones fill e d
  obtain ⟨a,ha,p⟩ := F.full_at (h.1 Z Y i).surjective (D.mul_mem' e.grade hb (by omega))
  obtain ⟨i₀,hi₀⟩ := v.invert dt
  refine ⟨⟨V.mul i₀.inv (q.map a),V.mul_mem' i₀.cog (q.grade ha) (by omega)⟩,Subtype.ext ?_⟩
  change J.map (V.mul i₀.inv (q.map a)) = x.val
  apply (J.iso i₀).cancel
  change W.mul (J.map i₀.hom) _ = W.mul (J.map i₀.hom) _
  erw [← J.mul,← V.assoc,i₀.left,V.one_mul,sq a,hi₀,sq t,F.follow_map r a,F.follow_map r t,
    u,p,r.mul e.hom s,r.mul e.hom b,W.assoc,eq]

include h v c cones cones' fill sq in
theorem quotient (w : RoofCalculus r D.Intrinsic) : J.Equivalence := by
  refine ⟨fun X Y i => ⟨h.quotient_injective v c cones cones' fill sq X Y i,
    h.quotient_surjective v cones fill sq w X Y i⟩,?_⟩
  intro T
  obtain ⟨X,⟨e⟩⟩ := h.2 T
  exact ⟨X,⟨r.iso e⟩⟩

end Cat.Functor.Equivalence

end HigherReconstruction.Periodic
