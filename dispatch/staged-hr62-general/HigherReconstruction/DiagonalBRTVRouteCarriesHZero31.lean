import HigherReconstruction.DiagonalBRTVCanonicalAugmentationHZero31

/-! Arrow marks along the same actual dg route, including backward
legs. Endpoint matching alone is deliberately a weaker assertion. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
open DiagonalTower
open DiagonalClasses (exacts onH)
open Table (degreeZero)
universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

/-- Each forward leg acts by its actual H⁰ map and its named endpoint
matches. Backward legs reverse that relation; composition keeps the
same intermediate class and the same two intermediate objects. -/
def carriesHZero31 : {C D : Category.{u,v,w} k} → Route C D →
    (X Y : C.Obj) → (U V : D.Obj) → C.dg.Hom X Y 0 → D.dg.Hom U V 0 → Prop
  | _,D,.forward F,X,Y,U,V,f,g =>
    ∃ (a : D.dg.Match (F.obj X) U) (b : D.dg.Match (F.obj Y) V),
      Table.Match.hzeroTransport31 a b (F.toEmbedding.mapH X Y f) = g
  | _,_,.symm r,X,Y,U,V,f,g => carriesHZero31 r U V X Y g f
  | _,D,.trans r s,X,Y,U,V,f,g =>
    ∃ (B C : D.Obj) (z : D.dg.Hom B C 0),
      carriesHZero31 r X Y B C f z ∧ carriesHZero31 s B C U V z g

theorem carriesHZero_endpoints31 {C D : Category.{u,v,w} k} (r : Route C D) :
    ∀ {X Y : C.Obj} {U V : D.Obj} {f : C.dg.Hom X Y 0} {g : D.dg.Hom U V 0},
      r.carriesHZero31 X Y U V f g → r.carries X U ∧ r.carries Y V := by
  induction r with
  | forward F =>
    intro X Y U V f g h
    obtain ⟨a,b,_⟩ := h
    exact ⟨⟨a⟩,⟨b⟩⟩
  | symm _ ih =>
    intro X Y U V f g h
    exact ih h
  | trans _ _ ih jh =>
    intro X Y U V f g h
    obtain ⟨B,C,z,hf,hg⟩ := h
    obtain ⟨a,b⟩ := ih hf
    obtain ⟨p,q⟩ := jh hg
    exact ⟨⟨B,a,p⟩,⟨C,b,q⟩⟩

/-- The actual identity dg leg equipped with the two given
augmentations transports exactly the class specified by the natural
square, not an arbitrary morphism between those endpoints. -/
theorem identityLeg_carriesHZero31 (C : Category.{u,v,w} k)
    {B₀ B₁ Q₀ Q₁ : C.Obj} (a : C.dg.Match B₀ Q₀) (b : C.dg.Match B₁ Q₁)
    (f : C.dg.Hom B₀ B₁ 0) (g : C.dg.Hom Q₀ Q₁ 0)
    (h : C.dg.comp (zero_add (0:ℤ)) (degreeZero b.f) f =
      C.dg.comp (zero_add (0:ℤ)) g (degreeZero a.f)) :
    (identityLeg C).carriesHZero31 B₀ B₁ Q₀ Q₁ f g := by
  refine ⟨a,b,?_⟩
  change Table.Match.hzeroTransport31 a b (onH (Chain.id (C.dg.hom B₀ B₁)) 0 f) = g
  have hid : onH (Chain.id (C.dg.hom B₀ B₁)) 0 f = f := by
    obtain ⟨z,rfl⟩ := (exacts (C.dg.hom B₀ B₁) 0).mkQ_surjective f
    rfl
  rw [hid]
  exact Table.Match.hzeroTransport_square31 a b f g h

/-- Normalize the chosen route by the actual two-term augmentation
before crossing the genuine folding route on the original literal
closed arrow. -/
theorem precomposeAugmentationHZero31 {C D : Category.{u,v,w} k} (r : Route C D)
    {B₀ B₁ Q₀ Q₁ : C.Obj} {U V : D.Obj}
    (a : C.dg.Match B₀ Q₀) (b : C.dg.Match B₁ Q₁)
    (f : C.dg.Hom B₀ B₁ 0) (g : C.dg.Hom Q₀ Q₁ 0) (z : D.dg.Hom U V 0)
    (h : C.dg.comp (zero_add (0:ℤ)) (degreeZero b.f) f =
      C.dg.comp (zero_add (0:ℤ)) g (degreeZero a.f))
    (hr : r.carriesHZero31 B₀ B₁ U V f z) :
    ((identityLeg C).symm.trans r).carriesHZero31 Q₀ Q₁ U V g z :=
  ⟨B₀,B₁,f,identityLeg_carriesHZero31 C a b f g h,hr⟩

#print axioms carriesHZero31
#print axioms carriesHZero_endpoints31
#print axioms identityLeg_carriesHZero31
#print axioms precomposeAugmentationHZero31
end HigherReconstruction.PointRecovery.Morita.Route
end
