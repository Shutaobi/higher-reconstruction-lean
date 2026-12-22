import HigherReconstruction.HHPeriodLocalization

/-!
# Isomorphisms on two vertices and on a cone

Only the existence of a completion of an ordinary commutative square
(TR3) is used as a triangulated-category input. Its being an isomorphism
on the third vertex is deduced by applying the five lemma and testing on
ordinary Hom groups.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

def Fill : Prop := ∀ {X Y Z X' Y' Z' : O}
    {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}
    {a' : C.Hom X' Y'} {b' : C.Hom Y' Z'} {c' : C.Hom Z' X'}
    {i : C.Hom X X'} {j : C.Hom Y Y'},
    C.Triangle a b c → C.Triangle a' b' c' →
    i ∈ C.W X X' 0 → j ∈ C.W Y Y' 0 → C.mul a j = C.mul i a' →
    ∃ t ∈ C.W Z Z' 0, C.mul b t = C.mul j b' ∧ C.mul c i = C.mul t c'

theorem square {X' Y' : O} {a : C.Hom X Y} {b : C.Hom X' Y'}
    {i : C.Hom X X'} {j : C.Hom Y Y'} {s : ℤ}
    (ha : a ∈ C.W X Y s) (hb : b ∈ C.W X' Y' s)
    (hi : i ∈ C.W X X' 0) (hj : j ∈ C.W Y Y' 0)
    (e : C.mul a j = C.mul i b) (T : O) (p q : ℤ) (h : p+s=q) (x : C.W T X p) :
    C.post hj T q q (by omega) (C.post ha T p q h x) =
      C.post hb T p q h (C.post hi T p p (by omega) x) := by
  apply Subtype.ext
  change C.mul (C.mul x.val a) j = C.mul (C.mul x.val i) b
  rw [C.assoc,C.assoc,e]

theorem iso_of_post {a : C.Hom X Y} (ha : a ∈ C.W X Y 0)
    (h : ∀ T : O, Function.Bijective (C.post ha T 0 0 (by omega))) :
    ∃ e : C.Iso X Y 0, e.hom = a := by
  obtain ⟨b,hb⟩ := (h Y).surjective ⟨C.one Y,C.one_mem Y⟩
  have e : C.mul b.val a = C.one Y := congrArg Subtype.val hb
  have ab := C.mul_mem' ha b.property (show (0:ℤ)+0=0 by omega)
  have z : (⟨C.mul a b.val,ab⟩ : C.W X X 0) = ⟨C.one X,C.one_mem X⟩ := by
    apply (h X).injective
    apply Subtype.ext
    change C.mul (C.mul a b.val) a = C.mul (C.one X) a
    rw [C.assoc,e,C.mul_one,C.one_mul]
  exact ⟨⟨a,b.val,ha,by rw [show -(0:ℤ)=0 by omega];exact b.property,congrArg Subtype.val z,e⟩,rfl⟩

theorem iso_post (u : C.Iso X Y 0) (T : O) (i : ℤ) :
    Function.Bijective (C.post u.grade T i i (by omega)) := by
  constructor
  · intro a b e
    have z : C.mul a.val u.hom = C.mul b.val u.hom := congrArg Subtype.val e
    apply Subtype.ext
    have w := congrArg (fun x => C.mul x u.inv) z
    simpa only [C.assoc,u.left,C.mul_one] using w
  · intro a
    refine ⟨⟨C.mul a.val u.inv,C.mul_mem' a.property u.cog (by omega)⟩,Subtype.ext ?_⟩
    change C.mul (C.mul a.val u.inv) u.hom = a.val
    rw [C.assoc,u.right,C.mul_one]

theorem cone_iso (fill : C.Fill) {X' Y' Z' : O}
    {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}
    {a' : C.Hom X' Y'} {b' : C.Hom Y' Z'} {c' : C.Hom Z' X'}
    (t : C.Triangle a b c) (t' : C.Triangle a' b' c')
    (i : C.Iso X X' 0) (j : C.Iso Y Y' 0) (e : C.mul a j.hom = C.mul i.hom a') :
    Nonempty (C.Iso Z Z' 0) := by
  obtain ⟨z,hz,eb,ec⟩ := fill t t' i.grade j.grade e
  suffices h : ∀ T : O, Function.Bijective (C.post hz T 0 0 (by omega)) by
    obtain ⟨u,_⟩ := C.iso_of_post hz h
    exact ⟨u⟩
  intro T
  exact five (C.post i.grade T 0 0 (by omega)) (C.post j.grade T 0 0 (by omega))
    (C.post hz T 0 0 (by omega))
    (C.post i.grade T (0+1) (0+1) (by omega)) (C.post j.grade T (0+1) (0+1) (by omega))
    (t.cov₁ T 0) (t.cov₂ T 0) (t.cov₃ T 0) (t'.cov₁ T 0) (t'.cov₂ T 0) (t'.cov₃ T 0)
    (C.square t.ga t'.ga i.grade j.grade e T 0 0 (by omega))
    (C.square t.gb t'.gb j.grade hz eb T 0 0 (by omega))
    (C.square t.gc t'.gc hz i.grade ec T 0 (0+1) rfl)
    (C.square t.ga t'.ga i.grade j.grade e T (0+1) (0+1) (by omega))
    (C.iso_post i T 0).surjective (C.iso_post j T 0)
    (C.iso_post i T (0+1)) (C.iso_post j T (0+1)).injective

end Cat

end HigherReconstruction.Periodic
