import HigherReconstruction.HHPeriodMorphism

/-!
# Closure of the essential image after splitting idempotents

A shifted summand is first written as a degree-zero retract using an
actual shift of its source. Its projector is lifted by full faithfulness,
then split in the source. The triangle argument uses the cone comparison
proved from TR3, not a hypothesis that the image is thick.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

def Complete : Prop := ∀ {Z : O} (p : C.Hom Z Z),
  p ∈ C.W Z Z 0 → C.mul p p = p → ∃ (A : O) (j : C.Hom A Z) (t : C.Hom Z A),
    j ∈ C.W A Z 0 ∧ t ∈ C.W Z A 0 ∧ C.mul j t = C.one A ∧ C.mul t j = p

theorem splitting {a : C.Hom X Z} {b : C.Hom Z X} {x : C.Hom Y Z} {y : C.Hom Z Y}
    (h : C.mul a b = C.one X) (e : C.mul y x = C.mul b a) :
    C.mul (C.mul a y) (C.mul x b) = C.one X := by
  rw [C.assoc,← C.assoc y,e,C.assoc b,h,C.mul_one,h]

end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

def InImage (D : Cat.{u} U) (f : O → U) (Y : U) : Prop := ∃ X, Nonempty (D.Iso (f X) Y 0)

theorem image (X : O) : InImage D f (f X) :=
  ⟨X,⟨Iso.refl D _⟩⟩

namespace FullyFaithful
variable {F} (h : F.FullyFaithful)
include h

theorem summand (complete : C.Complete) {T : U} {A : O}
    {i : D.Hom T (f A)} {p : D.Hom (f A) T}
    (hi : i ∈ D.W T (f A) 0) (hp : p ∈ D.W (f A) T 0)
    (e : D.mul i p = D.one T) : InImage D f T := by
  obtain ⟨z,hz,ez⟩ := F.full_at (h A A 0).surjective (D.mul_mem' hp hi (by omega))
  have zz : C.mul z z = z := by
    have y : (⟨C.mul z z,C.mul_mem' hz hz (by omega)⟩ : C.W A A 0) = ⟨z,hz⟩ := by
      apply (h A A 0).injective
      apply Subtype.ext
      change F.map (C.mul z z) = F.map z
      rw [F.mul,ez,D.assoc,← D.assoc i,e,D.one_mul]
    exact congrArg Subtype.val y
  obtain ⟨B,j,t,hj,ht,jt,tj⟩ := complete z hz zz
  have w : D.mul (F.map j) (F.map t) = D.one (f B) := by rw [← F.mul,jt,F.one]
  have k : D.mul p i = D.mul (F.map t) (F.map j) := by rw [← F.mul,tj,ez]
  exact ⟨B,⟨⟨D.mul (F.map j) p,D.mul i (F.map t),D.mul_mem' (F.grade hj) hp (by omega),
    D.mul_mem' hi (F.grade ht) (by omega),D.splitting w k,D.splitting e k.symm⟩⟩⟩

theorem thick (complete : C.Complete) (sh : C.Shifts) (cones : C.Cones)
    (fill : D.Fill) : D.Thick (InImage D f) := by
  constructor
  · rintro A B s i p hi hp split ⟨Z,⟨z⟩⟩
    obtain ⟨T,⟨w⟩⟩ := sh Z s
    let u : D.Iso (f T) B s := (F.iso w).comp z (by omega)
    exact h.summand complete (D.mul_mem' hi u.cog (by omega))
      (D.mul_mem' u.grade hp (by omega)) (by
        rw [D.assoc,← D.assoc u.inv,u.right,D.one_mul,split])
  · rintro A B J a b c tri ⟨X,⟨x⟩⟩ ⟨Y,⟨y⟩⟩
    obtain ⟨s,hs,es⟩ := F.full_at (h X Y 0).surjective
      (D.mul_mem' (D.mul_mem x.grade tri.ga) y.cog (by omega))
    obtain ⟨Z,t,r,w⟩ := cones s hs
    exact ⟨Z,D.cone_iso fill (F.tri w) tri x y (by
      rw [es,D.assoc,y.right,D.mul_one])⟩

theorem essentially_surjective (complete : C.Complete) (sh : C.Shifts) (cones : C.Cones)
    (fill : D.Fill) (dense : Dense D f) : ∀ Y, InImage D f Y :=
  dense _ (h.thick complete sh cones fill) (fun X => image X)

end FullyFaithful
end Cat.Functor

end HigherReconstruction.Periodic
