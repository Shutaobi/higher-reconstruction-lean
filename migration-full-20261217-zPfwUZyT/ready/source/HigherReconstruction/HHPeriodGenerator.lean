import HigherReconstruction.HHPeriodRecovery

/-!
# §4.2: equivalences transport arbitrary classical generators

An equivalence of perfect categories need not preserve the distinguished
free object. We use its essential surjectivity to choose a preimage, and
prove generation by lifting shifted retracts and comparing cones via TR3.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

theorem conjugate_split {X' Y' : O} {s : ℤ}
    (x : C.Iso X' X 0) (y : C.Iso Y' Y 0)
    {i : C.Hom X Y} {p : C.Hom Y X} (hi : i ∈ C.W X Y s)
    (hp : p ∈ C.W Y X (-s)) (e : C.mul i p = C.one X) :
    ∃ j ∈ C.W X' Y' s, ∃ r ∈ C.W Y' X' (-s), C.mul j r = C.one X' := by
  refine ⟨_,C.mul_mem' (C.mul_mem x.grade hi) y.cog (by omega),
    _, C.mul_mem' y.grade (C.mul_mem hp x.cog) (by omega),?_⟩
  rw [C.assoc,← C.assoc y.inv,y.right,C.one_mul,C.assoc,← C.assoc i,e,C.one_mul,x.left]

theorem Generator.replace {C : Cat.{u} O} (h : C.Generator Y) (u : C.Iso X Y 0) :
    C.Generator X := by
  intro P t hx
  exact h P t (t.split u.symm.grade u.symm.cog u.symm.left hx)

end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

variable {F} {P : O → Prop} {Q : O}

theorem FullyFaithful.split (ff : F.FullyFaithful) (t : C.Thick P) (hy : P Y)
    {s : ℤ} {i : D.Hom (f X) (f Y)} {p : D.Hom (f Y) (f X)}
    (hi : i ∈ D.W (f X) (f Y) s) (hp : p ∈ D.W (f Y) (f X) (-s))
    (e : D.mul i p = D.one (f X)) : P X := by
  obtain ⟨j,hj,ej⟩ := F.full_at (ff X Y s).surjective hi
  obtain ⟨r,hr,er⟩ := F.full_at (ff Y X (-s)).surjective hp
  refine t.split hj hr ?_ hy
  have h : (⟨C.mul j r,C.mul_mem' hj hr (by omega)⟩ : C.W X X 0) =
      ⟨C.one X,C.one_mem X⟩ := by
    apply (ff X X 0).injective
    apply Subtype.ext
    change F.map (C.mul j r) = F.map (C.one X)
    rw [F.mul,ej,er,e,F.one]
  exact congrArg Subtype.val h

def Transport (D : Cat.{u} U) (f : O → U) (P : O → Prop) (Y : U) : Prop :=
  ∃ X, P X ∧ Nonempty (D.Iso (f X) Y 0)

theorem Equivalence.transport_thick (e : F.Equivalence)
    (cones : C.Cones) (fill : D.Fill) (t : C.Thick P) : D.Thick (Transport D f P) := by
  constructor
  · rintro A B s i p hi hp ip ⟨Y,hY,⟨y⟩⟩
    obtain ⟨X,⟨x⟩⟩ := e.2 A
    obtain ⟨j,hj,r,hr,jr⟩ := D.conjugate_split x y hi hp ip
    exact ⟨X,e.1.split t hY hj hr jr,⟨x⟩⟩
  · rintro A B J a b c tri ⟨X,hX,⟨x⟩⟩ ⟨Y,hY,⟨y⟩⟩
    obtain ⟨s,hs,es⟩ := F.full_at (e.1 X Y 0).surjective
      (D.mul_mem' (D.mul_mem x.grade tri.ga) y.cog (by omega))
    obtain ⟨Z,t',r,w⟩ := cones s hs
    exact ⟨Z,t.cone w hX hY,D.cone_iso fill (F.tri w) tri x y (by
      rw [es,D.assoc,y.right,D.mul_one])⟩

theorem Equivalence.generator (e : F.Equivalence) (cones : C.Cones) (fill : D.Fill)
    {B : U} (gen : D.Generator B) (x : D.Iso (f Q) B 0) : C.Generator Q := by
  intro P t h Y
  obtain ⟨X,hX,⟨u⟩⟩ := gen _ (e.transport_thick cones fill t) ⟨Q,h,⟨x⟩⟩ (f Y)
  exact e.1.split t hX u.symm.grade u.symm.cog u.symm.left

end Cat.Functor

end HigherReconstruction.Periodic
