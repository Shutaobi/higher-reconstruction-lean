import HigherReconstruction.DiagonalSelectedTwRightYoneda
import HigherReconstruction.DiagonalOrthogonalMany
import HigherReconstruction.DiagonalBRTVSummand
/-! The homotopy category of right modules has countable powers,
without any derived replacement or a boundedness assumption. We
assemble representatives and the individual boundary witnesses. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600

open scoped Classical

namespace Add
theorem left (e : p+q=n) (f g : (all Q).Hom Y Z p) (b : (all Q).Hom X Y q) :
    (all Q).comp e (f-g) b = (all Q).comp e f b - (all Q).comp e g b := by
  obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective f
  obtain ⟨g,rfl⟩ := (exacts _ _).mkQ_surjective g
  obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
  rw [← map_sub,Table.comp_cls,Table.comp_cls,Table.comp_cls,← map_sub]
  exact congrArg (cls ((all Q).hom X Z) n) (Subtype.ext (sub_times e f.val g.val b.val))

theorem right (e : p+q=n) (f : (all Q).Hom Y Z p) (b c : (all Q).Hom X Y q) :
    (all Q).comp e f (b-c) = (all Q).comp e f b - (all Q).comp e f c := by
  obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective f
  obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
  obtain ⟨c,rfl⟩ := (exacts _ _).mkQ_surjective c
  rw [← map_sub,Table.comp_cls,Table.comp_cls,Table.comp_cls,← map_sub]
  exact congrArg (cls ((all Q).hom X Z) n) (Subtype.ext (times_sub e f.val b.val c.val))

theorem left_zero (e : p+q=n) (b : (all Q).Hom X Y q) :
    (all Q).comp e (0 : (all Q).Hom Y Z p) b = 0 := by
  have r := left e (0 : (all Q).Hom Y Z p) 0 b
  rwa [sub_self,sub_self] at r

theorem right_zero (e : p+q=n) (f : (all Q).Hom Y Z p) :
    (all Q).comp e f (0 : (all Q).Hom X Y q) = 0 := by
  have r := right e f (0 : (all Q).Hom X Y q) 0
  rwa [sub_self,sub_self] at r

theorem null {D : Cochain.{0,0} k} (x : cycles D (p+1)) :
    cls D (p+1) x = 0 ↔ ∃ a, D.d p a = x.val := by
  rw [← map_zero (cls D (p+1)),cls_eq]
  change x.val - 0 ∈ boundaries D (p+1) ↔ _
  rw [sub_zero]
  exact boundary_at (n:=p) _
end Add

namespace Power
abbrev seq (X : ModuleR Q) := many (fun _ : ℕ => X)
abbrev projection (X : ModuleR Q) (i : ℕ) := projectionMap (fun _ : ℕ => X) i
def π (X : ModuleR Q) (i : ℕ) : (all Q).Hom (seq X) X 0 :=
  cls ((all Q).hom (seq X) X) 0 ⟨closedMap (projection X i),closed_d _⟩

def join (a : ℕ → (maps Y X).X n) : (maps Y (seq X)).X n :=
  ⟨fun i q t h => LinearMap.pi (fun j => (a j).val i q t h),by
    intro i l q r s t m u b c e g x
    funext j
    exact (a j).property u b c e g x⟩

theorem join_d (a : ℕ → (maps Y X).X n) :
    (maps Y (seq X)).d n (join a) = join (fun j => (maps Y X).d n (a j)) := by
  apply graded_ext
  intro i q t h x
  obtain ⟨rfl⟩ : n+q+1=t := by omega
  rw [maps_d _ i rfl]
  funext j
  change _ = ((maps Y X).d n (a j)).val i q (n+q+1) ⟨h⟩ x
  rw [maps_d _ i rfl]
  unfold twist
  split <;> rfl

def component (z : (maps Y (seq X)).X n) (j : ℕ) :=
  times (zero_add n) (closedMap (projection X j)) z

theorem component_at (z : (maps Y (seq X)).X n) (j : ℕ) (i : Q.Obj)
    {q t : ℤ} (h : n+q=t) (x : (Y.c i).X q) :
    (component z j).val i q t ⟨h⟩ x = (z.val i q t ⟨h⟩ x) j := by
  rw [component,times_at _ _ _ _ _ h]
  rfl

theorem component_join (a : ℕ → (maps Y X).X n) (j : ℕ) : component (join a) j = a j := by
  apply graded_ext
  intro i q t h x
  rw [component_at]
  rfl

theorem join_component (z : (maps Y (seq X)).X n) : join (component z) = z := by
  apply graded_ext
  intro i q t h x
  funext j
  exact component_at z j i h x

local infixr:78 " ⊚ " => Table.comp (all Q) (zero_add 0)

theorem lift (a : ℕ → (all Q).Hom Y X 0) :
    ∃ z : (all Q).Hom Y (seq X) 0, ∀ j, π X j ⊚ z = a j := by
  let f := fun j => pick (maps Y X) 0 (a j)
  let g := fun j => (f j).val
  have h : (maps Y (seq X)).d 0 (join g) = 0 := by
    rw [join_d]
    apply graded_ext
    intro i q t e x
    funext j
    change ((maps Y X).d 0 (g j)).val i q t ⟨e⟩ x = 0
    rw [show (maps Y X).d 0 (g j) = 0 from (f j).property]
    rfl
  refine ⟨cls ((all Q).hom Y (seq X)) 0 ⟨join g,h⟩,?_⟩
  intro j
  rw [π,Table.comp_cls]
  exact (congrArg (cls (maps Y X) 0) (Subtype.ext (component_join g j) :
      (all Q).zcomp (zero_add 0) ⟨closedMap (projection X j),closed_d _⟩ ⟨join g,h⟩ =
        f j)).trans (cls_pick (a j))

theorem detect (z : (all Q).Hom Y (seq X) 0)
    (h : ∀ j, π X j ⊚ z = 0) : z = 0 := by
  obtain ⟨w,rfl⟩ := (exacts _ _).mkQ_surjective z
  have q (j : ℕ) : ∃ b, (maps Y X).d (-1) b = component w.val j := by
    have hj := h j
    rw [π,Table.comp_cls] at hj
    exact (Add.null (p:= -1) _).mp hj
  choose b hb using q
  apply (Add.null (p:= -1) w).mpr
  refine ⟨join b,?_⟩
  change (maps Y (seq X)).d (-1) (join b) = w.val
  rw [join_d,show (fun j => (maps Y X).d (-1) (b j)) = component w.val from funext hb]
  exact join_component _

theorem unique {z w : (all Q).Hom Y (seq X) 0}
    (h : ∀ j, π X j ⊚ z = π X j ⊚ w) : z = w := by
  apply sub_eq_zero.mp
  apply detect
  intro i
  rw [Add.right,h,sub_self]

#print axioms join_d
#print axioms component_join
#print axioms join_component
#print axioms lift
#print axioms detect
#print axioms unique
end Power
#print axioms Add.left
#print axioms Add.right
#print axioms Add.null
end HigherReconstruction.PointRecovery.Morita.DGRight
end
