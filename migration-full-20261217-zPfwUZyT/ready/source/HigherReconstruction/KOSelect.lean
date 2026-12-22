import HigherReconstruction.KOHull
import HigherReconstruction.KGRoute
import HigherReconstruction.DiagonalBRTVFiniteRoute
import HigherReconstruction.DiagonalBRTVPerfModel

/-! §3.2: select the image of the actual regular object *once*.
The dg endomorphism zigzag and both generation directions in the
target use this very choice. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open HHPrimitive
universe u w
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800
variable {k : Type u} [Field k] {C D : Category.{u,u,w} k}
  {r : Route C D} {x : C.Obj} {y T : D.Obj}

/-- Finite homogeneous coordinates on each of the four blocks.
The large complex of all endomorphisms of a resolution need not be countable. -/
def FourHom (D : Category.{u,u,w} k) (y T : D.Obj) : Prop :=
  ∀ a, a = y ∨ a = T → ∀ b, b = y ∨ b = T →
    ∀ n, FiniteDimensional k (D.dg.Hom a b n)

theorem FourHom.shifted (h : FourHom D y T) {a b X Y : D.Obj} {i j : ℤ}
    (ha : a = y ∨ a = T) (hb : b = y ∨ b = T)
    (hX : D.dg.GrSplit X a i) (hY : D.dg.GrSplit Y b j) (n : ℤ) :
    FiniteDimensional k (D.dg.Hom X Y n) :=
  hX.finite_source (hY.finite_target (h a ha b hb)) n

/-- No equality of a chosen comparison with a strict dg functor is assumed.
The full restriction on endomorphisms has its actual orientations. -/
structure Selected (r : Route C D) (x : C.Obj) (y T : D.Obj) : Prop where
  marked : r.carries x T
  byE : D.dg.Hull y T
  byT : D.dg.Hull T y
  finite : FourHom D y T
  ends : Nonempty (COS.Zigzag (Assemble.dg (C.dg.atLabel x)) (Assemble.dg (D.dg.atLabel T)))

theorem Route.at_image (r : Route C D) (x : C.Obj) (y : D.Obj)
    (hx : ∀ z, C.dg.Hull x z) (hy : ∀ z, D.dg.Hull y z)
    (fx : ∀ n, FiniteDimensional k (C.dg.Hom x x n))
    (fy : ∀ n, FiniteDimensional k (D.dg.Hom y y n))
    (hT : r.carries x T) : Selected r x y T := by
  obtain ⟨z,hz⟩ := r.total.2 y
  have byT : D.dg.Hull T y := r.into_hull hT hz (hx z)
  have ft : ∀ n, FiniteDimensional k (D.dg.Hom T T n) := fun n => (r.fin hT n).mp (fx n)
  refine ⟨hT,hy T,byT,?_,Assemble.pointed r hT⟩
  rintro a (rfl|rfl) b (rfl|rfl)
  · exact fy
  · exact (hy _).finite_target fy
  · exact byT.finite_target ft
  · exact ft

theorem Route.select_regular (r : Route C D) (x : C.Obj) (y : D.Obj)
    (hx : ∀ z, C.dg.Hull x z) (hy : ∀ z, D.dg.Hull y z)
    (fx : ∀ n, FiniteDimensional k (C.dg.Hom x x n))
    (fy : ∀ n, FiniteDimensional k (D.dg.Hom y y n)) :
    ∃ T, Selected r x y T := by
  obtain ⟨T,hT⟩ := r.total.1 x
  exact ⟨T,r.at_image x y hx hy fx fy hT⟩

#print axioms FourHom.shifted
#print axioms Route.at_image
#print axioms Route.select_regular
end HigherReconstruction.PointRecovery.Morita
end
