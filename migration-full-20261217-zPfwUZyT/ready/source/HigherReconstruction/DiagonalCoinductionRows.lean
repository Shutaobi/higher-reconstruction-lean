import HigherReconstruction.DiagonalRegularModule

/-!
# Restricting the regular orbit maps along a dg algebra morphism

The coefficient ring of L and that of A need not coincide.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

def algebraMap : Natural A.reg (α.res L.reg) where
  atObj _ := α.f
  natural _ _ _ e g x := α.mul e x g

def readOne (N : ModuleR A.source) :
    Chain (maps (α.res L.reg) N) (N.c ()) :=
  (Algebra.ev N).comp (before α.algebraMap N)

theorem readOne_eq (N : ModuleR A.source) (z : (maps (α.res L.reg) N).X n) :
    (α.readOne N).app n z = z.val () 0 n ⟨add_zero n⟩ L.u := by
  change z.val () 0 n ⟨add_zero n⟩ (α.f.app 0 A.u) = _
  rw [α.one]

theorem readOne_quasi (h : Quasi α.f) (N : ModuleR A.source) (hn : KInjective N) :
    Quasi (α.readOne N) :=
  (DiagonalTriangle.bij_quasi _ _ (Algebra.ev_bij N)).comp
    (hn _ _ α.algebraMap (fun _ => h))

variable (M : ModuleR L.source)

def orbit (x : (M.c ()).X n) : (maps (α.res L.reg) (α.res M)).X n :=
  (α.resMaps L.reg M).app n (Algebra.element M n x)

theorem orbit_eq (e : n+q=t) (x : (M.c ()).X n) (g : L.c.X q) :
    (α.orbit M x).val () q t ⟨e⟩ g = M.act (X:=()) (Y:=()) n q t e g x :=
  rfl

theorem orbit_d (x : (M.c ()).X n) :
    (maps (α.res L.reg) (α.res M)).d n (α.orbit M x) =
      α.orbit M ((M.c ()).d n x) := by
  unfold orbit
  rw [(α.resMaps L.reg M).comm]
  exact congrArg ((α.resMaps L.reg M).app (n+1)) (Algebra.element_d M x)

theorem orbit_add (x y : (M.c ()).X n) : α.orbit M (x+y) = α.orbit M x + α.orbit M y := by
  apply graded_ext
  intro X q t e g
  exact map_add (M.act (X:=()) (Y:=()) n q t e g) x y

theorem orbit_one : α.orbit L.reg (n:=0) L.u = DiagonalEnriched.one (α.res L.reg) := by
  apply graded_ext
  intro X q t e g
  obtain ⟨rfl⟩ : q=t := by omega
  exact (L.unit g).1

theorem orbit_times (e : n+q=t) (x : (M.c ()).X n) (g : L.c.X q) :
    α.orbit M (M.act (X:=()) (Y:=()) n q t e g x) =
      times e (α.orbit M x) (α.orbit L.reg g) := by
  apply graded_ext
  intro X r s h a
  rw [times_at e _ _ X h rfl]
  exact act_assoc (X:=()) (Y:=()) (Z:=()) M e h (show n+(q+r)=s by omega) x g a

#print axioms readOne_quasi
#print axioms orbit_d
#print axioms orbit_times
end Morphism
end
end HigherReconstruction.DiagonalDGA
