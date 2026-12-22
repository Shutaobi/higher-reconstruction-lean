import HigherReconstruction.DiagonalCoinductionModule

/-! # Evaluation is a quasi-isomorphic counit on K-injectives -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable (N : ModuleR A.source)

def counit : Natural (α.res (α.coind N)) N where
  atObj _ := {
    app n := {
      toFun := (α.readOne N).app n
      map_add' := map_add _
      map_smul' c z := by
        change (α.readOne N).app n (φ c • (show (α.cochain N).X n from z)) =
          c • (α.readOne N).app n z
        rw [readOne_eq,readOne_eq,co_smul]
        exact map_smul (z.val () 0 n ⟨add_zero n⟩) c
          (show ((α.res L.reg).c ()).X 0 from L.u) }
    comm := (α.readOne N).comm }
  natural n q t e g z := by
    change (α.readOne N).app t
        (times e (show (α.coRows N).X n from z) (α.orbit L.reg (α.f.app q g))) =
      N.act (X:=()) (Y:=()) n q t e g ((α.readOne N).app n z)
    rw [readOne_eq,readOne_eq,times_at _ _ _ _ _ (add_zero q),orbit_eq]
    have h := z.property (X:=()) (Y:=()) (zero_add q) (add_zero n) e e g L.u
    change z.val () q t ⟨e⟩ (L.m (zero_add q) L.u (α.f.app q g)) = _ at h
    change z.val () q t ⟨e⟩ (L.m (add_zero q) (α.f.app q g) L.u) = _
    rw [(L.unit _).2]
    rw [(L.unit _).1] at h
    exact h

theorem counit_quasi (h : Quasi α.f) (hn : KInjective N) : (α.counit N).QuasiIso :=
  fun _ => ⟨(α.readOne_quasi h N hn).lift,(α.readOne_quasi h N hn).detect⟩

def adjoint (M : ModuleR L.source) :
    Chain (DiagonalTensor.forget φ (maps M (α.coind N))) (maps (α.res M) N) :=
  (post _ (α.counit N)).comp (α.resMaps M (α.coind N))

theorem adjoint_eq {M : ModuleR L.source} (w : (maps M (α.coind N)).X n)
    (e : n+q=t) (x : (M.c ()).X q) :
    ((α.adjoint N M).app n w).val () q t ⟨e⟩ x =
      (w.val () q t ⟨e⟩ x).val () 0 t ⟨add_zero t⟩ L.u := by
  change (times (zero_add n) (closedMap (α.counit N))
    ((α.resMaps M (α.coind N)).app n w)).val () q t ⟨e⟩ x = _
  rw [times_at _ _ _ _ e e]
  exact α.readOne_eq N _

#print axioms counit_quasi
#print axioms adjoint_eq
end Morphism
end
end HigherReconstruction.DiagonalDGA
