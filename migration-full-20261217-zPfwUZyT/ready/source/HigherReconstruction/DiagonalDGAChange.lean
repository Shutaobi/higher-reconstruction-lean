import HigherReconstruction.DiagonalDGA

/-!
# Restriction of dg modules along a change of scalars and algebras

All degrees, signs and actions are preserved by explicit maps on the
unbounded cochain complexes.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable (M : ModuleR L.source)

def action {X Y : A.source.Obj} (n q t : ℤ) (e : n+q=t) :
    (A.source.arrows X Y).X q →ₗ[k]
      (DiagonalTensor.forget φ (M.c ())).X n →ₗ[k] (DiagonalTensor.forget φ (M.c ())).X t where
  toFun a := {
    toFun x := M.act (X := ()) (Y := ()) n q t e (α.f.app q a) x
    map_add' x y := map_add _ _ _
    map_smul' c x := map_smul (M.act (X := ()) (Y := ()) n q t e (α.f.app q a)) (φ c) (show (M.c ()).X n from x) }
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change M.act (X := ()) (Y := ()) _ _ _ e (α.f.app q (a+b)) x = _
    rw [map_add,map_add,LinearMap.add_apply]
    rfl
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    change M.act (X := ()) (Y := ()) _ _ _ e (α.f.app q (c • a)) x = _
    rw [map_smul]
    change M.act (X := ()) (Y := ()) _ _ _ e (φ c • (show L.c.X q from α.f.app q a)) x = _
    rw [map_smul,LinearMap.smul_apply]
    rfl

def res : ModuleR A.source where
  c _ := DiagonalTensor.forget φ (M.c ())
  act := action α M
  unital _ n x := by
    change M.act (X := ()) (Y := ()) n 0 n (add_zero n) (α.f.app 0 A.u) x = _
    rw [α.one]
    exact M.unital () n x
  assoc n q r x g f := by
    change M.act (X := ()) (Y := ()) (n+q) r _ rfl (α.f.app r f)
      (M.act (X := ()) (Y := ()) n q _ rfl (α.f.app q g) x) =
      M.act (X := ()) (Y := ()) n _ _ (add_assoc n q r).symm (α.f.app (q+r) (A.m rfl g f)) x
    rw [α.mul]
    exact M.assoc (X := ()) (Y := ()) (Z := ()) _ _ _ _ _ _
  leibniz n q x f := by
    change (M.c ()).d (n+q) (M.act (X := ()) (Y := ()) n q _ rfl (α.f.app q f) x) =
      M.act (X := ()) (Y := ()) (n+1) q (n+q+1) (by omega) (α.f.app q f) ((M.c ()).d n x) +
      twist n (M.act (X := ()) (Y := ()) n (q+1) (n+q+1) (by omega) (α.f.app (q+1) (A.c.d q f)) x)
    rw [← α.f.comm]
    exact M.leibniz (X := ()) (Y := ()) _ _ _ _

variable {M} {N : ModuleR L.source}
def resNat (η : Natural M N) : Natural (α.res M) (α.res N) where
  atObj _ := {
    app n := {
      toFun := (η.atObj ()).app n
      map_add' := map_add _
      map_smul' c x := map_smul ((η.atObj ()).app n) (φ c) (show (M.c ()).X n from x) }
    comm := (η.atObj ()).comm }
  natural _ q _ e f x := η.natural (X := ()) (Y := ()) _ _ _ e (α.f.app q f) x

theorem res_quasi {η : Natural M N} (h : η.QuasiIso) : (α.resNat η).QuasiIso :=
  fun _ => ⟨(h ()).lift,(h ()).detect⟩

#print axioms action
#print axioms res
#print axioms resNat
#print axioms res_quasi
end Morphism
end
end HigherReconstruction.DiagonalDGA
