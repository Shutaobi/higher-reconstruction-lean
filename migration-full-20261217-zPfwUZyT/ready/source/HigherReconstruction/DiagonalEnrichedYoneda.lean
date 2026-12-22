import HigherReconstruction.DiagonalEnrichedPre
import HigherReconstruction.DiagonalRightPost

/-!
# Evaluation at Y and the actual dg Yoneda comparison

Use the one-object dg category with Hom(Y,Y) as arrows. The right
action is precomposition. For a target M and a closed η:M(Y)→J, take
x∈M(U) to the homogeneous L-linear map g↦η(x·g), g:Y→U. In particular
for M=Hom(−,V) this is left composition followed by η.
-/

namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalCurved FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} (Y : Probe A p)

def alg : Source.{u,u,0} A where
  Obj := Unit
  arrows _ _ := hom Y.obj Y.obj
  unit _ := (source A p).unit Y
  mul := (source A p).mul (X := Y) (Y := Y) (Z := Y)

def restrict (M : ModuleR (source A p)) : ModuleR (alg Y) where
  c _ := M.c Y
  act := M.act (X := Y) (Y := Y)
  unital _ := M.unital Y
  assoc := M.assoc (X := Y) (Y := Y) (Z := Y)
  leibniz := M.leibniz (X := Y) (Y := Y)

def restrictNat {M N : ModuleR (source A p)} (f : Natural M N) :
    Natural (restrict Y M) (restrict Y N) where
  atObj _ := f.atObj Y
  natural := f.natural (X := Y) (Y := Y)

abbrev phi (U : Probe A p) := restrict Y (rep U.obj)

variable (U : Probe A p) (M : ModuleR (source A p))
    {J : ModuleR (alg Y)} (η : Natural (restrict Y M) J)

def evaluate (n : ℤ) : (M.c U).X n →ₗ[A] (maps (phi Y U) J).X n where
  toFun x := ⟨fun X q t e =>
      ((η.atObj X).app t).comp ((M.act (X := Y) (Y := U) n q t e.down).flip x),by
    intro X Z q r s t m a b c e g f
    subst s
    change (η.atObj X).app m (M.act n (q+r) m c ((source A p).mul q r f g) x) =
      J.act t r m e g ((η.atObj Z).app t (M.act n q t b f x))
    rw [← act_assoc M b e c]
    exact η.natural _ _ _ e g _⟩
  map_add' x y := by
    apply graded_ext
    intro X q t e f
    exact (congrArg ((η.atObj X).app t) (map_add (M.act n q t e f) x y)).trans
      (map_add ((η.atObj X).app t) _ _)
  map_smul' c x := by
    apply graded_ext
    intro X q t e f
    exact (congrArg ((η.atObj X).app t) (map_smul (M.act n q t e f) c x)).trans
      (map_smul ((η.atObj X).app t) c _)

theorem evaluate_apply (n : ℤ) (x : (M.c U).X n) (X : (alg Y).Obj)
    {q t : ℤ} (e : n+q=t) (g : (hom Y.obj U.obj).X q) :
    (evaluate Y U M η n x).val X q t ⟨e⟩ g =
      (η.atObj X).app t (M.act (X := Y) (Y := U) n q t e g x) := rfl

def yoneda : Chain (M.c U) (maps (phi Y U) J) where
  app := evaluate Y U M η
  comm n x := by
    apply graded_ext
    intro X q t e g
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    rw [maps_d _ X rfl,evaluate_apply,evaluate_apply,evaluate_apply,(η.atObj X).comm]
    change (η.atObj X).app (n+q+1)
      ((M.c Y).d (n+q) (M.act n q (n+q) rfl g x)) - _ = _
    rw [M.leibniz,map_add,twist_map]
    exact add_sub_cancel_right _ _

#print axioms restrict
#print axioms evaluate_apply
#print axioms yoneda
end
end HigherReconstruction.DiagonalEnriched
