import HigherReconstruction.PaperJoins.Sec081D5OriginalCartanTriangularWords

/-!
Recover the **Ambient** structure of the original left tautological action on
a normalized path-frame chart.  We do not start with an Ambient-linear map,
the dual free-row theorem, equality to any chosen free paths, or a comparison
between two different tilting objects.  The 8 displayed columns are a frame
on its determinant open, not a claim about every quiver representation.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
universe u
set_option autoImplicit false
variable {K Γ S W : Type u} [Field K] [Ring Γ] [CommRing S]
  [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
  [IsScalarTower (Cartan K) (Ambient K) Γ] [Algebra (Cartan K) S]
  [AddCommGroup W] [Module S W]

@[reducible] local instance tautChartEndCartan22 : Algebra (Cartan K) (Module.End S W) :=
  Algebra.compHom (Module.End S W) (algebraMap (Cartan K) S)

/-- This ring map is constructed from three reads on the same normalized free
line. On the original fine moduli it is the restriction-to-e₀ structure map. -/
def originalTautChartTarget22
    (f : Γ →ₐ[Cartan K] Module.End S W) (w₀ : W) (read₀ : W →ₗ[S] S) :
    Ambient K →+* S :=
  MvPolynomial.eval₂Hom (algebraMap (Cartan K) S)
    (fun j : Coord => read₀ (f (algebraMap (Ambient K) Γ (MvPolynomial.X j)) w₀))

omit [IsScalarTower (Cartan K) (Ambient K) Γ] in
/-- A central element acts by its free-line scalar on the eight columns of
the *same* local left representation. No support, reducedness or closed-point
test (and no separate scalar on any of the other five vertices) is needed. -/
theorem originalTautChartCentralOnWords22
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (f : Γ →ₐ[Cartan K] Module.End S W) (w₀ : W) (read₀ : W →ₗ[S] S)
    (unit₀ : read₀ w₀ = 1)
    (mark₀ : ∀ w, f (T.E none) w = read₀ w • w₀)
    (word : Fin 8 → Γ) (b : Module.Basis (Fin 8) S W)
    (columns : ∀ r, f (word r) w₀ = b r) (a : Ambient K) :
    f (algebraMap (Ambient K) Γ a) =
      algebraMap S (Module.End S W) (read₀ (f (algebraMap (Ambient K) Γ a) w₀)) := by
  let z : Γ := algebraMap (Ambient K) Γ a
  let r : S := read₀ (f z w₀)
  have comm (p : Γ) : f z * f p = f p * f z := by
    simpa only [map_mul] using congrArg f (Algebra.commutes a p)
  have fixed₀ : f (T.E none) w₀ = w₀ := by
    rw [mark₀, unit₀, one_smul]
  have value : f z w₀ = r • w₀ := by
    calc
      f z w₀ = f z (f (T.E none) w₀) := congrArg (fun y : W => f z y) fixed₀.symm
      _ = f (T.E none) (f z w₀) := DFunLike.congr_fun (comm (T.E none)) w₀
      _ = r • w₀ := mark₀ (f z w₀)
  have scalar (w : W) : algebraMap S (Module.End S W) r w = r • w := by
    calc
      algebraMap S (Module.End S W) r w = (r • (1 : Module.End S W)) w :=
        DFunLike.congr_fun (Algebra.algebraMap_eq_smul_one r) w
      _ = r • w := rfl
  change f z = algebraMap S (Module.End S W) r
  apply b.ext
  intro j
  rw [← columns j]
  calc
    f z (f (word j) w₀) = f (word j) (f z w₀) := DFunLike.congr_fun (comm (word j)) w₀
    _ = f (word j) (r • w₀) := congrArg (fun w : W => f (word j) w) value
    _ = r • (f (word j) w₀) := (f (word j)).map_smul r w₀
    _ = algebraMap S (Module.End S W) r (f (word j) w₀) := (scalar _).symm

/-- All Ambient scalars, using only the three geometric structure reads and
the already Cartan-linear presentation.  The target need not be commutative. -/
theorem originalTautChartScalarSquare22
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (f : Γ →ₐ[Cartan K] Module.End S W) (w₀ : W) (read₀ : W →ₗ[S] S)
    (unit₀ : read₀ w₀ = 1)
    (mark₀ : ∀ w, f (T.E none) w = read₀ w • w₀)
    (word : Fin 8 → Γ) (b : Module.Basis (Fin 8) S W)
    (columns : ∀ r, f (word r) w₀ = b r) :
    f.toRingHom.comp (algebraMap (Ambient K) Γ) =
      (algebraMap S (Module.End S W)).comp (originalTautChartTarget22 f w₀ read₀) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change f (algebraMap (Ambient K) Γ (MvPolynomial.C c)) =
      algebraMap S (Module.End S W) (originalTautChartTarget22 f w₀ read₀ (MvPolynomial.C c))
    rw [originalTautChartTarget22, MvPolynomial.eval₂Hom_C]
    have h : algebraMap (Ambient K) Γ (MvPolynomial.C c) = algebraMap (Cartan K) Γ c :=
      (IsScalarTower.algebraMap_apply (Cartan K) (Ambient K) Γ c).symm
    rw [h]
    exact f.commutes c
  · intro j
    change f (algebraMap (Ambient K) Γ (MvPolynomial.X j)) =
      algebraMap S (Module.End S W) (originalTautChartTarget22 f w₀ read₀ (MvPolynomial.X j))
    rw [originalTautChartTarget22, MvPolynomial.eval₂Hom_X']
    exact originalTautChartCentralOnWords22 T f w₀ read₀ unit₀ mark₀ word b columns _

/-- Actual restriction to one path-frame chart with the scalar action just
computed.  Its underlying ring hom (including all E/X/U/Z) is literally f. -/
def originalTautChartRestriction22
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (f : Γ →ₐ[Cartan K] Module.End S W) (w₀ : W) (read₀ : W →ₗ[S] S)
    (unit₀ : read₀ w₀ = 1)
    (mark₀ : ∀ w, f (T.E none) w = read₀ w • w₀)
    (word : Fin 8 → Γ) (b : Module.Basis (Fin 8) S W)
    (columns : ∀ r, f (word r) w₀ = b r) :
    letI : Algebra (Ambient K) (Module.End S W) :=
      Algebra.compHom (Module.End S W) (originalTautChartTarget22 f w₀ read₀)
    Γ →ₐ[Ambient K] Module.End S W := by
  letI : Algebra (Ambient K) (Module.End S W) :=
    Algebra.compHom (Module.End S W) (originalTautChartTarget22 f w₀ read₀)
  exact
    { f.toRingHom with
      commutes' := fun a => DFunLike.congr_fun
        (originalTautChartScalarSquare22 T f w₀ read₀ unit₀ mark₀ word b columns) a }

#print axioms originalTautChartCentralOnWords22
#print axioms originalTautChartScalarSquare22
#print axioms originalTautChartRestriction22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end