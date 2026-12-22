import HigherReconstruction.HHBarGenerators

/-!
# §4: a well-founded construction of maps on the normalized bar

For any family of k-linear operators t_j one can determine a right-linear
map G recursively from G(e_w) = t_|w|(F(e_w) − c G(D e_w)). On each
generator the iteration stabilizes after finitely many steps. There is no
bound on arity, finite-dimensionality or assertion that an arbitrary
inverse limit preserves cohomology.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



namespace Normal

variable (V : RightAct k Q T) (F : NormalTerm M S Q →ₗ[k] T) (c : k) (t : ℤ → T →ₗ[k] T)

noncomputable def seed (G : NormalTerm M S Q →ₗ[k] T) (w : List A) : S →ₗ[k] T :=
  (t (degree M.g w)).comp
    ((F.comp (freeGen M w)) - c • G.comp ((normalD P U).comp (freeGen M w)))

theorem seed_apply (G : NormalTerm M S Q →ₗ[k] T) (s : S) (w : List A) :
    seed P U F c t G w s = t (degree M.g w)
      (F (freeGen M w s) - c • G (normalD P U (freeGen M w s))) := rfl

theorem seed_norm (G : NormalTerm M S Q →ₗ[k] T) (s : S) (w : List A) (hw : M.u ∈ w) :
    seed P U F c t G w s = 0 := by
  rw [seed_apply,freeGen_apply,tensor_deg _ _ _ hw,map_zero,map_zero,map_zero,smul_zero,sub_zero,map_zero]

noncomputable def iter : ℕ → (NormalTerm M S Q →ₗ[k] T)
  | 0 => 0
  | n+1 => extend M V (seed P U F c t (iter n)) (seed_norm P U F c t (iter n))

theorem iter_succ (n : ℕ) (s : S) (w : List A) (q : Q) :
    iter P U V F c t (n+1) (tensor M s w q) = V.act q
      (t (degree M.g w) (F (freeGen M w s) - c •
        iter P U V F c t n (normalD P U (freeGen M w s)))) := by
  rw [iter,extend_tensor,seed_apply]

theorem iter_right (n : ℕ) (s : S) (w : List A) (q : Q) :
    iter P U V F c t n (tensor M s w q) =
      V.act q (iter P U V F c t n (freeGen M w s)) := by
  cases n with
  | zero => simp [iter]
  | succ n => rw [freeGen_apply,iter_succ,iter_succ,V.one]

def depth (M : Model k A R) (w : List A) : ℕ := (-degree M.g w).toNat

theorem depth_eq (M : Model k A R) (w : List A) :
    (depth M w : ℤ) = -degree M.g w := by
  unfold depth
  exact Int.toNat_of_nonneg (neg_nonneg.mpr (tensor_span M w))

theorem depth_strict (M : Model k A R) {w w' : List A} (h : degree M.g w < degree M.g w') :
    depth M w' < depth M w := by
  have e := depth_eq M w
  have e' := depth_eq M w'
  omega

theorem stable (n m : ℕ) (le : n ≤ m) (s : S) (w : List A) (q : Q) (large : depth M w < n) :
    iter P U V F c t n (tensor M s w q) = iter P U V F c t m (tensor M s w q) := by
  induction n generalizing m s w q with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e : iter P U V F c t n (normalD P U (freeGen M w s)) =
          iter P U V F c t m (normalD P U (freeGen M w s)) := by
        apply boundary_ext P U
        intro s' w' q' hw'
        have d := depth_strict M hw'
        exact ih m (by omega) s' w' q' (by omega)
      rw [iter_succ,iter_succ,e]

noncomputable def limitSeed (w : List A) : S →ₗ[k] T :=
  (iter P U V F c t (depth M w + 1)).comp (freeGen M w)

theorem limit_norm (s : S) (w : List A) (hw : M.u ∈ w) : limitSeed P U V F c t w s = 0 := by
  rw [limitSeed,LinearMap.comp_apply,freeGen_apply,tensor_deg _ _ _ hw,map_zero]

noncomputable def recMap : NormalTerm M S Q →ₗ[k] T :=
  extend M V (limitSeed P U V F c t) (limit_norm P U V F c t)

theorem recMap_right (z : NormalTerm M S Q) (q : Q) :
    recMap P U V F c t (normalAct M q z) = V.act q (recMap P U V F c t z) :=
  extend_right V _ _ z q

theorem recMap_stable (s : S) (w : List A) (q : Q) (m : ℕ) (large : depth M w < m) :
    recMap P U V F c t (tensor M s w q) = iter P U V F c t m (tensor M s w q) := by
  rw [recMap,extend_tensor,limitSeed,LinearMap.comp_apply,← iter_right]
  exact stable P U V F c t _ m large s w q (by omega)

theorem recMap_eq (s : S) (w : List A) :
    recMap P U V F c t (freeGen M w s) =
      t (degree M.g w) (F (freeGen M w s) - c •
        recMap P U V F c t (normalD P U (freeGen M w s))) := by
  have e : recMap P U V F c t (normalD P U (freeGen M w s)) =
      iter P U V F c t (depth M w) (normalD P U (freeGen M w s)) := by
    apply boundary_ext P U
    intro s' w' q' hw'
    exact recMap_stable P U V F c t s' w' q' _ (depth_strict M hw')
  rw [e]
  conv_lhs => rw [freeGen_apply, recMap_stable P U V F c t _ _ _ (depth M w+1) (by omega),
    iter_succ,V.one]

#print axioms stable
#print axioms recMap_eq
#print axioms recMap_right
end Normal
end HigherReconstruction.HHBarMap

