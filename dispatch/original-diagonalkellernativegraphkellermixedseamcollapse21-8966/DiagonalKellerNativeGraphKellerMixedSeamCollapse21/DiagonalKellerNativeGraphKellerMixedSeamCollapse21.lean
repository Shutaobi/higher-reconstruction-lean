import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamAction21

/-! Read the original two signed collapse contributions in the
independent two-sided bar convention. The chosen Hom coefficient
reads the native one with the suspension-past-A-prefix phase.
Neither seam defines its differential by transport from the graph. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

def nativeKellerMixedLeftHomTerm21 {a₀ a₁ : S} {b : T} {V : Type h} [AddCommGroup V] [Module k V]
    {p m : ℤ} (degBefore q : ℤ) (c : (M.hom b (F.obj a₁)).X (p+m) →ₗ[k] V)
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X m) : V :=
  -twist q (c (twist degBefore (nativeKellerMixedLeftAction21 F p m (x ⊗ₜ[k] z))))

def nativeKellerMixedRightHomTerm21 {a : S} {b₁ b₂ : T} {V : Type h} [AddCommGroup V] [Module k V]
    {m p : ℤ} (degBefore q : ℤ) (c : (M.hom b₁ (F.obj a)).X (m+p) →ₗ[k] V)
    (z : (M.hom b₂ (F.obj a)).X m) (y : (M.hom b₁ b₂).X p) : V :=
  -twist q (c (twist degBefore (nativeKellerMixedRightAction21 F m p (z ⊗ₜ[k] y))))

private theorem nativeKellerSeam_twist_neg21 {V : Type h} [AddCommGroup V] (i : ℤ) (x : V) :
    twist i (-x) = -twist i x := by
  unfold twist
  split <;> rfl

private theorem nativeKellerSeam_twist_even21 {V : Type h} [AddCommGroup V] (i j : ℤ) (x : V) :
    twist (2*i+j) x = twist j x := by
  unfold twist
  rw [show (2*i+j)%2=j%2 by omega]

private theorem nativeKellerLeftSeamPhase21 {V : Type h} [AddCommGroup V] (d p q : ℤ) (x : V) :
    twist (d+(p-1)) (-twist (d+(q+1)+(p-1)) x) = twist q (twist d (twist d x)) := by
  rw [nativeKellerSeam_twist_neg21,← DiagonalRight.twist_sum]
  rw [show (d+(p-1))+(d+(q+1)+(p-1))=2*(p-1)+((q+(d+d))+1) by omega]
  rw [nativeKellerSeam_twist_even21,twist_succ,neg_neg]
  simp only [DiagonalRight.twist_sum]

private theorem nativeKellerRightSeamPhase21 {V : Type h} [AddCommGroup V] (d m q : ℤ) (x : V) :
    twist d (-twist (d+(q+1)+(m-1)) x) = -twist q (twist d (twist m (twist d x))) := by
  rw [nativeKellerSeam_twist_neg21,← DiagonalRight.twist_sum]
  rw [show d+(d+(q+1)+(m-1))=q+(d+(m+d)) by omega]
  simp only [DiagonalRight.twist_sum]

theorem literalMixedGraphKellerLeftCollapse21 {a₀ a₁ a₂ : S} {b₀ b : T} {p m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a₁ a₂)
    (x : (L.hom a₀ a₁).X p) (z : (M.hom b (F.obj a₀)).X m) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(m-1+(u.map (right F)).deg))+(q+1)+1=n)
    (c : (M.hom b (F.obj a₁)).X (p+m) →ₗ[k] (M.hom b₀ (F.obj a₂)).X n)
    (read : ∀ z' : (M.hom b (F.obj a₁)).X (p+m),
      c z' = twist v.deg (f (literalMixedGraphWalk21 F v z' u) (n:=n)
        (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega))) :
    twist (v.deg+(p-1))
      (-collapse f (v.map (left F)) ((left F).push a₀ a₁ p x) z (u.map (right F)) h) =
      nativeKellerMixedLeftHomTerm21 F v.deg q c x z := by
  let z' : (M.hom b (F.obj a₁)).X (p+m) := M.m (rfl : p+m=p+m) (F.push a₀ a₁ p x) z
  let Z : (M.hom b₀ (F.obj a₂)).X n := f (literalMixedGraphWalk21 F v z' u) (n:=n)
    (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)
  have hs : collapse f (v.map (left F)) ((left F).push a₀ a₁ p x) z (u.map (right F)) h =
      twist (v.deg+(q+1)+(p-1)) Z :=
    literalMixedGraphWalk_collapseLeft21 F f v x z u h
  have hr : c z' = twist v.deg Z := read z'
  have hK : nativeKellerMixedLeftHomTerm21 F v.deg q c x z =
      -twist q (c (twist v.deg (-z'))) :=
    congrArg (fun t : (M.hom b (F.obj a₁)).X (p+m) => -twist q (c (twist v.deg t)))
      (nativeKellerMixedLeftAction_tmul21 F x z)
  calc
    _ = twist (v.deg+(p-1)) (-twist (v.deg+(q+1)+(p-1)) Z) :=
      congrArg (fun t : (M.hom b₀ (F.obj a₂)).X n => twist (v.deg+(p-1)) (-t)) hs
    _ = twist q (twist v.deg (twist v.deg Z)) := nativeKellerLeftSeamPhase21 _ _ _ _
    _ = _ := by
      rw [hK,twist_map c,map_neg,hr,nativeKellerSeam_twist_neg21,nativeKellerSeam_twist_neg21,neg_neg]

theorem literalMixedGraphKellerRightCollapse21 {a a₁ : S} {b₀ b₁ b₂ : T} {m p q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a a₁)
    (z : (M.hom b₂ (F.obj a)).X m) (y : (M.hom b₁ b₂).X p) (u : Walk M b₀ b₁)
    (h : (v.map (left F)).deg+(m-1+(p-1+(u.map (right F)).deg))+(q+1)+1=n)
    (c : (M.hom b₁ (F.obj a)).X (m+p) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n)
    (read : ∀ z' : (M.hom b₁ (F.obj a)).X (m+p),
      c z' = twist v.deg (f (literalMixedGraphWalk21 F v z' u) (n:=n)
        (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega))) :
    twist v.deg (-collapse f (v.map (left F)) z ((right F).push b₁ b₂ p y) (u.map (right F)) h) =
      nativeKellerMixedRightHomTerm21 F v.deg q c z y := by
  let z' : (M.hom b₁ (F.obj a)).X (m+p) := M.m (rfl : m+p=m+p) z y
  let Z : (M.hom b₀ (F.obj a₁)).X n := f (literalMixedGraphWalk21 F v z' u) (n:=n)
    (by rw [literalMixedGraphWalk_degree21]; rw [deg_map,deg_map] at h; omega)
  have hs : collapse f (v.map (left F)) z ((right F).push b₁ b₂ p y) (u.map (right F)) h =
      twist (v.deg+(q+1)+(m-1)) Z :=
    literalMixedGraphWalk_collapseRight21 F f v z y u h
  have hr : c z' = twist v.deg Z := read z'
  have hK : nativeKellerMixedRightHomTerm21 F v.deg q c z y =
      -twist q (c (twist v.deg (twist m z'))) :=
    congrArg (fun t : (M.hom b₁ (F.obj a)).X (m+p) => -twist q (c (twist v.deg t)))
      (nativeKellerMixedRightAction_tmul21 F z y)
  calc
    _ = twist v.deg (-twist (v.deg+(q+1)+(m-1)) Z) :=
      congrArg (fun t : (M.hom b₀ (F.obj a₁)).X n => twist v.deg (-t)) hs
    _ = -twist q (twist v.deg (twist m (twist v.deg Z))) := nativeKellerRightSeamPhase21 _ _ _ _
    _ = _ := by
      rw [hK]
      simp only [twist_map c,hr]

#print axioms literalMixedGraphKellerLeftCollapse21
#print axioms literalMixedGraphKellerRightCollapse21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
