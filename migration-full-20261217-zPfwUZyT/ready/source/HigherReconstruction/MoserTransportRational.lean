import HigherReconstruction.MoserFormalTransportPoint

/-! Every k-point of the polynomial equations gives a point of the original
finite jet transporter. It is not only an abstract matrix orbit. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix Finset Set MvPolynomial
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Moser.MatrixSystem
open HigherReconstruction.Moser.AffineZariski
open scoped Matrix PowerSeries

variable {k X j c : Type*} [Field k] {n : ℕ}
variable [Fintype j] [DecidableEq j] [Fintype c] [DecidableEq c]

omit [DecidableEq c] in
private theorem repr_toLin {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (b : Module.Basis j k V) (d : Module.Basis c k W) (G : Matrix c j k) (x : V) (a : c) :
    d.repr (G.toLin b d x) a = (G *ᵥ b.repr x) a := by
  simpa using (congrFun (LinearMap.toMatrix_mulVec_repr b d (G.toLin b d) x) a).symm

omit [DecidableEq c] in
private theorem repr_col {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (b : Module.Basis j k V) (d : Module.Basis c k W) (G : Matrix c j k) (p : j) (a : c) :
    d.repr (G.toLin b d (b p)) a = G a p := by
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

theorem rest_eq_of_aug (h : 1 ≤ n) (P Q : JetVec k X n)
    (eq : augWordLin k X n P = augWordLin k X n Q) : rest h P = rest h Q := by
  apply Subtype.ext
  funext i
  have i0 : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  have hn : 0 < n := h
  rw [augWord_eq, augWord_eq, pad, pad, dif_pos hn, dif_pos hn] at eq
  ext u
  cases u with
  | nil => exact eq
  | cons a u =>
    have hu : wt (fun _ : X => 1) (a::u) ≠ 0 := by rw [unitWeight]; simp
    have hp := homogeneous_support (P.property ⟨0,h⟩) hu
    have hq := homogeneous_support (Q.property ⟨0,h⟩) hu
    exact hp.trans hq.symm

theorem actual_transport_of_point (b : Module.Basis j k (JetVec k X n))
    (d : Module.Basis c k (CyclicJet k X n))
    (W V : WordSeries k X) (t : k) (z : Coords j c → k)
    (hz : z ∈ zeroSet (equations (transportDatum b d W V t))) :
    ∃ g : JetAut k X n, g • jetPencil W V n (Param z) = jetPencil W V n t := by
  let R := transportDatum b d W V t
  let G := changeMatrix z
  let H := inverseMatrix z
  let U := cyclicMatrix z
  let F := G.toLin b b
  let E := H.toLin b b
  have e := (equations_iff R z).mp (fun p hp => hz p hp)
  have inv : G * H = 1 := by ext a m; exact e (.inl (a,m))
  have m (p q : j) : F (jProduct (b p) (b q)) = jProduct (F (b p)) (F (b q)) := by
    apply b.repr.injective
    ext a
    rw [repr_toLin b b]
    change _ = b.repr (jProductLin (F (b p)) (F (b q))) a
    rw [repr_bilinear b jProductLin]
    simp only [F, repr_col]
    exact e (.inr (.inl (a,p,q)))
  have eProd (x y : JetVec k X n) : F (jProduct x y) = jProduct (F x) (F y) := by
    let L : JetVec k X n →ₗ[k] JetVec k X n →ₗ[k] JetVec k X n :=
      (LinearMap.llcomp k _ _ _ F).comp jProductLin
    let S : JetVec k X n →ₗ[k] JetVec k X n →ₗ[k] JetVec k X n :=
      ((LinearMap.lcomp k _ F).comp jProductLin).comp F
    have eq : L = S := b.ext (fun p => b.ext (fun q => m p q))
    exact congrArg (fun f : JetVec k X n →ₗ[k] JetVec k X n →ₗ[k] JetVec k X n => f x y) eq
  have one : F (trunc n fUnit) = trunc n fUnit := by
    apply b.repr.injective
    ext a
    rw [repr_toLin b b]
    exact e (.inr (.inr (.inl a)))
  have eAug : (augWordLin k X n).comp F = augWordLin k X n := by
    apply b.ext
    intro q
    have eq := e (.inr (.inr (.inr (.inl q))))
    change (∑ p, augWordLin k X n (b p) * G p q) = augWordLin k X n (b q) at eq
    change augWordLin k X n (F (b q)) = augWordLin k X n (b q)
    rw [← b.sum_repr (F (b q)), map_sum]
    simp only [map_smul, smul_eq_mul, F, repr_col]
    simp only [mul_comm] at eq ⊢
    exact eq
  let A : JetEndo k X n :=
    ⟨F, eProd, fun x y => F.map_add x y, fun a x => F.map_smul a x, one,
      fun h P => rest_eq_of_aug h _ _ (congrArg (fun L : JetVec k X n →ₗ[k] k => L P) eAug)⟩
  have L : Function.LeftInverse E F := fun x => by
    simp [F,E, ← Matrix.toLin_mul_apply b b b, Matrix.mul_eq_one_comm.mp inv]
  have H' : Function.RightInverse E F := fun x => by
    simp [F,E, ← Matrix.toLin_mul_apply b b b, inv]
  let g : JetAut k X n := ⟨A, L.injective, H'.surjective⟩
  have comm : (cyclicProj k X n).comp F = (U.toLin d d).comp (cyclicProj k X n) := by
    apply (LinearMap.toMatrix b d).injective
    rw [LinearMap.toMatrix_comp b b d, LinearMap.toMatrix_comp b d d]
    simp only [F, LinearMap.toMatrix_toLin]
    ext a q
    simpa [lhs, rhs, R, transportDatum, Matrix.map_apply, Algebra.algebraMap_self] using
      e (.inr (.inr (.inr (.inr (.inl (a,q))))))
  have req (x : CyclicJet k X n) : g • x = (U.toLin d d) x := by
    obtain ⟨p,rfl⟩ := cyclicProj_surj x
    rw [JetAut.cyclic_action_proj]
    exact congrArg (fun L : JetVec k X n →ₗ[k] CyclicJet k X n => L p) comm
  refine ⟨g,?_⟩
  rw [req]
  apply d.repr.injective
  ext a
  -- Same coordinate conversion for the quotient basis.
  have h := congrFun (LinearMap.toMatrix_mulVec_repr d d (U.toLin d d)
    (jetPencil W V n (Param z))) a
  rw [LinearMap.toMatrix_toLin] at h
  rw [← h]
  have he := e (.inr (.inr (.inr (.inr (.inr a)))))
  change (U *ᵥ (fun i => d.repr (cyclicCut n W) i +
    Param z * d.repr (cyclicCut n V - cyclicCut n W) i)) a =
      d.repr (jetPencil W V n t) a at he
  rw [← he]
  congr 2
  funext a
  simp only [jetPencil, map_add, map_smul, map_sub, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
  ring

#print axioms actual_transport_of_point
end HigherReconstruction.Moser.InverseLimit
