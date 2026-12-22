import HigherReconstruction.DiagonalWalkNativeHochTensorDesc31

/-! The ordinary full product of linear maps on composable homogeneous
tensors is the actual native multilinear Walk family. Both maps
retain every coefficient on literal pure tuples, including arity 0. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r n : ℤ} {x y : S}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 157000

abbrev NativeHochTensorCochains31 (L : Table.{u,max u v,w} k S) (r : ℤ) :=
  ∀ (x y : S) (s : NativeHochShape31 S x y),
    nativeHochTensor31 L s →ₗ[k] (L.hom x y).X (nativeHochDeg31 s+r)

def nativeHochTensor_ofTerms31 (f : TermsAt L r) (hf : Multilinear f) :
    NativeHochTensorCochains31 L r :=
  fun _ _ t =>
    nativeHochTensor_desc31 t
      (fun a => f (nativeHochFill31 L t a) (by rw [nativeHochFill_deg31]))
      ((nativeHochTupleLinear_iff31 f).mp hf t rfl)

theorem nativeHochTensor_ofTerms_read31 (f : TermsAt L r) (hf : Multilinear f)
    (t : NativeHochShape31 S x y) (a : nativeHochTuple31 L t) :
    nativeHochTensor_ofTerms31 f hf x y t (nativeHochPureTensor31 t a) =
      f (nativeHochFill31 L t a) (by rw [nativeHochFill_deg31]) :=
  nativeHochTensor_desc_read31 t _ _ a

def nativeHochTerms_ofTensor31 (F : NativeHochTensorCochains31 L r) : TermsAt L r :=
  fun {x y n} (w : Walk L x y) (h : w.deg+r=n) =>
    ((congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h) ▸
      F x y (nativeHochShapeOf31 w) (nativeHochPureTensor31 (nativeHochShapeOf31 w) (nativeHochValues31 w))

theorem nativeHochTerms_ofTensor_fill31 (F : NativeHochTensorCochains31 L r)
    (t : NativeHochShape31 S x y) (a : nativeHochTuple31 L t)
    (e : nativeHochDeg31 t+r=n) :
    nativeHochTerms_ofTensor31 F (nativeHochFill31 L t a)
      (by rw [nativeHochFill_deg31];exact e) =
        e ▸ F x y t (nativeHochPureTensor31 t a) := by
  let Obj := Σ t : NativeHochShape31 S x y, nativeHochTuple31 L t
  let E (p : Obj) (h : nativeHochDeg31 p.1+r=n) : (L.hom x y).X n :=
    h ▸ F x y p.1 (nativeHochPureTensor31 p.1 p.2)
  have he : ∀ {p q : Obj} (e : p=q) (hp : nativeHochDeg31 p.1+r=n)
      (hq : nativeHochDeg31 q.1+r=n), E p hp=E q hq := by
    intro p q e hp hq
    subst q
    rfl
  let p : Obj := ⟨nativeHochShapeOf31 (nativeHochFill31 L t a),
    nativeHochValues31 (nativeHochFill31 L t a)⟩
  have hPQ : p=(⟨t,a⟩ : Obj) := (nativeHochShapeTupleEquiv31 L x y).right_inv ⟨t,a⟩
  exact he hPQ _ e

theorem nativeHochTerms_ofTensor_linear31 (F : NativeHochTensorCochains31 L r) :
    Multilinear (nativeHochTerms_ofTensor31 F) := by
  apply (nativeHochTupleLinear_iff31 _).mpr
  intro x y n t h
  cases h
  have e : (fun a : nativeHochTuple31 L t =>
      nativeHochTerms_ofTensor31 F (nativeHochFill31 L t a) (by rw [nativeHochFill_deg31])) =
      (fun a : nativeHochTuple31 L t => F x y t (nativeHochPureTensor31 t a)) :=
    funext fun a => nativeHochTerms_ofTensor_fill31 F t a rfl
  rw [e]
  exact nativeHochTupleLinear_of_tensor31 t (F x y t)

def nativeHochTensorEquiv31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    {f : TermsAt L r // Multilinear f} ≃ NativeHochTensorCochains31 L r where
  toFun f := nativeHochTensor_ofTerms31 f.val f.property
  invFun F := ⟨nativeHochTerms_ofTensor31 F,nativeHochTerms_ofTensor_linear31 F⟩
  left_inv f := by
    apply Subtype.ext
    funext x y n w h
    let t := nativeHochShapeOf31 w
    let a := nativeHochValues31 w
    have E : nativeHochFill31 L t a=w := nativeHochFill_values31 w
    have e : nativeHochDeg31 t+r=n := (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
    have e' : (nativeHochFill31 L t a).deg+r=n := by rw [nativeHochFill_deg31];exact e
    let F := nativeHochTensor_ofTerms31 f.val f.property
    change nativeHochTerms_ofTensor31 F w h = f.val w h
    calc
      nativeHochTerms_ofTensor31 F w h = nativeHochTerms_ofTensor31 F (nativeHochFill31 L t a) e' :=
        term_congr (nativeHochTerms_ofTensor31 F) (ea:=h) (eb:=e') E.symm
      _ = e ▸ F x y t (nativeHochPureTensor31 t a) := nativeHochTerms_ofTensor_fill31 F t a e
      _ = e ▸ f.val (nativeHochFill31 L t a) (by rw [nativeHochFill_deg31]) :=
        congrArg (fun v => (e ▸ v : (L.hom x y).X n)) (nativeHochTensor_ofTerms_read31 f.val f.property t a)
      _ = f.val (nativeHochFill31 L t a) e' := by cases e;rfl
      _ = f.val w h := term_congr f.val (ea:=e') (eb:=h) E
  right_inv F := by
    funext x y t
    apply nativeHochTensor_ext31 t
    intro a
    exact (nativeHochTensor_ofTerms_read31 (nativeHochTerms_ofTensor31 F)
      (nativeHochTerms_ofTensor_linear31 F) t a).trans (nativeHochTerms_ofTensor_fill31 F t a rfl)

#print axioms nativeHochTensor_ofTerms_read31
#print axioms nativeHochTerms_ofTensor_fill31
#print axioms nativeHochTerms_ofTensor_linear31
#print axioms nativeHochTensorEquiv31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
