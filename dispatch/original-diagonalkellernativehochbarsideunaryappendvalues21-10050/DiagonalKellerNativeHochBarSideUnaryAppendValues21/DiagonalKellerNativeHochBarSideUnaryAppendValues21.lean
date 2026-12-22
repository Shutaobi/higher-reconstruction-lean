import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaceReads21V2

/-! Exact ordered unary reads after appending the literal last B arrow.
Each old read is carried with that same arrow, and the only new value
is its signed unary differential. This uses the original unary read
roster (whose face projection is the original signed differential),
not a set of target shapes. Equal entries keep their multiplicity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights

universe u v w
variable {k : Type u} [Field k] {S : Type w}

def nativeKellerSideUnaryValues21 (N : Table.{u,max u v,w} k S) {b y : S}
    (s : NativeHochShape31 S b y) (t : nativeHochTuple31 N s) (d : ℤ) :
    List (Σ W : NativeHochShape31 S b y, nativeHochTuple31 N W) :=
  (nativeKellerSideUnaryReads21 N s t d).map (fun J => ⟨J.face.target,J.values⟩)

def nativeKellerSideUnaryValuePrepend21 (N : Table.{u,max u v,w} k S) {b y z : S} {p : ℤ}
    (a : (N.hom y z).X p) (Q : Σ W : NativeHochShape31 S b y, nativeHochTuple31 N W) :
    Σ W : NativeHochShape31 S b z, nativeHochTuple31 N W :=
  ⟨NativeHochShape31.cons (z:=z) p Q.1,(a,Q.2)⟩

def nativeKellerSideUnaryValueAppendLast21 (N : Table.{u,max u v,w} k S) {b y x : S} {r : ℤ}
    (e : (N.hom x b).X r) (Q : Σ W : NativeHochShape31 S b y, nativeHochTuple31 N W) :
    Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W :=
  let V := NativeHochShape31.cons (z:=b) r (.nil x)
  ⟨nativeHochShapeAppend31 Q.1 V,nativeHochTupleAppend31 Q.1 V Q.2 (e,PUnit.unit)⟩

theorem nativeKellerSideUnaryValues_cons21 (N : Table.{u,max u v,w} k S) {b y z : S} {p : ℤ}
    (s : NativeHochShape31 S b y) (a : (N.hom y z).X p) (t : nativeHochTuple31 N s) (d : ℤ) :
    nativeKellerSideUnaryValues21 N (.cons (z:=z) p s) (a,t) d =
      (⟨.cons (z:=z) (p+1) s,(-twist d ((N.hom y z).d p a),t)⟩ :
        Σ W : NativeHochShape31 S b z, nativeHochTuple31 N W) ::
      (nativeKellerSideUnaryValues21 N s t (d+(p-1))).map (nativeKellerSideUnaryValuePrepend21 N a) := by
  simp only [nativeKellerSideUnaryValues21,nativeKellerSideUnaryReads_cons21,List.map_cons,List.map_map]
  rfl

def nativeKellerSideUnaryLastValue21 (N : Table.{u,max u v,w} k S)
    {b y x : S} (s : NativeHochShape31 S b y) {r : ℤ}
    (e : (N.hom x b).X r) (t : nativeHochTuple31 N s) (d : ℤ) :
    Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W :=
  nativeKellerSideUnaryValueAppendLast21 N (-twist (d+nativeHochDeg31 s) ((N.hom x b).d r e)) ⟨s,t⟩

theorem nativeKellerSideUnaryValues_appendLast21 (N : Table.{u,max u v,w} k S)
    {b y x : S} (s : NativeHochShape31 S b y) {r : ℤ} (e : (N.hom x b).X r) :
    ∀ (t : nativeHochTuple31 N s) (d : ℤ),
    let V := NativeHochShape31.cons (z:=b) r (.nil x)
    nativeKellerSideUnaryValues21 N (nativeHochShapeAppend31 s V)
        (nativeHochTupleAppend31 s V t (e,PUnit.unit)) d =
      (nativeKellerSideUnaryValues21 N s t d).map (nativeKellerSideUnaryValueAppendLast21 N e) ++
        [nativeKellerSideUnaryLastValue21 N s e t d] := by
  induction s with
  | nil =>
    intro t d
    let put (a : (N.hom x b).X (r+1)) :
        Σ W : NativeHochShape31 S x b, nativeHochTuple31 N W :=
      ⟨.cons (z:=b) (r+1) (.nil x),(a,PUnit.unit)⟩
    change nativeKellerSideUnaryValues21 N (.cons (z:=b) r (.nil x)) (e,PUnit.unit) d =
      [put (-twist (d+0) ((N.hom x b).d r e))]
    rw [nativeKellerSideUnaryValues_cons21]
    change [put (-twist d ((N.hom x b).d r e))]=[put (-twist (d+0) ((N.hom x b).d r e))]
    rw [add_zero]
  | @cons y z p s ih =>
    intro t d
    let a : (N.hom y z).X p := t.1
    let v : nativeHochTuple31 N s := t.2
    let V := NativeHochShape31.cons (z:=b) r (.nil x)
    let U := nativeHochShapeAppend31 s V
    let v' := nativeHochTupleAppend31 s V v (e,PUnit.unit)
    let A₀ : (Σ W : NativeHochShape31 S b y, nativeHochTuple31 N W) →
        (Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) := nativeKellerSideUnaryValueAppendLast21 N e
    let A₁ : (Σ W : NativeHochShape31 S b z, nativeHochTuple31 N W) →
        (Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W) := nativeKellerSideUnaryValueAppendLast21 N e
    let P₀ : (Σ W : NativeHochShape31 S b y, nativeHochTuple31 N W) →
        (Σ W : NativeHochShape31 S b z, nativeHochTuple31 N W) := nativeKellerSideUnaryValuePrepend21 N a
    let P₁ : (Σ W : NativeHochShape31 S x y, nativeHochTuple31 N W) →
        (Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W) := nativeKellerSideUnaryValuePrepend21 N a
    let h₀ : Σ W : NativeHochShape31 S b z, nativeHochTuple31 N W :=
      ⟨.cons (z:=z) (p+1) s,(-twist d ((N.hom y z).d p a),v)⟩
    let h₁ : Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W :=
      ⟨.cons (z:=z) (p+1) U,(-twist d ((N.hom y z).d p a),v')⟩
    have hh : h₁=A₁ h₀ := rfl
    have hmap : P₁ ∘ A₀=A₁ ∘ P₀ := by
      funext Q
      rfl
    let l₀ := nativeKellerSideUnaryLastValue21 N s e v (d+(p-1))
    let l₁ := nativeKellerSideUnaryLastValue21 N (.cons (z:=z) p s) e (a,v) d
    have hl : P₁ l₀=l₁ := by
      let put (i : ℤ) : Σ W : NativeHochShape31 S x z, nativeHochTuple31 N W :=
        P₁ (nativeKellerSideUnaryValueAppendLast21 N (-twist i ((N.hom x b).d r e)) ⟨s,v⟩)
      change put ((d+(p-1))+nativeHochDeg31 s)=put (d+nativeHochDeg31 (.cons (z:=z) p s))
      exact congrArg put (by
        change (d+(p-1))+nativeHochDeg31 s=d+(p-1+nativeHochDeg31 s)
        omega)
    change nativeKellerSideUnaryValues21 N (.cons (z:=z) p U) (a,v') d =
      (nativeKellerSideUnaryValues21 N (.cons (z:=z) p s) (a,v) d).map A₁ ++ [l₁]
    rw [nativeKellerSideUnaryValues_cons21 N U a v' d,nativeKellerSideUnaryValues_cons21 N s a v d]
    change h₁ :: (nativeKellerSideUnaryValues21 N U v' (d+(p-1))).map P₁ =
      ((h₀ :: (nativeKellerSideUnaryValues21 N s v (d+(p-1))).map P₀).map A₁) ++ [l₁]
    have h : nativeKellerSideUnaryValues21 N U v' (d+(p-1)) =
        (nativeKellerSideUnaryValues21 N s v (d+(p-1))).map A₀ ++ [l₀] := ih v (d+(p-1))
    rw [h]
    simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.map_map,hh,hmap,hl]

#print axioms nativeKellerSideUnaryValues21
#print axioms nativeKellerSideUnaryValues_cons21
#print axioms nativeKellerSideUnaryLastValue21
#print axioms nativeKellerSideUnaryValues_appendLast21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
