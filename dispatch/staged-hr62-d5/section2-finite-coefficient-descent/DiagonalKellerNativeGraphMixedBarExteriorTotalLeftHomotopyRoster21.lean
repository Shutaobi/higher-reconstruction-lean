import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftExtraVertical21

/-! Expand the genuine graded D H_L + H_L D on one original
direct-sum inclusion. The degree casts send both terms back to n,
and the evaluated face lists are exactly those used by the original
left-extra sector cancellation statements. No contraction or D²
identity is assumed or concluded in this expansion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftHomotopy_evalSum21 {X : Type*} {U : Type*} {V : Type*} {W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ls : List X) (f : X → U →ₗ[k] V) (g : V →ₗ[k] W) (x : U) (term : X → W)
    (h : ∀ q, g (f q x)=term q) :
    g (((ls.map f).sum) x)=(ls.map term).sum := by
  induction ls with
  | nil => simp only [List.map_nil,List.sum_nil,LinearMap.zero_apply,map_zero]
  | cons q ls ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,map_add,h,ih]

theorem nativeKellerMixedBarExteriorTotalLeftHomotopy_put_roster21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
    let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    c₁ (nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
      (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b n q))+
    c₂ (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalD21 F a b n q)) =
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map evalBefore).sum := by
  intro iH s c₁ c₂ q evalAfter evalBefore
  let dH := nativeKellerMixedBarExteriorTotalD21 F a b (n-1)
  let d := nativeKellerMixedBarExteriorTotalD21 F a b n
  let H := nativeKellerMixedBarExteriorTotalLeftExtra21 F a b n
  let H' := nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
  let g := c₂.comp H'
  let readAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b f
  let readBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b f
  have hReadAfter (f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH) :
      c₁ (readAfter f (s x))=evalAfter f :=
    nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b
      (show (n-1)+1=n from by omega) f.target (f.linear (s x))
  have hReadBefore (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :
      g (readBefore f x)=evalBefore f :=
    (congrArg c₂ (nativeKellerMixedBarExteriorTotalLeftExtra_put21 F a b (n+1) f.target (f.linear x))).trans
      (nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b (show (n+1)-1=n from by omega)
        (nativeKellerMixedBarExteriorLeftExtraIndex21 a f.target)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b f.target.inner f.target.leftDegree f.target.rightDegree (f.linear x)))
  have hAfter : c₁ (dH (H q))=((nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH).map evalAfter).sum := by
    calc
      _ = c₁ (dH (nativeKellerMixedBarExteriorTotalPut21 F a b (n-1) iH (s x))) :=
        congrArg (fun z => c₁ (dH z)) (nativeKellerMixedBarExteriorTotalLeftExtra_put21 F a b n i x)
      _ = c₁ (nativeKellerMixedBarExteriorTotalDCell21 F a b (n-1) iH (s x)) :=
        congrArg c₁ (nativeKellerMixedBarExteriorTotalD_put21 F a b (n-1) iH (s x))
      _ = _ := totalLeftHomotopy_evalSum21 (nativeKellerMixedBarExteriorTotalFaces21 F a b (n-1) iH)
        readAfter c₁ (s x) evalAfter hReadAfter
  have hBefore : g (d q)=((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map evalBefore).sum :=
    (congrArg g (nativeKellerMixedBarExteriorTotalD_put21 F a b n i x)).trans
      (totalLeftHomotopy_evalSum21 (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)
        readBefore g x evalBefore hReadBefore)
  exact congrArg₂ (fun z w => z+w) hAfter hBefore

#print axioms nativeKellerMixedBarExteriorTotalLeftHomotopy_put_roster21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
