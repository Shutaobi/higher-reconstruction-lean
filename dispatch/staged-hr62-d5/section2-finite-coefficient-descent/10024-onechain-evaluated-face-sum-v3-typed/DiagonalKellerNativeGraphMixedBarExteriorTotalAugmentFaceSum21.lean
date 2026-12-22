import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugmentHigh21V2

/-! The actual positive-arity augmentation test, with the ordered
face evaluation separated from dependent total-cell elaboration.
No cancellation hypothesis is added to the one-letter theorems:
the caller proves the finite signed sum on the original roster. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalAugmentFaceValue21 {n : ℤ}
    {i : NativeKellerMixedBarExteriorIndex21 S T n}
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :
    (M.hom b (F.obj a)).X (n+1) :=
  nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b f x)

theorem nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21 {n : ℤ}
    {i : NativeKellerMixedBarExteriorIndex21 S T n}
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (hf : 0<nativeKellerMixedBarInteriorArity21 f.target.inner) :
    nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) x f=0 :=
  nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b (n+1) f.target hf (f.linear x)

theorem nativeKellerMixedBarExteriorTotalAugmentFaceValue_pair21 {n : ℤ}
    {i : NativeKellerMixedBarExteriorIndex21 S T n}
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (f g : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (h : nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b f x+
       nativeKellerMixedBarExteriorTotalFaceRead21 F a b g x)=0) :
    nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) x f+
      nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) x g=0 :=
  ((map_add (nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1))
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b f x)
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g x)).symm).trans h

private theorem totalAugmentFaceSum_eval21 {A X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (ls : List A) (f : A → X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    g (((ls.map f).sum) x)=(ls.map (fun q => g (f q x))).sum := by
  induction ls with
  | nil => simp only [List.map_nil,List.sum_nil,LinearMap.zero_apply,map_zero]
  | cons q ls ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,map_add,ih]

theorem nativeKellerMixedBarExteriorTotalAugmentD_ofPositiveFaceSum21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (hi : 0<nativeKellerMixedBarInteriorArity21 i.inner)
    (fs : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
    (hFaces : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=fs)
    (hZero : (fs.map (nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) x)).sum=0) :
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n q) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarExteriorTotalAugment21 F a b n q) := by
  intro q
  let aug := nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
  let read := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b f
  let d := (M.hom b (F.obj a)).d n
  let v := nativeKellerMixedBarExteriorTotalAugment21 F a b n q
  have hIn : v=0 := nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b n i hi x
  have hCell : aug (nativeKellerMixedBarExteriorTotalDCell21 F a b n i x)=0 := by
    calc
      _ = aug (((fs.map read).sum) x) := congrArg (fun ls : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) =>
          aug (((ls.map read).sum) x)) hFaces
      _ = (fs.map (nativeKellerMixedBarExteriorTotalAugmentFaceValue21 F a b (n:=n) (i:=i) x)).sum :=
        totalAugmentFaceSum_eval21 fs read aug x
      _ = _ := hZero
  calc
    _ = aug (nativeKellerMixedBarExteriorTotalDCell21 F a b n i x) :=
      congrArg aug (nativeKellerMixedBarExteriorTotalD_put21 F a b n i x)
    _ = 0 := hCell
    _ = d v := ((congrArg d hIn).trans (map_zero d)).symm

#print axioms nativeKellerMixedBarExteriorTotalAugmentFaceValue_arityPos21
#print axioms nativeKellerMixedBarExteriorTotalAugmentFaceValue_pair21
#print axioms nativeKellerMixedBarExteriorTotalAugmentD_ofPositiveFaceSum21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
