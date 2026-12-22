import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2Roster21

/-! A literal sector view of the original twice-expanded TotalD.
The five lists below are its actual ordered lists, not a set of
possibly repeated face records. Reordering only takes place after
reading the coefficients in the one common target grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

inductive NativeKellerMixedBarExteriorD2Sector21 where
  | leftUnary
  | leftProduct
  | inside
  | rightProduct
  | rightUnary

def nativeKellerMixedBarExteriorD2SectorOrder21 : List NativeKellerMixedBarExteriorD2Sector21 :=
  [.leftUnary,.leftProduct,.inside,.rightProduct,.rightUnary]

def nativeKellerMixedBarExteriorD2OutsideOrder21 : List NativeKellerMixedBarExteriorD2Sector21 :=
  [.leftUnary,.leftProduct,.rightProduct,.rightUnary]

def nativeKellerMixedBarExteriorTotalFaces_inSector21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (s : NativeKellerMixedBarExteriorD2Sector21) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  match s with
  | .leftUnary => [nativeKellerMixedBarExteriorTotalLeftD21 F a b n i]
  | .leftProduct => nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
  | .inside => nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i
  | .rightProduct => nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i
  | .rightUnary => [nativeKellerMixedBarExteriorTotalRightD21 F a b n i]

theorem nativeKellerMixedBarExteriorTotalFaces_inSectors21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      nativeKellerMixedBarExteriorD2SectorOrder21.flatMap (nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i) := by
  simp only [nativeKellerMixedBarExteriorTotalFaces21,nativeKellerMixedBarExteriorD2SectorOrder21,
    nativeKellerMixedBarExteriorTotalFaces_inSector21,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.append_assoc]

def nativeKellerMixedBarExteriorTotalD2SectorValue21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (s t : NativeKellerMixedBarExteriorD2Sector21) : NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1) :=
  ((nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i s).map (fun f =>
    ((nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t).map (fun g =>
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum)).sum

def nativeKellerMixedBarExteriorTotalD2OutsideValue21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1) :=
  (nativeKellerMixedBarExteriorD2OutsideOrder21.map (fun s =>
    (nativeKellerMixedBarExteriorD2OutsideOrder21.map
      (nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s)).sum)).sum

private theorem totalD2Sector_flatMapSum21 {A B V : Type*} [AddMonoid V]
    (ls : List A) (f : A → List B) (g : B → V) :
    ((ls.flatMap f).map g).sum=(ls.map (fun s => ((f s).map g).sum)).sum := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    change (((f s++ls.flatMap f).map g).sum)=((f s).map g).sum+(ls.map (fun s => ((f s).map g).sum)).sum
    rw [List.map_append,List.sum_append,ih]

private theorem totalD2Sector_mapAdd21 {B V : Type*} [AddCommMonoid V]
    (ls : List B) (f g : B → V) : (ls.map (fun t => f t+g t)).sum=(ls.map f).sum+(ls.map g).sum := by
  induction ls with
  | nil => simp only [List.map_nil,List.sum_nil,zero_add]
  | cons t ls ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    calc
      _ = f t+(g t+((ls.map f).sum+(ls.map g).sum)) := add_assoc _ _ _
      _ = f t+((ls.map f).sum+(g t+(ls.map g).sum)) :=
        congrArg (fun z => f t+z) (add_left_comm (g t) (ls.map f).sum (ls.map g).sum)
      _ = _ := (add_assoc _ _ _).symm

private theorem totalD2Sector_transpose21 {A B V : Type*} [AddCommMonoid V]
    (xs : List A) (ys : List B) (c : A → B → V) :
    (xs.map (fun x => (ys.map (c x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => c x y)).sum)).sum := by
  induction xs with
  | nil =>
    change 0=(ys.map (fun _ => (0 : V))).sum
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons,zero_add] using ih
  | cons x xs ih =>
    change (ys.map (c x)).sum+(xs.map (fun x => (ys.map (c x)).sum)).sum =
      (ys.map (fun y => c x y+(xs.map (fun x => c x y)).sum)).sum
    exact (congrArg ((ys.map (c x)).sum + ·) ih).trans
      (totalD2Sector_mapAdd21 ys (c x) (fun y => (xs.map (fun x => c x y)).sum)).symm

theorem nativeKellerMixedBarExteriorTotalD2_put_sectors21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      (nativeKellerMixedBarExteriorD2SectorOrder21.map (fun s =>
        (nativeKellerMixedBarExteriorD2SectorOrder21.map
          (nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s)).sum)).sum := by
  let ls := nativeKellerMixedBarExteriorD2SectorOrder21
  let read := fun (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
      (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
  let inner := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (read f)).sum
  let facesAt := nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b n i
  let one := fun (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) t =>
    ((nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target t).map (read f)).sum
  have hInner (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) : inner f=(ls.map (one f)).sum :=
    (congrArg (fun fs => (fs.map (read f)).sum)
      (nativeKellerMixedBarExteriorTotalFaces_inSectors21 F a b (n+1) f.target)).trans
      (totalD2Sector_flatMapSum21 ls (nativeKellerMixedBarExteriorTotalFaces_inSector21 F a b (n+1) f.target) (read f))
  have hOuter : ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map inner).sum =
      (ls.map (fun s => ((facesAt s).map inner).sum)).sum :=
    (congrArg (fun fs => (fs.map inner).sum) (nativeKellerMixedBarExteriorTotalFaces_inSectors21 F a b n i)).trans
      (totalD2Sector_flatMapSum21 ls facesAt inner)
  have hSector (s : NativeKellerMixedBarExteriorD2Sector21) : ((facesAt s).map inner).sum =
      (ls.map (nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x s)).sum :=
    (congrArg (fun f => ((facesAt s).map f).sum) (funext hInner)).trans
      (totalD2Sector_transpose21 (facesAt s) ls one)
  exact (nativeKellerMixedBarExteriorTotalD2_put_roster21 F a b n i x).trans
    (hOuter.trans (congrArg (fun g => (ls.map g).sum) (funext hSector)))

#print axioms nativeKellerMixedBarExteriorTotalFaces_inSectors21
#print axioms nativeKellerMixedBarExteriorTotalD2OutsideValue21
#print axioms nativeKellerMixedBarExteriorTotalD2_put_sectors21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
