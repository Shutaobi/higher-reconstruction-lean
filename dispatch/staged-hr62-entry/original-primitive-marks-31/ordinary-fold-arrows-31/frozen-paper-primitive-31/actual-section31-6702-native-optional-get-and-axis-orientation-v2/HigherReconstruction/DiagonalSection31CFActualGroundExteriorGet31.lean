import HigherReconstruction.HHBarUnfoldBase

/-! Read the same exterior coordinate at the same ordered ground
position when the original Laurent labels of the word change. The
length transport acts on Fin positions, not on the palette. -/
namespace HigherReconstruction.Characteristic.Unfold
variable {S : Type*}

theorem printedCFGroundExteriorGet31 (x y : List (S × ℤ))
    (h : x.map Prod.fst = y.map Prod.fst)
    (hn : x.length = y.length) (i : Fin x.length) :
    (x.get i).1 = (y.get (Fin.cast hn i)).1 := by
  have read (l : List (S × ℤ)) (q : Fin l.length) :
      (l.map Prod.fst)[q.val]? = some (l.get q).1 := by
    rw [List.getElem?_map,List.getElem?_eq_getElem q.isLt,Option.map_some,List.get_eq_getElem]
  have hread := congrArg (fun l : List S => l[i.val]?) h
  change (x.map Prod.fst)[i.val]? = (y.map Prod.fst)[i.val]? at hread
  rw [read x i] at hread
  have hy : (y.map Prod.fst)[i.val]? = some (y.get (Fin.cast hn i)).1 :=
    read y (Fin.cast hn i)
  exact Option.some.inj (hread.trans hy)

#print axioms printedCFGroundExteriorGet31
end HigherReconstruction.Characteristic.Unfold
