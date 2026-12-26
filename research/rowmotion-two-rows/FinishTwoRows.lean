import Singleton
import PairCount
import BagExtract


namespace LeeTwoRows
open Finset

def cornersFrom (p : ℕ × ℕ) : Finset Cell := corners p.1 p.2

theorem emptyOrbit_eq (a b : ℕ) (h : b ≤ a) :
    leeOrbit (board a b h) ∅ = (emptyStates a b).image cornersFrom := by
  classical
  let q : State a b := ⟨(0,0),Nat.zero_le _,Nat.zero_le _,le_rfl⟩
  have hc : corners q.val.1 q.val.2 = ∅ := by simp [q,corners]
  have he (k : ℕ) : (leeNext (board a b h))^[k] ∅ =
      cornersFrom ((rawTick a b)^[k] (0,0)) := by
    rw [← hc,tick_iterate]
    change cornersFrom (((tick a b h)^[k] q).val) = _
    rw [tick_as_raw]
  ext A
  rw [leeOrbit,mem_filter,mem_image]
  constructor
  · rintro ⟨_,k,rfl⟩
    exact ⟨_,(emptyStates_reachable _ _ _).mpr ⟨k,rfl⟩,(he k).symm⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨k,rfl⟩ := (emptyStates_reachable _ _ _).mp hp
    refine ⟨?_,k,he k⟩
    rw [← show ((tick a b h)^[k] q).val = (rawTick a b)^[k] (0,0) from tick_as_raw a b h q k]
    exact (stateEquiv a b h ((tick a b h)^[k] q)).property

theorem emptyStates_corners_inj (a b : ℕ) (h : b ≤ a) :
    Set.InjOn cornersFrom (emptyStates a b : Set (ℕ × ℕ)) := by
  intro p hp q hq he
  obtain ⟨i,rfl⟩ := (emptyStates_reachable _ _ _).mp hp
  obtain ⟨j,rfl⟩ := (emptyStates_reachable _ _ _).mp hq
  let z : State a b := ⟨(0,0),Nat.zero_le _,Nat.zero_le _,le_rfl⟩
  rw [← show ((tick a b h)^[i] z).val = (rawTick a b)^[i] (0,0) from tick_as_raw a b h z i,
      ← show ((tick a b h)^[j] z).val = (rawTick a b)^[j] (0,0) from tick_as_raw a b h z j] at he ⊢
  have eq := corners_injective (((tick a b h)^[i] z).property.2.2)
    (((tick a b h)^[j] z).property.2.2) he
  exact Prod.ext eq.1 eq.2

theorem frozen_empty_length (a b : ℕ) (h : b ≤ a) :
    (leeOrbit (board a b h) ∅).card = TwoRow.len a b := by
  rw [emptyOrbit_eq a b h,card_image_of_injOn (emptyStates_corners_inj a b h),emptyStates_card]

theorem frozen_empty_singletons (a b : ℕ) (h : b ≤ a) :
    #((leeOrbit (board a b h) ∅).filter (fun A => A.card = 1)) = TwoRow.ones a b := by
  rw [emptyOrbit_eq a b h,filter_image,card_image_of_injOn]
  · exact emptyStates_singleton a b
  exact (emptyStates_corners_inj a b h).mono (filter_subset _ _)

end LeeTwoRows

namespace LeeTwoRows

theorem board_area (a b : ℕ) (h : b ≤ a) : (board a b h).cells.card = a + b := by
  change (YoungDiagram.cellsOfRowLens [a,b]).card = a+b
  simp only [YoungDiagram.cellsOfRowLens,Finset.map_empty,Finset.union_empty]
  rw [Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hi hj
    have hz := (Finset.mem_product.mp hi).1
    rcases Finset.mem_map.mp hj with ⟨⟨x,y⟩,_,he⟩
    have hc : x+1 = i := congrArg Prod.fst he
    simp at hz
    omega

theorem two_cells_transpose :
    board 2 0 (by decide) = (board 1 1 (by decide)).transpose := by
  apply YoungDiagram.ext
  decide +kernel

theorem reconstruct (a b A B : ℕ) (h : b ≤ a) (h' : B ≤ A)
    (same : leeBag (board a b h) = leeBag (board A B h')) :
    board a b h = board A B h' ∨ board a b h = (board A B h').transpose := by
  have area := RowMotion.area_invariant _ _ same
  rw [board_area,board_area] at area
  have pair := (frozen_pairs a b h).symm.trans (by rw [same,frozen_pairs A B h'])
  have prof := emptyProfile_eq same
  have hl := congrArg Multiset.card prof
  rw [emptyProfile_card,emptyProfile_card,frozen_empty_length,frozen_empty_length] at hl
  have hu := congrArg (Multiset.count 1) prof
  rw [emptyProfile_singletons,emptyProfile_singletons,frozen_empty_singletons,frozen_empty_singletons] at hu
  rcases TwoRow.inverse h h' area pair hl hu with he | ⟨he,hf⟩ | ⟨he,hf⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Or.inl rfl
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    exact Or.inr two_cells_transpose
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    exact Or.inr (by simpa using (congrArg YoungDiagram.transpose two_cells_transpose).symm)

end LeeTwoRows

namespace LeeTwoRows

theorem board_of_bound (D : YoungDiagram) (hd : D.rowLens.length ≤ 2) :
    ∃ a b, ∃ h : b ≤ a, D = board a b h := by
  let a := D.rowLen 0
  let b := D.rowLen 1
  have h : b ≤ a := D.rowLen_anti 0 1 (by omega)
  refine ⟨a,b,h,?_⟩
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, mem_board]
  constructor
  · intro hm
    have hi : i < D.rowLens.length := by
      rw [YoungDiagram.length_rowLens]
      exact YoungDiagram.mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le _) hm)
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hm
    have h' : i < 2 := hi.trans_le hd
    interval_cases i
    · exact .inl ⟨rfl,hj⟩
    · exact .inr ⟨rfl,hj⟩
  · rintro (⟨rfl,hj⟩ | ⟨rfl,hj⟩)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

theorem reconstruct_at_most_two (D E : YoungDiagram) (hd : D.rowLens.length ≤ 2)
    (he : E.rowLens.length ≤ 2) (same : leeBag D = leeBag E) :
    D = E ∨ D = E.transpose := by
  obtain ⟨a,b,hab,rfl⟩ := board_of_bound D hd
  obtain ⟨c,d,hcd,rfl⟩ := board_of_bound E he
  exact reconstruct a b c d hab hcd same

end LeeTwoRows

#print axioms LeeTwoRows.reconstruct_at_most_two
