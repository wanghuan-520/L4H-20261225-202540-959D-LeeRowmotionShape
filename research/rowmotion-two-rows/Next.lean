import Model

namespace LeeTwoRows
open Finset

def nextTop (a x : ℕ) : ℕ := if x < a then x+1 else 0
def nextBottom (b x y : ℕ) : ℕ := if y < b ∧ y < x then y+1 else 0

theorem next_candidates (a b : ℕ) (h : b ≤ a) (x y : ℕ) (hx : x ≤ a) (hy : y ≤ b)
    (hyx : y ≤ x) (i j : ℕ) :
    (i,j) ∈ leeNext (board a b h) (corners x y) ↔
      (i = 0 ∧ j = x ∧ x < a) ∨ (i = 1 ∧ j = y ∧ y < b ∧ y < x) := by
  classical
  let out (i j : ℕ) : Prop := (i,j) ∈ (board a b h).cells ∧
    ¬ ∃ z ∈ corners x y, (i,j) ≤ z
  have memout (i j : ℕ) : out i j ↔
      (i = 0 ∧ x ≤ j ∧ j < a) ∨ (i = 1 ∧ y ≤ j ∧ j < b) := by
    unfold out
    simp only [YoungDiagram.mem_cells,mem_board,corners_down _ _ hyx, ideal]
    constructor
    · rintro ⟨⟨rfl,hj⟩ | ⟨rfl,hj⟩,he⟩
      · exact Or.inl ⟨rfl,le_of_not_gt (fun h => he (.inl ⟨rfl,h⟩)),hj⟩
      · exact Or.inr ⟨rfl,le_of_not_gt (fun h => he (.inr ⟨rfl,h⟩)),hj⟩
    · rintro (⟨rfl,hl,hj⟩ | ⟨rfl,hl,hj⟩)
      · simp [hj,not_lt_of_ge hl]
      · simp [hj,not_lt_of_ge hl]
  have main : (i,j) ∈ leeNext (board a b h) (corners x y) ↔
      out i j ∧ ∀ u v, out u v → (u ≤ i ∧ v ≤ j) → (u,v) = (i,j) := by
    simp only [leeNext,mem_filter]
    exact ⟨fun he => ⟨he.1,fun u v => he.2 (u,v)⟩,
      fun he => ⟨he.1,fun ⟨u,v⟩ => he.2 u v⟩⟩
  rw [main]
  constructor
  · rintro ⟨hi,hmin⟩
    rcases (memout i j).mp hi with ⟨rfl,hxj,hja⟩ | ⟨rfl,hyj,hjb⟩
    · have e := congrArg Prod.snd (hmin 0 x ((memout _ _).mpr
        (.inl ⟨rfl,le_rfl,hxj.trans_lt hja⟩)) ⟨le_rfl,hxj⟩)
      exact .inl ⟨rfl,e.symm,hxj.trans_lt hja⟩
    · have e := congrArg Prod.snd (hmin 1 y ((memout _ _).mpr
        (.inr ⟨rfl,le_rfl,hyj.trans_lt hjb⟩)) ⟨le_rfl,hyj⟩)
      have hj : j = y := e.symm
      subst j
      have he : y < x := by
        by_contra he
        have e := congrArg Prod.fst (hmin 0 y ((memout _ _).mpr
          (.inl ⟨rfl,le_of_not_gt he,hjb.trans_le h⟩)) ⟨Nat.zero_le _,le_rfl⟩)
        exact Nat.zero_ne_one e
      exact .inr ⟨rfl,rfl,hjb,he⟩
  · rintro (⟨rfl,rfl,ha⟩ | ⟨rfl,rfl,hb,hxy⟩)
    · refine ⟨(memout _ _).mpr (.inl ⟨rfl,le_rfl,ha⟩),?_⟩
      intro u v huv huv'
      rcases (memout _ _).mp huv with ⟨rfl,hl,_⟩ | ⟨rfl,hl,_⟩
      · exact Prod.ext rfl (hl.antisymm huv'.2).symm
      · omega
    · refine ⟨(memout _ _).mpr (.inr ⟨rfl,le_rfl,hb⟩),?_⟩
      intro u v huv huv'
      rcases (memout _ _).mp huv with ⟨rfl,hl,_⟩ | ⟨rfl,hl,_⟩
      · omega
      · exact Prod.ext rfl (hl.antisymm huv'.2).symm

theorem next_formula (a b : ℕ) (h : b ≤ a) (x y : ℕ) (hx : x ≤ a) (hy : y ≤ b)
    (hyx : y ≤ x) :
    leeNext (board a b h) (corners x y) =
      corners (max (nextTop a x) (nextBottom b x y)) (nextBottom b x y) := by
  ext p
  rcases p with ⟨i,j⟩
  rw [next_candidates a b h x y hx hy hyx,mem_corners]
  by_cases ht : x < a <;> by_cases hb : y < b ∧ y < x
  · rw [nextTop,ite_eq_left ht,nextBottom,ite_eq_left hb,max_eq_left (by omega)]
    simp [ht,hb.1,hb.2]
  · rw [nextTop,ite_eq_left ht,nextBottom,ite_eq_right hb,max_eq_left (Nat.zero_le _)]
    simp [ht,hb]
  · rw [nextTop,ite_eq_right ht,nextBottom,ite_eq_left hb,max_eq_right (Nat.zero_le _)]
    simp [ht,hb.1,hb.2]
  · simp [nextTop,nextBottom,ht,hb]

theorem corners_card (x y : ℕ) :
    (corners x y).card = (if y < x then 1 else 0) + (if 0 < y then 1 else 0) := by
  by_cases hx : y < x <;> by_cases hy : y = 0 <;> simp [corners,hx,hy,Nat.pos_iff_ne_zero] <;> split <;> simp [*]

end LeeTwoRows
