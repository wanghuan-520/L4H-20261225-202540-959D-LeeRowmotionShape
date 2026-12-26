import Target
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace LeeTwoRows
open Finset

abbrev Cell := ℕ × ℕ

def board (a b : ℕ) (h : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLens [a,b] (by simpa [List.sortedGE_iff_pairwise] using h)

theorem mem_board (a b : ℕ) (h : b ≤ a) (i j : ℕ) :
    (i,j) ∈ board a b h ↔ (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < b) := by
  rw [board,YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi,hj⟩
    have hi' : i < 2 := hi
    interval_cases i <;> simp_all
  · rintro (⟨rfl,hj⟩ | ⟨rfl,hj⟩) <;> exact ⟨by simp,hj⟩

def ideal (x y : ℕ) (p : Cell) : Prop :=
  (p.1 = 0 ∧ p.2 < x) ∨ (p.1 = 1 ∧ p.2 < y)

def corners (x y : ℕ) : Finset Cell :=
  (if y < x then {(0,x-1)} else ∅) ∪ (if y = 0 then ∅ else {(1,y-1)})

theorem mem_corners (x y : ℕ) (p : Cell) :
    p ∈ corners x y ↔ (y < x ∧ p = (0,x-1)) ∨ (0 < y ∧ p = (1,y-1)) := by
  unfold corners
  by_cases h : y < x <;> by_cases k : y = 0 <;>
    simp [h,k,Nat.pos_iff_ne_zero] <;> split <;> simp [*]

theorem corners_down (x y : ℕ) (h : y ≤ x) (p : Cell) :
    (∃ q ∈ corners x y, p ≤ q) ↔ ideal x y p := by
  rcases p with ⟨i,j⟩
  simp only [ideal]
  constructor
  · rintro ⟨q,hq,hp⟩
    rcases (mem_corners x y q).mp hq with ⟨ha,rfl⟩ | ⟨hb,rfl⟩
    · exact Or.inl ⟨by have := hp.1; omega,by have := hp.2; omega⟩
    · have hi : i ≤ 1 := hp.1
      have hj : j ≤ y-1 := hp.2
      by_cases he : i = 0
      · exact Or.inl ⟨he,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
  · rintro (⟨rfl,hj⟩ | ⟨rfl,hj⟩)
    · by_cases ha : y < x
      · exact ⟨_,(mem_corners _ _ _).mpr (Or.inl ⟨ha,rfl⟩),⟨le_rfl,by omega⟩⟩
      · exact ⟨_,(mem_corners _ _ _).mpr (Or.inr ⟨by omega,rfl⟩),⟨by simp,by omega⟩⟩
    · exact ⟨_,(mem_corners _ _ _).mpr (Or.inr ⟨by omega,rfl⟩),⟨le_rfl,by omega⟩⟩

theorem corners_anti (a b : ℕ) (h : b ≤ a) (x y : ℕ) (hx : x ≤ a) (hy : y ≤ b)
    (hyx : y ≤ x) : corners x y ∈ leeAntichains (board a b h) := by
  classical
  simp only [leeAntichains,mem_filter,mem_powerset]
  constructor
  · intro p hp
    have hi := (corners_down x y hyx p).mp ⟨p,hp,le_rfl⟩
    rcases p with ⟨i,j⟩
    rcases hi with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact (mem_board _ _ _ _ _).mpr (.inl ⟨hi,hj.trans_le hx⟩)
    · exact (mem_board _ _ _ _ _).mpr (.inr ⟨hi,hj.trans_le hy⟩)
  · intro p hp q hq hl
    rcases (mem_corners _ _ _).mp hp with ⟨hp,rfl⟩ | ⟨hp,rfl⟩ <;>
      rcases (mem_corners _ _ _).mp hq with ⟨hq,rfl⟩ | ⟨hq,rfl⟩
    · rfl
    · have hh : x - 1 ≤ y - 1 := hl.2
      omega
    · have hh : 1 ≤ 0 := hl.1
      omega
    · rfl

end LeeTwoRows
