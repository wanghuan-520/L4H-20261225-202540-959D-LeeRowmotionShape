import Segment
import Inverse

namespace LeeTwoRows
open Finset

def emptyPeriod (a b : ℕ) := TwoRow.len a b

theorem raw_empty_period (a b : ℕ) :
    (rawTick a b)^[emptyPeriod a b] (0,0) = (0,0) := by
  let s := a%(b+1)
  have ha := Nat.mod_le a (b+1)
  have h₀ : (rawTick a b)^[a+1] (0,0) = (s,s) := by simpa [s] using diagonal_return a b 0 (Nat.zero_le a)
  by_cases hs : s = 0
  · simpa [emptyPeriod,TwoRow.len,TwoRow.s,TwoRow.d, ← show s = a%(b+1) from rfl,hs] using h₀
  have hb : (a-s)%(b+1) = 0 := by
    have e := Nat.mod_add_div a (b+1)
    change s + (b+1)*(a/(b+1)) = a at e
    rw [show a-s=(b+1)*(a/(b+1)) by omega,Nat.mul_mod_right]
  have hl : emptyPeriod a b = (a-s+1)+(a+1) := by
    change (if s=0 then a+1 else 2*a+2-s) = _
    rw [ite_eq_right hs]
    omega
  rw [hl,Function.iterate_add_apply,h₀,diagonal_return a b s ha,hb]

def emptyStates (a b : ℕ) : Finset (ℕ × ℕ) :=
  rawSegment a b 0 ∪ if a%(b+1) = 0 then ∅ else rawSegment a b (a%(b+1))

theorem emptyStates_before (a b k : ℕ) (hk : k < emptyPeriod a b) :
    (rawTick a b)^[k] (0,0) ∈ emptyStates a b := by
  let s := a%(b+1)
  have ha : s ≤ a := Nat.mod_le _ _
  by_cases he : k < a+1
  · apply mem_union.mpr
    exact Or.inl (mem_image.mpr ⟨k,mem_range.mpr (by simpa using he), (segment_exact a b 0 k (by simpa using he)).symm⟩)
  have hs : s ≠ 0 := by
    intro hn
    change k < (if s=0 then a+1 else 2*a+2-s) at hk
    rw [ite_eq_left hn] at hk
    exact he hk
  have hl : k-(a+1) < a-s+1 := by
    change k < (if s=0 then a+1 else 2*a+2-s) at hk
    rw [ite_eq_right hs] at hk
    omega
  have h₀ : (rawTick a b)^[a+1] (0,0) = (s,s) := by simpa [s] using diagonal_return a b 0 (Nat.zero_le a)
  apply mem_union.mpr
  right
  rw [ite_eq_right hs,show k=(k-(a+1))+(a+1) by omega,Function.iterate_add_apply,h₀]
  exact mem_image.mpr ⟨_,mem_range.mpr hl,(segment_exact a b s _ hl).symm⟩

theorem emptyStates_reachable (a b : ℕ) (p : ℕ × ℕ) :
    p ∈ emptyStates a b ↔ ∃ k, (rawTick a b)^[k] (0,0) = p := by
  constructor
  · intro hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨i,segment_exact a b 0 i (mem_range.mp hi)⟩
    · by_cases hs : a%(b+1) = 0
      · simp [hs] at h
      rw [ite_eq_right hs] at h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      refine ⟨i+(a+1),?_⟩
      rw [Function.iterate_add_apply,show (rawTick a b)^[a+1] (0,0) = (a%(b+1), a%(b+1))
        by simpa using diagonal_return a b 0 (Nat.zero_le a)]
      exact segment_exact _ _ _ _ (mem_range.mp hi)
  · rintro ⟨k,rfl⟩
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < emptyPeriod a b
      · exact emptyStates_before a b k hk
      have hp : 0 < emptyPeriod a b := by
        have hs := Nat.mod_le a (b+1)
        unfold emptyPeriod TwoRow.len TwoRow.s TwoRow.d
        split <;> omega
      have e : (rawTick a b)^[k] (0,0) = (rawTick a b)^[k-emptyPeriod a b] (0,0) := by
        conv_lhs => rw [show k=(k-emptyPeriod a b)+emptyPeriod a b by omega,
          Function.iterate_add_apply,raw_empty_period]
      rw [e]
      exact ih _ (by omega)

theorem emptyStates_card (a b : ℕ) : (emptyStates a b).card = TwoRow.len a b := by
  let s := a%(b+1)
  have h : s ≤ a := Nat.mod_le a (b+1)
  unfold emptyStates TwoRow.len TwoRow.s TwoRow.d
  by_cases hs : s = 0
  · simp [show a%(b+1)=0 from hs,segment_card]
  · have hd := segment_disjoint a b s (Nat.pos_of_ne_zero hs) (Nat.mod_lt _ (by omega))
    rw [ite_eq_right hs,ite_eq_right hs,card_union_of_disjoint hd,segment_card,segment_card]
    omega

end LeeTwoRows
