import Model

namespace LeeTwoRows
open Finset

def rowReach (A : Finset Cell) (i : ℕ) : ℕ :=
  (A.image fun p => if i ≤ p.1 then p.2+1 else 0).sup id

theorem down_rowReach (A : Finset Cell) (i j : ℕ) :
    (∃ q ∈ A, (i,j) ≤ q) ↔ j < rowReach A i := by
  unfold rowReach
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨q,hq,hij⟩
    exact ⟨_,mem_image_of_mem _ hq,by simpa [hij.1] using Nat.lt_succ_of_le hij.2⟩
  · rintro ⟨k,hk,hj⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    by_cases hi : i ≤ q.1
    · exact ⟨q,hq,⟨hi,by simpa [hi] using hj⟩⟩
    · simp [hi] at hj

theorem recover_corners (a b : ℕ) (h : b ≤ a) (A : Finset Cell)
    (ha : A ∈ leeAntichains (board a b h)) :
    ∃ x y, x ≤ a ∧ y ≤ b ∧ y ≤ x ∧ A = corners x y := by
  classical
  have hs : A ⊆ (board a b h).cells := mem_powerset.mp (mem_filter.mp ha).1
  have hc := (mem_filter.mp ha).2
  let x := rowReach A 0
  let y := rowReach A 1
  have hx : x ≤ a := by
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := (down_rowReach A 0 a).mpr hn
    rcases q with ⟨i,j⟩
    rcases (mem_board _ _ _ _ _).mp (hs hq) with hh | hh <;> have := hq'.2 <;> omega
  have hy : y ≤ b := by
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := (down_rowReach A 1 b).mpr hn
    rcases q with ⟨i,j⟩
    rcases (mem_board _ _ _ _ _).mp (hs hq) with hh | hh <;>
      have := hq'.1 <;> have := hq'.2 <;> omega
  have hyx : y ≤ x := by
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := (down_rowReach A 1 x).mpr hn
    have he := (down_rowReach A 0 x).mp ⟨q,hq,⟨Nat.zero_le _,hq'.2⟩⟩
    exact (lt_irrefl x he)
  have hsame (p : Cell) : (∃ q ∈ A, p ≤ q) ↔ (∃ q ∈ corners x y, p ≤ q) := by
    rw [corners_down x y hyx]
    rcases p with ⟨i,j⟩
    rcases i with _ | i
    · simpa [ideal,x] using down_rowReach A 0 j
    rcases i with _ | i
    · simpa [ideal,y] using down_rowReach A 1 j
    simp only [ideal,show i+2 ≠ 0 by omega, show i+2 ≠ 1 by omega,false_and,or_self,iff_false]
    rintro ⟨q,hq,he⟩
    have hh := (mem_board _ _ _ _ _).mp (hs hq)
    have he' : i+2 ≤ q.1 := he.1
    omega
  refine ⟨x,y,hx,hy,hyx,?_⟩
  have hb := (mem_filter.mp (corners_anti a b h x y hx hy hyx)).2
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,hpq⟩ := (hsame p).mp ⟨p,hp,le_rfl⟩
    obtain ⟨r,hr,hqr⟩ := (hsame q).mpr ⟨q,hq,le_rfl⟩
    have e := hc p hp r hr (hpq.trans hqr)
    exact (le_antisymm hpq (e ▸ hqr)) ▸ hq
  · intro hp
    obtain ⟨q,hq,hpq⟩ := (hsame p).mpr ⟨p,hp,le_rfl⟩
    obtain ⟨r,hr,hqr⟩ := (hsame q).mp ⟨q,hq,le_rfl⟩
    have e := hb p hp r hr (hpq.trans hqr)
    exact (le_antisymm hpq (e ▸ hqr)) ▸ hq

theorem corners_injective {x y x' y' : ℕ} (h : y ≤ x) (h' : y' ≤ x')
    (he : corners x y = corners x' y') : x = x' ∧ y = y' := by
  have H (i j : ℕ) : ideal x y (i,j) ↔ ideal x' y' (i,j) := by
    rw [← corners_down _ _ h,he,corners_down _ _ h']
  have hx (j : ℕ) : j < x ↔ j < x' := by simpa [ideal] using H 0 j
  have hy (j : ℕ) : j < y ↔ j < y' := by simpa [ideal] using H 1 j
  exact ⟨by have := hx x; have := hx x'; omega,by have := hy y; have := hy y'; omega⟩

end LeeTwoRows
