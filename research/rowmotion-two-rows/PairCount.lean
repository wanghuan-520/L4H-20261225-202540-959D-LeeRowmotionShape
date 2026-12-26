import Equiv
import Area
import Inverse

namespace LeeTwoRows
open Finset

theorem flattened_count (D : YoungDiagram) (k : ℕ) :
    ((leeBag D).bind id).count k = ((RowMotion.antiT D).filter fun A => A.card = k).card := by
  classical
  change ((Multiset.map (fun O : Finset (Finset Cell) => O.val.map Finset.card)
    (RowMotion.classes D).val).bind id).count k = _
  rw [← RowMotion.all_orbits D]
  have eq : ∀ S : Finset (Finset (Finset Cell)),
      (S : Set (Finset (Finset Cell))).PairwiseDisjoint id →
        ((S.val.map (fun O : Finset (Finset Cell) => O.val.map Finset.card)).bind id).count k =
        ((S.biUnion id).filter fun A => A.card = k).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert U S hu ih =>
      intro hd
      have hS : (S : Set (Finset (Finset Cell))).PairwiseDisjoint id := by
        intro X hX Y hY hXY
        exact hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hXY
      have hz : Disjoint U (S.biUnion id) := by
        simp only [Finset.disjoint_biUnion_right]
        intro V hV
        exact hd (mem_insert_self _ _) (mem_insert_of_mem hV)
          (ne_of_mem_of_not_mem hV hu).symm
      rw [Finset.insert_val_of_notMem hu,Multiset.map_cons,Multiset.cons_bind,Multiset.count_add,
        ih hS,Finset.biUnion_insert, Finset.filter_union,Finset.card_union_of_disjoint]
      · simp only [id_eq,Multiset.count_map,Finset.card,eq_comm]
        rfl
      · exact hz.mono (filter_subset _ _) (filter_subset _ _)
  exact eq _ (RowMotion.classes_disjoint D)

def pairStates (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((range (a+1)) ×ˢ (range (b+1))).filter fun (x,y) => 0 < y ∧ y < x

theorem pairStates_iff (a b : ℕ) (p : ℕ × ℕ):
    p ∈ pairStates a b ↔ p.1 ≤ a ∧ p.2 ≤ b ∧ 0 < p.2 ∧ p.2 < p.1 := by
  rcases p with ⟨i,j⟩
  simp only [pairStates,mem_filter,mem_product,mem_range]
  omega

theorem pairAntiImage (a b : ℕ) (h : b ≤ a) :
    ((RowMotion.antiT (board a b h)).filter fun A => A.card = 2) =
      (pairStates a b).image (fun p => corners p.1 p.2) := by
  classical
  have hc (x y : ℕ) : (corners x y).card = 2 ↔ 0 < y ∧ y < x := by
    rw [corners_card]
    split <;> split <;> omega
  ext A
  simp only [mem_filter,mem_image,RowMotion.antiT_eq]
  constructor
  · rintro ⟨ha,hs⟩
    obtain ⟨x,y,hx,hy,_,rfl⟩ := recover_corners a b h A ha
    have h' := (hc _ _).mp hs
    exact ⟨(x,y),(pairStates_iff _ _ _).mpr ⟨hx,hy,h'.1,h'.2⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,hm,rfl⟩
    obtain ⟨hx,hy, hp,hlt⟩ := (pairStates_iff _ _ _).mp hm
    exact ⟨corners_anti a b h x y hx hy hlt.le,(hc _ _).mpr ⟨hp,hlt⟩⟩

theorem pairState_card (a b : ℕ) (h : b ≤ a) :
    2*(pairStates a b).card = TwoRow.twicePair a b := by
  induction b with
  | zero => simp [pairStates,TwoRow.twicePair]
  | succ b ih =>
    have q : pairStates a (b+1) =
        pairStates a b ∪ (Ioc (b+1) a).image (fun x => (x,b+1)) := by
      ext p
      rcases p with ⟨x,y⟩
      simp only [pairStates_iff,mem_union,mem_image,mem_Ioc,Prod.mk.injEq]
      constructor
      · rintro ⟨hx,hy,hp,hlt⟩
        by_cases he : y = b+1
        · exact .inr ⟨x,⟨by omega,hx⟩,rfl,he.symm⟩
        · exact .inl ⟨hx,by omega,hp,hlt⟩
      · rintro (⟨hx,hy,hp,hlt⟩ | ⟨i,⟨hi,ha⟩,rfl,rfl⟩)
        · exact ⟨hx,by omega,hp,hlt⟩
        · exact ⟨ha,le_rfl,by omega,hi⟩
    have hd : Disjoint (pairStates a b) ((Ioc (b+1) a).image (fun x => (x,b+1))) := by
      rw [disjoint_left]
      intro p hp hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      have he := (pairStates_iff _ _ _).mp hp
      omega
    rw [q,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
      Nat.card_Ioc, Nat.mul_add, ih (by omega)]
    unfold TwoRow.twicePair
    have h₁ : 2*a*b ≥ b*(b+1) := by
      have hm := Nat.mul_le_mul_right b (show b+1 ≤ 2*a by omega)
      nlinarith only [hm]
    have h₂ : 2*a*(b+1) ≥ (b+1)*(b+2) := by
      have hm := Nat.mul_le_mul_right (b+1) (show b+2 ≤ 2*a by omega)
      nlinarith only [hm]
    have hc (x y : ℕ) (h : y ≤ x) : ((x-y : ℕ) : ℤ) = (x : ℤ)-y :=
      Int.ofNat_sub h
    zify [h₁,h₂,h]
    ring

theorem frozen_pairs (a b : ℕ) (h : b ≤ a) :
    2*((leeBag (board a b h)).bind id).count 2 = TwoRow.twicePair a b := by
  rw [flattened_count,pairAntiImage a b h,card_image_of_injOn]
  · exact pairState_card a b h
  intro p hp q hq he
  have hx := (pairStates_iff a b p).mp hp
  have hy := (pairStates_iff a b q).mp hq
  have ee := corners_injective hx.2.2.2.le hy.2.2.2.le he
  exact Prod.ext ee.1 ee.2

end LeeTwoRows
