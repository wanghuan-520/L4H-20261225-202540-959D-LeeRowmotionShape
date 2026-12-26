import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoRow
def d (b : ℕ) : ℕ := b + 1
def k (a b : ℕ) := a / d b
def s (a b : ℕ) := a % d b
def len (a b : ℕ) := if s a b = 0 then a+1 else 2*a+2-s a b
def ones (a b : ℕ) := if s a b = 0 then k a b else 2*k a b+2
def twicePair (a b : ℕ) := 2*a*b-b*(b+1)

theorem pair_collision {a b A B : ℕ} (h : b ≤ a) (h' : B ≤ A)
    (e : a+b = A+B) (p : twicePair a b = twicePair A B) (ne : b ≠ B) :
    3*(b+B) = 2*(a+b)-1 := by
  have hl : b*(b+1) ≤ 2*a*b := by
    by_cases hb : b = 0
    · simp [hb]
    have u : b+1 ≤ 2*a := by omega
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left b u
  have hr : B*(B+1) ≤ 2*A*B := by
    by_cases hb : B = 0
    · simp [hb]
    have u : B+1 ≤ 2*A := by omega
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left B u
  unfold twicePair at p
  have eq : (2*a*b : ℤ)-b*(b+1) = 2*A*B-B*(B+1) := by
    have ec := congrArg (fun x : ℕ => (x : ℤ)) p
    rw [Int.ofNat_sub hl, Int.ofNat_sub hr] at ec
    push_cast at ec
    exact ec
  have ge : (a+b : ℤ) = A+B := by exact_mod_cast e
  have prod : ((b : ℤ)-B)*(2*(a+b)-1-3*(b+B)) = 0 := by nlinarith
  have nz : (b : ℤ)-B ≠ 0 := by omega
  have hprod := (mul_eq_zero.mp prod).resolve_left nz
  omega

theorem inverse {a b A B : ℕ} (h : b ≤ a) (h' : B ≤ A)
    (area : a+b = A+B) (pair : twicePair a b = twicePair A B)
    (l : len a b = len A B) (u : ones a b = ones A B) :
    (a,b) = (A,B) ∨ (a,b) = (2,0) ∧ (A,B) = (1,1) ∨ (a,b) = (1,1) ∧ (A,B) = (2,0) := by
  by_cases hb : b = B
  · exact .inl (Prod.ext (by omega) hb)
  have hp := pair_collision h h' area pair hb
  have div1 := Nat.mod_add_div a (d b)
  have div2 := Nat.mod_add_div A (d B)
  have ran1 : s a b < d b := Nat.mod_lt _ (by simp [d])
  have ran2 : s A B < d B := Nat.mod_lt _ (by simp [d])
  change s a b + d b * k a b = a at div1
  change s A B + d B * k A B = A at div2
  unfold d at ran1 ran2 div1 div2
  unfold len at l
  unfold ones at u
  split at l <;> split at l
  · omega
  · rename_i s0 sP
    have hk : k A B = 0 := by
      by_contra! hn
      have t : B+1 ≤ (B+1) * k A B := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hk,Nat.mul_zero,Nat.add_zero] at div2
    have hAB : A = B := by omega
    have hbB : b+1 = B := by omega
    have hdiv : B ∣ a := by
      rw [s0,Nat.zero_add,hbB] at div1
      exact ⟨k a b,div1.symm⟩
    have hB : B ∣ 1 := by
      obtain ⟨z,hz⟩ := hdiv
      have ha : a = B+1 := by omega
      have hn : B+1 = B*z := ha ▸ hz
      have h' : B ∣ B+1 := ⟨z,hn⟩
      exact (Nat.dvd_add_iff_right (dvd_refl B)).mpr h'
    have eqB := Nat.dvd_one.mp hB
    exact .inr (.inl ⟨Prod.ext (by change a = 2; omega) (by change b = 0; omega),Prod.ext (by change A = 1; omega) eqB⟩)
  · rename_i sP s0
    have hk : k a b = 0 := by
      by_contra! hn
      have t : b+1 ≤ (b+1) * k a b := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hk,Nat.mul_zero,Nat.add_zero] at div1
    have hab : a = b := by omega
    have hBb : B+1 = b := by omega
    have hdiv : b ∣ b+1 := by
      rw [s0,Nat.zero_add,hBb] at div2
      have hA : A = b+1 := by omega
      exact ⟨k A B,hA ▸ div2.symm⟩
    have hb' := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_refl b)).mpr hdiv)
    exact .inr (.inr ⟨Prod.ext (by omega) hb',Prod.ext (by omega) (by omega)⟩)
  · rename_i sP tP
    rw [ite_eq_right sP,ite_eq_right tP] at u
    have eqk : k A B = k a b := by omega
    rw [eqk] at div2
    have one : k a b = 1 := by
      have xx : ((b : ℤ)-B)*((k a b : ℤ)-1) = 0 := by
        have a1 : (s a b : ℤ)+(b+1)*(k a b : ℤ)=a := by exact_mod_cast div1
        have a2 : (s A B : ℤ)+(B+1)*(k a b : ℤ)=A := by exact_mod_cast div2
        have aa : (a : ℤ)+b=A+B := by exact_mod_cast area
        have ll : (2*a+2 : ℤ)-s a b=(2*A+2 : ℤ)-s A B := by omega
        nlinarith
      have nz : (b : ℤ)-B ≠ 0 := by omega
      have h := (mul_eq_zero.mp xx).resolve_left nz
      omega
    rw [one,Nat.mul_one] at div1 div2
    omega

end TwoRow
#print axioms TwoRow.inverse
