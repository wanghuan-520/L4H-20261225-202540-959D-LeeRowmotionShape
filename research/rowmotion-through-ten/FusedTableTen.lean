import Histogram
import FusedFast

namespace AllDiagrams
open RowMotion

def challenging : List (List ℕ) := [[2, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2], [2, 2, 2, 2, 1, 1], [3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1], [3, 2], [3, 2, 2, 1, 1, 1], [3, 3, 2, 1, 1], [4, 1], [4, 4], [5, 3], [5, 3, 2], [6, 2], [6, 3], [6, 3, 1], [6, 4], [7, 1], [7, 1, 1], [8, 1, 1]]

def htable (n : ℕ) :=
  (boundedRows n n).map fun w => (w, insSort ((fastAntiRows w).val.map Finset.card))

theorem fast_histogram (D : YoungDiagram) :
    insSort ((fastAntiRows D.rowLens).val.map Finset.card) = histogram D.rowLens := by
  rw [fastAntiRows_eq,fastAnti_eq]
  simp [histogram,byRows_eq]

def finishHist (ps : List (List ℕ × List ℕ)) : Bool :=
  ps.all fun a => ps.all fun b =>
    decide (a.2 ≠ b.2) ||
    decide ((byRows a.1).cells = (byRows b.1).cells) ||
    decide ((byRows a.1).cells = (byRows b.1).transpose.cells) ||
    (challenging.contains a.1 && challenging.contains b.1)

def challengePair (a b : List ℕ × List (List ℕ)) : Bool :=
  decide (a.2 ≠ b.2) ||
  decide ((byRows a.1).cells = (byRows b.1).cells) ||
  decide ((byRows a.1).cells = (byRows b.1).transpose.cells)

def challengeTable : List (List ℕ × List (List ℕ)) :=
  challenging.map fun w => (w,fusedScore w)

def challengeCheck (cs : List (List ℕ × List (List ℕ))) : Bool :=
  cs.all fun a => cs.all fun b => challengePair a b

def finishChallenges : Bool := challengeCheck challengeTable

theorem finishLogic (n : ℕ) (hf : finishHist (htable n) = true)
    (hc : finishChallenges = true) {D E : YoungDiagram}
    (hd : D.card ≤ n) (he : E.card ≤ n) (hb : leeBag D = leeBag E) :
    D = E ∨ D = E.transpose := by
  have hmD : (D.rowLens,histogram D.rowLens) ∈ htable n := by
    rw [← fast_histogram]
    exact List.mem_map.mpr ⟨D.rowLens,rowLens_mem D hd,rfl⟩
  have hmE : (E.rowLens,histogram E.rowLens) ∈ htable n := by
    rw [← fast_histogram]
    exact List.mem_map.mpr ⟨E.rowLens,rowLens_mem E he,rfl⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hf _ hmD) _ hmE
  simp only [byRows_eq, histogram_congr D E hb, ne_self_iff_false, decide_false,
    Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hh
  rcases hh with (eq|eq) | ⟨hD,hE⟩
  · exact .inl (YoungDiagram.ext eq)
  · exact .inr (YoungDiagram.ext eq)
  · have hcD : (D.rowLens, fusedScore D.rowLens) ∈
        challenging.map (fun w => (w, fusedScore w)) := List.mem_map.mpr ⟨_,hD,rfl⟩
    have hcE : (E.rowLens, fusedScore E.rowLens) ∈
        challenging.map (fun w => (w, fusedScore w)) := List.mem_map.mpr ⟨_,hE,rfl⟩
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hc _ hcD) _ hcE
    have eq : fusedScore D.rowLens = fusedScore E.rowLens := by
      rw [fusedScore_eq _ D.rowLens_sorted D.pos_of_mem_rowLens,
        fusedScore_eq _ E.rowLens_sorted E.pos_of_mem_rowLens]
      simp only [score,byRows_eq]
      exact same_signature D E hb
    simp only [challengePair, byRows_eq, eq, ne_self_iff_false, decide_false, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at hs
    exact hs.imp YoungDiagram.ext YoungDiagram.ext

private theorem h0 : insSort ((fastAntiRows []).val.map Finset.card) = [0] := by decide +kernel
private theorem h1 : insSort ((fastAntiRows [1]).val.map Finset.card) = [0, 1] := by decide +kernel
private theorem h2 : insSort ((fastAntiRows [1, 1]).val.map Finset.card) = [0, 1, 1] := by decide +kernel
private theorem h3 : insSort ((fastAntiRows [1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1] := by decide +kernel
private theorem h4 : insSort ((fastAntiRows [1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1] := by decide +kernel
private theorem h5 : insSort ((fastAntiRows [1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h6 : insSort ((fastAntiRows [1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h7 : insSort ((fastAntiRows [1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h8 : insSort ((fastAntiRows [1, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h9 : insSort ((fastAntiRows [1, 1, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h10 : insSort ((fastAntiRows [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h11 : insSort ((fastAntiRows [2]).val.map Finset.card) = [0, 1, 1] := by decide +kernel
private theorem h12 : insSort ((fastAntiRows [2, 1]).val.map Finset.card) = [0, 1, 1, 1, 2] := by decide +kernel
private theorem h13 : insSort ((fastAntiRows [2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 2, 2] := by decide +kernel
private theorem h14 : insSort ((fastAntiRows [2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h15 : insSort ((fastAntiRows [2, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2] := by decide +kernel
private theorem h16 : insSort ((fastAntiRows [2, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h17 : insSort ((fastAntiRows [2, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h18 : insSort ((fastAntiRows [2, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h19 : insSort ((fastAntiRows [2, 1, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h20 : insSort ((fastAntiRows [2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 2] := by decide +kernel
private theorem h21 : insSort ((fastAntiRows [2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h22 : insSort ((fastAntiRows [2, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h23 : insSort ((fastAntiRows [2, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h24 : insSort ((fastAntiRows [2, 2, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h25 : insSort ((fastAntiRows [2, 2, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h26 : insSort ((fastAntiRows [2, 2, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h27 : insSort ((fastAntiRows [2, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h28 : insSort ((fastAntiRows [2, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h29 : insSort ((fastAntiRows [2, 2, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h30 : insSort ((fastAntiRows [2, 2, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h31 : insSort ((fastAntiRows [2, 2, 2, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h32 : insSort ((fastAntiRows [2, 2, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h33 : insSort ((fastAntiRows [2, 2, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h34 : insSort ((fastAntiRows [2, 2, 2, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h35 : insSort ((fastAntiRows [2, 2, 2, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h36 : insSort ((fastAntiRows [3]).val.map Finset.card) = [0, 1, 1, 1] := by decide +kernel
private theorem h37 : insSort ((fastAntiRows [3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 2, 2] := by decide +kernel
private theorem h38 : insSort ((fastAntiRows [3, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 2, 2, 2, 2] := by decide +kernel
private theorem h39 : insSort ((fastAntiRows [3, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h40 : insSort ((fastAntiRows [3, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h41 : insSort ((fastAntiRows [3, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h42 : insSort ((fastAntiRows [3, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h43 : insSort ((fastAntiRows [3, 1, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h44 : insSort ((fastAntiRows [3, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h45 : insSort ((fastAntiRows [3, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem h46 : insSort ((fastAntiRows [3, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] := by decide +kernel
private theorem h47 : insSort ((fastAntiRows [3, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h48 : insSort ((fastAntiRows [3, 2, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h49 : insSort ((fastAntiRows [3, 2, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h50 : insSort ((fastAntiRows [3, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem h51 : insSort ((fastAntiRows [3, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h52 : insSort ((fastAntiRows [3, 2, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h53 : insSort ((fastAntiRows [3, 2, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h54 : insSort ((fastAntiRows [3, 2, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h55 : insSort ((fastAntiRows [3, 2, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h56 : insSort ((fastAntiRows [3, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h57 : insSort ((fastAntiRows [3, 3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem h58 : insSort ((fastAntiRows [3, 3, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] := by decide +kernel
private theorem h59 : insSort ((fastAntiRows [3, 3, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h60 : insSort ((fastAntiRows [3, 3, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h61 : insSort ((fastAntiRows [3, 3, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem h62 : insSort ((fastAntiRows [3, 3, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h63 : insSort ((fastAntiRows [3, 3, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h64 : insSort ((fastAntiRows [3, 3, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h65 : insSort ((fastAntiRows [3, 3, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem h66 : insSort ((fastAntiRows [3, 3, 3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h67 : insSort ((fastAntiRows [4]).val.map Finset.card) = [0, 1, 1, 1, 1] := by decide +kernel
private theorem h68 : insSort ((fastAntiRows [4, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel
private theorem h69 : insSort ((fastAntiRows [4, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h70 : insSort ((fastAntiRows [4, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h71 : insSort ((fastAntiRows [4, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h72 : insSort ((fastAntiRows [4, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h73 : insSort ((fastAntiRows [4, 1, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h74 : insSort ((fastAntiRows [4, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h75 : insSort ((fastAntiRows [4, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] := by decide +kernel
private theorem h76 : insSort ((fastAntiRows [4, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h77 : insSort ((fastAntiRows [4, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h78 : insSort ((fastAntiRows [4, 2, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h79 : insSort ((fastAntiRows [4, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] := by decide +kernel
private theorem h80 : insSort ((fastAntiRows [4, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h81 : insSort ((fastAntiRows [4, 2, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h82 : insSort ((fastAntiRows [4, 2, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h83 : insSort ((fastAntiRows [4, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h84 : insSort ((fastAntiRows [4, 3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h85 : insSort ((fastAntiRows [4, 3, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h86 : insSort ((fastAntiRows [4, 3, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h87 : insSort ((fastAntiRows [4, 3, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h88 : insSort ((fastAntiRows [4, 3, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4] := by decide +kernel
private theorem h89 : insSort ((fastAntiRows [4, 3, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h90 : insSort ((fastAntiRows [4, 4]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h91 : insSort ((fastAntiRows [4, 4, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h92 : insSort ((fastAntiRows [4, 4, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h93 : insSort ((fastAntiRows [4, 4, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h94 : insSort ((fastAntiRows [5]).val.map Finset.card) = [0, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h95 : insSort ((fastAntiRows [5, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2] := by decide +kernel
private theorem h96 : insSort ((fastAntiRows [5, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h97 : insSort ((fastAntiRows [5, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h98 : insSort ((fastAntiRows [5, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h99 : insSort ((fastAntiRows [5, 1, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h100 : insSort ((fastAntiRows [5, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h101 : insSort ((fastAntiRows [5, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h102 : insSort ((fastAntiRows [5, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h103 : insSort ((fastAntiRows [5, 2, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h104 : insSort ((fastAntiRows [5, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem h105 : insSort ((fastAntiRows [5, 2, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h106 : insSort ((fastAntiRows [5, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h107 : insSort ((fastAntiRows [5, 3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h108 : insSort ((fastAntiRows [5, 3, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h109 : insSort ((fastAntiRows [5, 3, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h110 : insSort ((fastAntiRows [5, 4]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h111 : insSort ((fastAntiRows [5, 4, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h112 : insSort ((fastAntiRows [5, 5]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h113 : insSort ((fastAntiRows [6]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h114 : insSort ((fastAntiRows [6, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h115 : insSort ((fastAntiRows [6, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h116 : insSort ((fastAntiRows [6, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h117 : insSort ((fastAntiRows [6, 1, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h118 : insSort ((fastAntiRows [6, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h119 : insSort ((fastAntiRows [6, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h120 : insSort ((fastAntiRows [6, 2, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h121 : insSort ((fastAntiRows [6, 2, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] := by decide +kernel
private theorem h122 : insSort ((fastAntiRows [6, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h123 : insSort ((fastAntiRows [6, 3, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h124 : insSort ((fastAntiRows [6, 4]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h125 : insSort ((fastAntiRows [7]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h126 : insSort ((fastAntiRows [7, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h127 : insSort ((fastAntiRows [7, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h128 : insSort ((fastAntiRows [7, 1, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h129 : insSort ((fastAntiRows [7, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h130 : insSort ((fastAntiRows [7, 2, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] := by decide +kernel
private theorem h131 : insSort ((fastAntiRows [7, 3]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h132 : insSort ((fastAntiRows [8]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h133 : insSort ((fastAntiRows [8, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h134 : insSort ((fastAntiRows [8, 1, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h135 : insSort ((fastAntiRows [8, 2]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h136 : insSort ((fastAntiRows [9]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
private theorem h137 : insSort ((fastAntiRows [9, 1]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem h138 : insSort ((fastAntiRows [10]).val.map Finset.card) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel

private theorem rowTable : boundedRows 10 10 = [
  [],
  [1],
  [1, 1],
  [1, 1, 1],
  [1, 1, 1, 1],
  [1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [2],
  [2, 1],
  [2, 1, 1],
  [2, 1, 1, 1],
  [2, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1, 1, 1],
  [2, 2],
  [2, 2, 1],
  [2, 2, 1, 1],
  [2, 2, 1, 1, 1],
  [2, 2, 1, 1, 1, 1],
  [2, 2, 1, 1, 1, 1, 1],
  [2, 2, 1, 1, 1, 1, 1, 1],
  [2, 2, 2],
  [2, 2, 2, 1],
  [2, 2, 2, 1, 1],
  [2, 2, 2, 1, 1, 1],
  [2, 2, 2, 1, 1, 1, 1],
  [2, 2, 2, 2],
  [2, 2, 2, 2, 1],
  [2, 2, 2, 2, 1, 1],
  [2, 2, 2, 2, 2],
  [3],
  [3, 1],
  [3, 1, 1],
  [3, 1, 1, 1],
  [3, 1, 1, 1, 1],
  [3, 1, 1, 1, 1, 1],
  [3, 1, 1, 1, 1, 1, 1],
  [3, 1, 1, 1, 1, 1, 1, 1],
  [3, 2],
  [3, 2, 1],
  [3, 2, 1, 1],
  [3, 2, 1, 1, 1],
  [3, 2, 1, 1, 1, 1],
  [3, 2, 1, 1, 1, 1, 1],
  [3, 2, 2],
  [3, 2, 2, 1],
  [3, 2, 2, 1, 1],
  [3, 2, 2, 1, 1, 1],
  [3, 2, 2, 2],
  [3, 2, 2, 2, 1],
  [3, 3],
  [3, 3, 1],
  [3, 3, 1, 1],
  [3, 3, 1, 1, 1],
  [3, 3, 1, 1, 1, 1],
  [3, 3, 2],
  [3, 3, 2, 1],
  [3, 3, 2, 1, 1],
  [3, 3, 2, 2],
  [3, 3, 3],
  [3, 3, 3, 1],
  [4],
  [4, 1],
  [4, 1, 1],
  [4, 1, 1, 1],
  [4, 1, 1, 1, 1],
  [4, 1, 1, 1, 1, 1],
  [4, 1, 1, 1, 1, 1, 1],
  [4, 2],
  [4, 2, 1],
  [4, 2, 1, 1],
  [4, 2, 1, 1, 1],
  [4, 2, 1, 1, 1, 1],
  [4, 2, 2],
  [4, 2, 2, 1],
  [4, 2, 2, 1, 1],
  [4, 2, 2, 2],
  [4, 3],
  [4, 3, 1],
  [4, 3, 1, 1],
  [4, 3, 1, 1, 1],
  [4, 3, 2],
  [4, 3, 2, 1],
  [4, 3, 3],
  [4, 4],
  [4, 4, 1],
  [4, 4, 1, 1],
  [4, 4, 2],
  [5],
  [5, 1],
  [5, 1, 1],
  [5, 1, 1, 1],
  [5, 1, 1, 1, 1],
  [5, 1, 1, 1, 1, 1],
  [5, 2],
  [5, 2, 1],
  [5, 2, 1, 1],
  [5, 2, 1, 1, 1],
  [5, 2, 2],
  [5, 2, 2, 1],
  [5, 3],
  [5, 3, 1],
  [5, 3, 1, 1],
  [5, 3, 2],
  [5, 4],
  [5, 4, 1],
  [5, 5],
  [6],
  [6, 1],
  [6, 1, 1],
  [6, 1, 1, 1],
  [6, 1, 1, 1, 1],
  [6, 2],
  [6, 2, 1],
  [6, 2, 1, 1],
  [6, 2, 2],
  [6, 3],
  [6, 3, 1],
  [6, 4],
  [7],
  [7, 1],
  [7, 1, 1],
  [7, 1, 1, 1],
  [7, 2],
  [7, 2, 1],
  [7, 3],
  [8],
  [8, 1],
  [8, 1, 1],
  [8, 2],
  [9],
  [9, 1],
  [10]
] := by decide +kernel

private theorem htableData : htable 10 = [
  ([], [0]),
  ([1], [0, 1]),
  ([1, 1], [0, 1, 1]),
  ([1, 1, 1], [0, 1, 1, 1]),
  ([1, 1, 1, 1], [0, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([2], [0, 1, 1]),
  ([2, 1], [0, 1, 1, 1, 2]),
  ([2, 1, 1], [0, 1, 1, 1, 1, 2, 2]),
  ([2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([2, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]),
  ([2, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  ([2, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([2, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2], [0, 1, 1, 1, 1, 2]),
  ([2, 2, 1], [0, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([2, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  ([2, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([2, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([3], [0, 1, 1, 1]),
  ([3, 1], [0, 1, 1, 1, 1, 2, 2]),
  ([3, 1, 1], [0, 1, 1, 1, 1, 1, 2, 2, 2, 2]),
  ([3, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([3, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([3, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([3, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([3, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([3, 2], [0, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([3, 2, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]),
  ([3, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([3, 2, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([3, 2, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]),
  ([3, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([3, 2, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]),
  ([3, 2, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]),
  ([3, 2, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([3, 2, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([3, 3], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([3, 3, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 3, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]),
  ([3, 3, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([3, 3, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([3, 3, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 3, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([3, 3, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]),
  ([3, 3, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([3, 3, 3], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 3, 3, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([4], [0, 1, 1, 1, 1]),
  ([4, 1], [0, 1, 1, 1, 1, 1, 2, 2, 2]),
  ([4, 1, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([4, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([4, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([4, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([4, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([4, 2], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  ([4, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]),
  ([4, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([4, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([4, 2, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([4, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]),
  ([4, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([4, 2, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([4, 2, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([4, 3], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([4, 3, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([4, 3, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([4, 3, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([4, 3, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([4, 3, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]),
  ([4, 3, 3], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([4, 4], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([4, 4, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([4, 4, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([4, 4, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([5], [0, 1, 1, 1, 1, 1]),
  ([5, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]),
  ([5, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 2], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([5, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([5, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([5, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([5, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([5, 3], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 3, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]),
  ([5, 3, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([5, 3, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]),
  ([5, 4], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([5, 4, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([5, 5], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6], [0, 1, 1, 1, 1, 1, 1]),
  ([6, 1], [0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  ([6, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([6, 2, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]),
  ([6, 2, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]),
  ([6, 3], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([6, 3, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]),
  ([6, 4], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([7], [0, 1, 1, 1, 1, 1, 1, 1]),
  ([7, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]),
  ([7, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([7, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([7, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([7, 2, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]),
  ([7, 3], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([8], [0, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([8, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]),
  ([8, 1, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([8, 2], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([9], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([9, 1], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([10], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
] := by
  simp only [htable,rowTable,List.map_cons,List.map_nil,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38, h39,
    h40, h41, h42, h43, h44, h45, h46, h47, h48, h49,
    h50, h51, h52, h53, h54, h55, h56, h57, h58, h59,
    h60, h61, h62, h63, h64, h65, h66, h67, h68, h69,
    h70, h71, h72, h73, h74, h75, h76, h77, h78, h79,
    h80, h81, h82, h83, h84, h85, h86, h87, h88, h89,
    h90, h91, h92, h93, h94, h95, h96, h97, h98, h99,
    h100, h101, h102, h103, h104, h105, h106, h107, h108, h109,
    h110, h111, h112, h113, h114, h115, h116, h117, h118, h119,
    h120, h121, h122, h123, h124, h125, h126, h127, h128, h129,
    h130, h131, h132, h133, h134, h135, h136, h137, h138]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem histTest : finishHist (htable 10) = true := by
  rw [htableData]
  decide +kernel

private theorem cf0 : fusedScore [2, 1, 1, 1] = [[0, 1, 1, 2, 2], [1, 1, 1, 2]] := by decide +kernel
private theorem cf1 : fusedScore [2, 1, 1, 1, 1, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf2 : fusedScore [2, 2, 1] = [[0, 1, 2, 2], [1, 1, 1, 1, 2]] := by decide +kernel
private theorem cf3 : fusedScore [2, 2, 1, 1, 1, 1] = [[0, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf4 : fusedScore [2, 2, 2, 1, 1] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2]] := by decide +kernel
private theorem cf5 : fusedScore [2, 2, 2, 1, 1, 1] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2], [1, 1, 2, 2]] := by decide +kernel
private theorem cf6 : fusedScore [2, 2, 2, 2] = [[0, 1, 1, 2, 2, 2], [1, 1, 1, 1, 2, 2], [1, 1, 2]] := by decide +kernel
private theorem cf7 : fusedScore [2, 2, 2, 2, 1, 1] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2]] := by decide +kernel
private theorem cf8 : fusedScore [3, 1, 1, 1, 1, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf9 : fusedScore [3, 1, 1, 1, 1, 1, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf10 : fusedScore [3, 2] = [[0, 1, 2, 2], [1, 1, 1, 1, 2]] := by decide +kernel
private theorem cf11 : fusedScore [3, 2, 2, 1, 1, 1] = [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]] := by decide +kernel
private theorem cf12 : fusedScore [3, 3, 2, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]] := by decide +kernel
private theorem cf13 : fusedScore [4, 1] = [[0, 1, 1, 2, 2], [1, 1, 1, 2]] := by decide +kernel
private theorem cf14 : fusedScore [4, 4] = [[0, 1, 1, 2, 2, 2], [1, 1, 1, 1, 2, 2], [1, 1, 2]] := by decide +kernel
private theorem cf15 : fusedScore [5, 3] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2]] := by decide +kernel
private theorem cf16 : fusedScore [5, 3, 2] = [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]] := by decide +kernel
private theorem cf17 : fusedScore [6, 2] = [[0, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf18 : fusedScore [6, 3] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2], [1, 1, 2, 2]] := by decide +kernel
private theorem cf19 : fusedScore [6, 3, 1] = [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]] := by decide +kernel
private theorem cf20 : fusedScore [6, 4] = [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2]] := by decide +kernel
private theorem cf21 : fusedScore [7, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf22 : fusedScore [7, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] := by decide +kernel
private theorem cf23 : fusedScore [8, 1, 1] = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] := by decide +kernel

private theorem tableFacts : challengeTable = [
  ([2, 1, 1, 1], [[0, 1, 1, 2, 2], [1, 1, 1, 2]]),
  ([2, 1, 1, 1, 1, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]]),
  ([2, 2, 1], [[0, 1, 2, 2], [1, 1, 1, 1, 2]]),
  ([2, 2, 1, 1, 1, 1], [[0, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]]),
  ([2, 2, 2, 1, 1], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2]]),
  ([2, 2, 2, 1, 1, 1], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2], [1, 1, 2, 2]]),
  ([2, 2, 2, 2], [[0, 1, 1, 2, 2, 2], [1, 1, 1, 1, 2, 2], [1, 1, 2]]),
  ([2, 2, 2, 2, 1, 1], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2]]),
  ([3, 1, 1, 1, 1, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]),
  ([3, 1, 1, 1, 1, 1, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]),
  ([3, 2], [[0, 1, 2, 2], [1, 1, 1, 1, 2]]),
  ([3, 2, 2, 1, 1, 1], [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]]),
  ([3, 3, 2, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]]),
  ([4, 1], [[0, 1, 1, 2, 2], [1, 1, 1, 2]]),
  ([4, 4], [[0, 1, 1, 2, 2, 2], [1, 1, 1, 1, 2, 2], [1, 1, 2]]),
  ([5, 3], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2]]),
  ([5, 3, 2], [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]]),
  ([6, 2], [[0, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]]),
  ([6, 3], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2], [1, 1, 2, 2]]),
  ([6, 3, 1], [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]]),
  ([6, 4], [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 2, 2]]),
  ([7, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]]),
  ([7, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]),
  ([8, 1, 1], [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])
] := by
  simp only [challengeTable, challenging, List.map_cons, List.map_nil, cf0, cf1, cf2, cf3, cf4, cf5, cf6, cf7, cf8, cf9, cf10, cf11, cf12, cf13, cf14, cf15, cf16, cf17, cf18, cf19, cf20, cf21, cf22, cf23]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem challengeTest : finishChallenges = true := by
  rw [finishChallenges, tableFacts]
  decide +kernel

theorem no_collision_ten {D E : YoungDiagram} (hd : D.card ≤ 10) (he : E.card ≤ 10)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  finishLogic 10 histTest challengeTest hd he hb

end AllDiagrams
#print axioms AllDiagrams.no_collision_ten
