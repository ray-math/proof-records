import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind1Row20 : Erdos1011Row := ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row21 : Erdos1011Row := ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row22 : Erdos1011Row := ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row23 : Erdos1011Row := ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row24 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row29 : Erdos1011Row := ⟨[(1385, (1 : Int)), (361, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row31 : Erdos1011Row := ⟨[(1389, (1 : Int)), (365, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row37 : Erdos1011Row := ⟨[(1413, (1 : Int)), (389, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row38 : Erdos1011Row := ⟨[(1414, (1 : Int)), (390, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row40 : Erdos1011Row := ⟨[(1417, (1 : Int)), (393, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row41 : Erdos1011Row := ⟨[(1420, (1 : Int)), (396, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row42 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind1Row20,n41SharedS10A5L5R253J101T3Kind1Row21,n41SharedS10A5L5R253J101T3Kind1Row22,n41SharedS10A5L5R253J101T3Kind1Row23,n41SharedS10A5L5R253J101T3Kind1Row24,n41SharedS10A5L5R253J101T3Kind1Row29,n41SharedS10A5L5R253J101T3Kind1Row31,n41SharedS10A5L5R253J101T3Kind1Row37,n41SharedS10A5L5R253J101T3Kind1Row38,n41SharedS10A5L5R253J101T3Kind1Row40,n41SharedS10A5L5R253J101T3Kind1Row41,n41SharedS10A5L5R253J101T3Kind1Row42]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind1Chunk1_eq : n41SharedS10A5L5R253J101T3Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 253 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [20, 21, 22, 23, 24, 29, 31, 37, 38, 40, 41, 42] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind1Chunk1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind1Row20_sub : n41SharedS10A5L5R253J101T3Kind1Row20 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind1Row20_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row21_sub : n41SharedS10A5L5R253J101T3Kind1Row21 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind1Row21_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row22_sub : n41SharedS10A5L5R253J101T3Kind1Row22 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row22_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row23_sub : n41SharedS10A5L5R253J101T3Kind1Row23 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row23_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row24_sub : n41SharedS10A5L5R253J101T3Kind1Row24 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row24_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row29_sub : n41SharedS10A5L5R253J101T3Kind1Row29 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row29_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row31_sub : n41SharedS10A5L5R253J101T3Kind1Row31 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row31_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row37_sub : n41SharedS10A5L5R253J101T3Kind1Row37 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row37_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row38_sub : n41SharedS10A5L5R253J101T3Kind1Row38 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row38_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row40_sub : n41SharedS10A5L5R253J101T3Kind1Row40 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row40_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row41_sub : n41SharedS10A5L5R253J101T3Kind1Row41 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row41_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row42_sub : n41SharedS10A5L5R253J101T3Kind1Row42 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row42_sub
end ProofLab.Erdos1011N41
