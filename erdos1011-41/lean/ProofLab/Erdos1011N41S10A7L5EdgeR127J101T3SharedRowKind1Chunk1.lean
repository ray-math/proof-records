import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind1Row87 : Erdos1011Row := ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row107 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row109 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row118 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row120 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row129 : Erdos1011Row := ⟨[(1614, (1 : Int)), (590, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row131 : Erdos1011Row := ⟨[(1622, (1 : Int)), (598, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row151 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row153 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row162 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row164 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row173 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind1Row87,n41SharedS10A7L5EdgeR127J101T3Kind1Row107,n41SharedS10A7L5EdgeR127J101T3Kind1Row109,n41SharedS10A7L5EdgeR127J101T3Kind1Row118,n41SharedS10A7L5EdgeR127J101T3Kind1Row120,n41SharedS10A7L5EdgeR127J101T3Kind1Row129,n41SharedS10A7L5EdgeR127J101T3Kind1Row131,n41SharedS10A7L5EdgeR127J101T3Kind1Row151,n41SharedS10A7L5EdgeR127J101T3Kind1Row153,n41SharedS10A7L5EdgeR127J101T3Kind1Row162,n41SharedS10A7L5EdgeR127J101T3Kind1Row164,n41SharedS10A7L5EdgeR127J101T3Kind1Row173]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_eq : n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 127)) [87, 107, 109, 118, 120, 129, 131, 151, 153, 162, 164, 173] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row87_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row87 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row87_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row107_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row107 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row107_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row109_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row109 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row109_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row118_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row118 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row118_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row120_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row120 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row120_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row129_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row129 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row129_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row131_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row131 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row131_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row151_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row151 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row151_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row153_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row153 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row153_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row162_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row162 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row162_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row164_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row164 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row164_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row173_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row173 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row173_sub
end ProofLab.Erdos1011N41
