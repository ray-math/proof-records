import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind1Row125 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row126 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row127 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row128 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row129 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row131 : Erdos1011Row := ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row132 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row133 : Erdos1011Row := ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row134 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row135 : Erdos1011Row := ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row136 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row137 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind1Chunk7 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind1Row125,n41SharedS10A5L5R253J101T3Kind1Row126,n41SharedS10A5L5R253J101T3Kind1Row127,n41SharedS10A5L5R253J101T3Kind1Row128,n41SharedS10A5L5R253J101T3Kind1Row129,n41SharedS10A5L5R253J101T3Kind1Row131,n41SharedS10A5L5R253J101T3Kind1Row132,n41SharedS10A5L5R253J101T3Kind1Row133,n41SharedS10A5L5R253J101T3Kind1Row134,n41SharedS10A5L5R253J101T3Kind1Row135,n41SharedS10A5L5R253J101T3Kind1Row136,n41SharedS10A5L5R253J101T3Kind1Row137]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind1Chunk7_eq : n41SharedS10A5L5R253J101T3Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 253 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind1Chunk7_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind1Chunk7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind1Chunk7_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind1Row125_sub : n41SharedS10A5L5R253J101T3Kind1Row125 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind1Row125_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row126_sub : n41SharedS10A5L5R253J101T3Kind1Row126 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind1Row126_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row127_sub : n41SharedS10A5L5R253J101T3Kind1Row127 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row127_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row128_sub : n41SharedS10A5L5R253J101T3Kind1Row128 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row128_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row129_sub : n41SharedS10A5L5R253J101T3Kind1Row129 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row129_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row131_sub : n41SharedS10A5L5R253J101T3Kind1Row131 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row131_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row132_sub : n41SharedS10A5L5R253J101T3Kind1Row132 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row132_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row133_sub : n41SharedS10A5L5R253J101T3Kind1Row133 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row133_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row134_sub : n41SharedS10A5L5R253J101T3Kind1Row134 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row134_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row135_sub : n41SharedS10A5L5R253J101T3Kind1Row135 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row135_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row136_sub : n41SharedS10A5L5R253J101T3Kind1Row136 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row136_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row137_sub : n41SharedS10A5L5R253J101T3Kind1Row137 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row137_sub
end ProofLab.Erdos1011N41
