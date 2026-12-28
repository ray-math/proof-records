import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row146 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row147 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row148 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row149 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row151 : Erdos1011Row := ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row152 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row153 : Erdos1011Row := ⟨[(1704, (1 : Int)), (680, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row154 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row155 : Erdos1011Row := ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row156 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row157 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row158 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk7 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row146,n41SharedS10A5L5R127J101T2Kind1Row147,n41SharedS10A5L5R127J101T2Kind1Row148,n41SharedS10A5L5R127J101T2Kind1Row149,n41SharedS10A5L5R127J101T2Kind1Row151,n41SharedS10A5L5R127J101T2Kind1Row152,n41SharedS10A5L5R127J101T2Kind1Row153,n41SharedS10A5L5R127J101T2Kind1Row154,n41SharedS10A5L5R127J101T2Kind1Row155,n41SharedS10A5L5R127J101T2Kind1Row156,n41SharedS10A5L5R127J101T2Kind1Row157,n41SharedS10A5L5R127J101T2Kind1Row158]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk7_eq : n41SharedS10A5L5R127J101T2Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk7_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk7, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk7_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row146_sub : n41SharedS10A5L5R127J101T2Kind1Row146 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row146_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row147_sub : n41SharedS10A5L5R127J101T2Kind1Row147 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row147_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row148_sub : n41SharedS10A5L5R127J101T2Kind1Row148 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row148_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row149_sub : n41SharedS10A5L5R127J101T2Kind1Row149 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row149_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row151_sub : n41SharedS10A5L5R127J101T2Kind1Row151 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row151_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row152_sub : n41SharedS10A5L5R127J101T2Kind1Row152 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row152_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row153_sub : n41SharedS10A5L5R127J101T2Kind1Row153 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row153_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row154_sub : n41SharedS10A5L5R127J101T2Kind1Row154 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row154_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row155_sub : n41SharedS10A5L5R127J101T2Kind1Row155 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row155_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row156_sub : n41SharedS10A5L5R127J101T2Kind1Row156 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row156_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row157_sub : n41SharedS10A5L5R127J101T2Kind1Row157 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row157_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row158_sub : n41SharedS10A5L5R127J101T2Kind1Row158 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row158_sub
end ProofLab.Erdos1011N41
