import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind1Row153 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row155 : Erdos1011Row := ⟨[(1768, (1 : Int)), (744, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row156 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row158 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row162 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row163 : Erdos1011Row := ⟨[(1796, (1 : Int)), (772, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row164 : Erdos1011Row := ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row165 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row166 : Erdos1011Row := ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row167 : Erdos1011Row := ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row168 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind1Row169 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind1Chunk6 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind1Row153,n41SharedS10A5L5R253J101T4Kind1Row155,n41SharedS10A5L5R253J101T4Kind1Row156,n41SharedS10A5L5R253J101T4Kind1Row158,n41SharedS10A5L5R253J101T4Kind1Row162,n41SharedS10A5L5R253J101T4Kind1Row163,n41SharedS10A5L5R253J101T4Kind1Row164,n41SharedS10A5L5R253J101T4Kind1Row165,n41SharedS10A5L5R253J101T4Kind1Row166,n41SharedS10A5L5R253J101T4Kind1Row167,n41SharedS10A5L5R253J101T4Kind1Row168,n41SharedS10A5L5R253J101T4Kind1Row169]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind1Chunk6_eq : n41SharedS10A5L5R253J101T4Kind1Chunk6 = erdos1011LPSelectRows (coverPreRows 10 5 253 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [153, 155, 156, 158, 162, 163, 164, 165, 166, 167, 168, 169] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind1Chunk6_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind1Chunk6, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind1Chunk6_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind1Row153_sub : n41SharedS10A5L5R253J101T4Kind1Row153 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind1Row153_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row155_sub : n41SharedS10A5L5R253J101T4Kind1Row155 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind1Row155_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row156_sub : n41SharedS10A5L5R253J101T4Kind1Row156 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row156_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row158_sub : n41SharedS10A5L5R253J101T4Kind1Row158 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row158_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row162_sub : n41SharedS10A5L5R253J101T4Kind1Row162 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row162_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row163_sub : n41SharedS10A5L5R253J101T4Kind1Row163 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row163_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row164_sub : n41SharedS10A5L5R253J101T4Kind1Row164 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row164_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row165_sub : n41SharedS10A5L5R253J101T4Kind1Row165 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row165_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row166_sub : n41SharedS10A5L5R253J101T4Kind1Row166 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row166_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row167_sub : n41SharedS10A5L5R253J101T4Kind1Row167 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row167_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row168_sub : n41SharedS10A5L5R253J101T4Kind1Row168 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row168_sub
theorem n41SharedS10A5L5R253J101T4Kind1Row169_sub : n41SharedS10A5L5R253J101T4Kind1Row169 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind1Row169_sub
end ProofLab.Erdos1011N41
