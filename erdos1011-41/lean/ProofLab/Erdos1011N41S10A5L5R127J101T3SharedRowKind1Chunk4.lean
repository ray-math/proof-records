import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind1Row61 : Erdos1011Row := ⟨[(1420, (1 : Int)), (396, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row62 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row63 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row64 : Erdos1011Row := ⟨[(1428, (1 : Int)), (404, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row65 : Erdos1011Row := ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row66 : Erdos1011Row := ⟨[(1432, (1 : Int)), (408, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row68 : Erdos1011Row := ⟨[(1445, (1 : Int)), (421, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row69 : Erdos1011Row := ⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row70 : Erdos1011Row := ⟨[(1448, (1 : Int)), (424, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row71 : Erdos1011Row := ⟨[(1449, (1 : Int)), (425, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row72 : Erdos1011Row := ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row73 : Erdos1011Row := ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind1Chunk4 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind1Row61,n41SharedS10A5L5R127J101T3Kind1Row62,n41SharedS10A5L5R127J101T3Kind1Row63,n41SharedS10A5L5R127J101T3Kind1Row64,n41SharedS10A5L5R127J101T3Kind1Row65,n41SharedS10A5L5R127J101T3Kind1Row66,n41SharedS10A5L5R127J101T3Kind1Row68,n41SharedS10A5L5R127J101T3Kind1Row69,n41SharedS10A5L5R127J101T3Kind1Row70,n41SharedS10A5L5R127J101T3Kind1Row71,n41SharedS10A5L5R127J101T3Kind1Row72,n41SharedS10A5L5R127J101T3Kind1Row73]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind1Chunk4_eq : n41SharedS10A5L5R127J101T3Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind1Chunk4_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind1Chunk4, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind1Chunk4_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind1Row61_sub : n41SharedS10A5L5R127J101T3Kind1Row61 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind1Row61_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row62_sub : n41SharedS10A5L5R127J101T3Kind1Row62 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind1Row62_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row63_sub : n41SharedS10A5L5R127J101T3Kind1Row63 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row63_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row64_sub : n41SharedS10A5L5R127J101T3Kind1Row64 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row64_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row65_sub : n41SharedS10A5L5R127J101T3Kind1Row65 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row65_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row66_sub : n41SharedS10A5L5R127J101T3Kind1Row66 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row66_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row68_sub : n41SharedS10A5L5R127J101T3Kind1Row68 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row68_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row69_sub : n41SharedS10A5L5R127J101T3Kind1Row69 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row69_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row70_sub : n41SharedS10A5L5R127J101T3Kind1Row70 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row70_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row71_sub : n41SharedS10A5L5R127J101T3Kind1Row71 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row71_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row72_sub : n41SharedS10A5L5R127J101T3Kind1Row72 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row72_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row73_sub : n41SharedS10A5L5R127J101T3Kind1Row73 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row73_sub
end ProofLab.Erdos1011N41
