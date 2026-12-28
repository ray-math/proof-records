import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row43 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row44 : Erdos1011Row := ⟨[(1368, (1 : Int)), (344, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row51 : Erdos1011Row := ⟨[(1389, (1 : Int)), (365, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row55 : Erdos1011Row := ⟨[(1400, (1 : Int)), (376, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row57 : Erdos1011Row := ⟨[(1413, (1 : Int)), (389, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row60 : Erdos1011Row := ⟨[(1417, (1 : Int)), (393, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row61 : Erdos1011Row := ⟨[(1420, (1 : Int)), (396, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row62 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row63 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row64 : Erdos1011Row := ⟨[(1428, (1 : Int)), (404, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row65 : Erdos1011Row := ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row66 : Erdos1011Row := ⟨[(1432, (1 : Int)), (408, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk2 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row43,n41SharedS10A5L5R127J101T2Kind1Row44,n41SharedS10A5L5R127J101T2Kind1Row51,n41SharedS10A5L5R127J101T2Kind1Row55,n41SharedS10A5L5R127J101T2Kind1Row57,n41SharedS10A5L5R127J101T2Kind1Row60,n41SharedS10A5L5R127J101T2Kind1Row61,n41SharedS10A5L5R127J101T2Kind1Row62,n41SharedS10A5L5R127J101T2Kind1Row63,n41SharedS10A5L5R127J101T2Kind1Row64,n41SharedS10A5L5R127J101T2Kind1Row65,n41SharedS10A5L5R127J101T2Kind1Row66]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk2_eq : n41SharedS10A5L5R127J101T2Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [43, 44, 51, 55, 57, 60, 61, 62, 63, 64, 65, 66] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk2_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk2, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk2_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row43_sub : n41SharedS10A5L5R127J101T2Kind1Row43 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row43_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row44_sub : n41SharedS10A5L5R127J101T2Kind1Row44 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row44_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row51_sub : n41SharedS10A5L5R127J101T2Kind1Row51 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row51_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row55_sub : n41SharedS10A5L5R127J101T2Kind1Row55 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row55_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row57_sub : n41SharedS10A5L5R127J101T2Kind1Row57 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row57_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row60_sub : n41SharedS10A5L5R127J101T2Kind1Row60 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row60_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row61_sub : n41SharedS10A5L5R127J101T2Kind1Row61 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row61_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row62_sub : n41SharedS10A5L5R127J101T2Kind1Row62 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row62_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row63_sub : n41SharedS10A5L5R127J101T2Kind1Row63 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row63_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row64_sub : n41SharedS10A5L5R127J101T2Kind1Row64 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row64_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row65_sub : n41SharedS10A5L5R127J101T2Kind1Row65 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row65_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row66_sub : n41SharedS10A5L5R127J101T2Kind1Row66 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row66_sub
end ProofLab.Erdos1011N41
