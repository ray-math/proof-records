import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind1Row35 : Erdos1011Row := ⟨[(1349, (1 : Int)), (325, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row36 : Erdos1011Row := ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row38 : Erdos1011Row := ⟨[(1353, (1 : Int)), (329, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row39 : Erdos1011Row := ⟨[(1356, (1 : Int)), (332, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row40 : Erdos1011Row := ⟨[(1357, (1 : Int)), (333, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row41 : Erdos1011Row := ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row42 : Erdos1011Row := ⟨[(1364, (1 : Int)), (340, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row43 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row44 : Erdos1011Row := ⟨[(1368, (1 : Int)), (344, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row49 : Erdos1011Row := ⟨[(1385, (1 : Int)), (361, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row51 : Erdos1011Row := ⟨[(1389, (1 : Int)), (365, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row52 : Erdos1011Row := ⟨[(1390, (1 : Int)), (366, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind1Chunk2 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind1Row35,n41SharedS10A5L5R127J101T4Kind1Row36,n41SharedS10A5L5R127J101T4Kind1Row38,n41SharedS10A5L5R127J101T4Kind1Row39,n41SharedS10A5L5R127J101T4Kind1Row40,n41SharedS10A5L5R127J101T4Kind1Row41,n41SharedS10A5L5R127J101T4Kind1Row42,n41SharedS10A5L5R127J101T4Kind1Row43,n41SharedS10A5L5R127J101T4Kind1Row44,n41SharedS10A5L5R127J101T4Kind1Row49,n41SharedS10A5L5R127J101T4Kind1Row51,n41SharedS10A5L5R127J101T4Kind1Row52]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind1Chunk2_eq : n41SharedS10A5L5R127J101T4Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [35, 36, 38, 39, 40, 41, 42, 43, 44, 49, 51, 52] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind1Chunk2_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind1Chunk2, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind1Chunk2_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind1Row35_sub : n41SharedS10A5L5R127J101T4Kind1Row35 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind1Row35_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row36_sub : n41SharedS10A5L5R127J101T4Kind1Row36 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind1Row36_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row38_sub : n41SharedS10A5L5R127J101T4Kind1Row38 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row38_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row39_sub : n41SharedS10A5L5R127J101T4Kind1Row39 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row39_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row40_sub : n41SharedS10A5L5R127J101T4Kind1Row40 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row40_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row41_sub : n41SharedS10A5L5R127J101T4Kind1Row41 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row41_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row42_sub : n41SharedS10A5L5R127J101T4Kind1Row42 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row42_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row43_sub : n41SharedS10A5L5R127J101T4Kind1Row43 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row43_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row44_sub : n41SharedS10A5L5R127J101T4Kind1Row44 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row44_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row49_sub : n41SharedS10A5L5R127J101T4Kind1Row49 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row49_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row51_sub : n41SharedS10A5L5R127J101T4Kind1Row51 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row51_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row52_sub : n41SharedS10A5L5R127J101T4Kind1Row52 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row52_sub
end ProofLab.Erdos1011N41
